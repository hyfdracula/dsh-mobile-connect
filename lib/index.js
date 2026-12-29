import { createRequire } from "node:module";
import { createCipheriv, createDecipheriv, createHash, createHmac, createPrivateKey, createPublicKey, diffieHellman, generateKeyPairSync, getCiphers, randomBytes, randomInt, randomUUID, timingSafeEqual } from "node:crypto";
import { EventEmitter } from "node:events";
import { appendFileSync, chmodSync, closeSync, createReadStream, existsSync, lstatSync, mkdirSync, openSync, readFileSync, readSync, readdirSync, realpathSync, renameSync, rmSync, rmdirSync, statSync, unlinkSync, writeFileSync } from "node:fs";
import { createServer, request } from "node:http";
import { homedir, hostname, networkInterfaces } from "node:os";
import { basename, delimiter, dirname, extname, isAbsolute, join, resolve, sep } from "node:path";
import { Readable } from "node:stream";
import { fileURLToPath } from "node:url";
import { appendFile, mkdir, rename, stat, unlink, writeFile } from "node:fs/promises";
import { execFile, execFileSync, spawn } from "node:child_process";
import { connect, createConnection } from "node:net";
import { DatabaseSync } from "node:sqlite";
import * as zlib from "node:zlib";
import { StringDecoder } from "node:string_decoder";
import { request as request$1 } from "node:https";
import { connect as connect$1 } from "node:tls";
//#region src/crypto/chacha20poly1305.ts
const TAG_LEN$1 = 16;
const POLY_P = (1n << 130n) - 5n;
const POLY_R_MASK = 21267647620597763993911028882763415551n;
const MASK_128 = (1n << 128n) - 1n;
const CHACHA_CONST_0 = 1634760805;
const CHACHA_CONST_1 = 857760878;
const CHACHA_CONST_2 = 2036477234;
const CHACHA_CONST_3 = 1797285236;
function readU32LE(buf, off) {
	return (buf[off] | buf[off + 1] << 8 | buf[off + 2] << 16 | buf[off + 3] << 24) >>> 0;
}
function writeU32LE(buf, off, val) {
	buf[off] = val & 255;
	buf[off + 1] = val >>> 8 & 255;
	buf[off + 2] = val >>> 16 & 255;
	buf[off + 3] = val >>> 24 & 255;
}
function rotl32(v, n) {
	return (v << n | v >>> 32 - n) >>> 0;
}
function quarterRound(s, a, b, c, d) {
	s[a] = s[a] + s[b] >>> 0;
	s[d] = rotl32(s[d] ^ s[a], 16);
	s[c] = s[c] + s[d] >>> 0;
	s[b] = rotl32(s[b] ^ s[c], 12);
	s[a] = s[a] + s[b] >>> 0;
	s[d] = rotl32(s[d] ^ s[a], 8);
	s[c] = s[c] + s[d] >>> 0;
	s[b] = rotl32(s[b] ^ s[c], 7);
}
/** RFC 8439 Section 2.3: single 64-byte ChaCha20 block. */
function chacha20Block(key, counter, nonce) {
	if (key.length !== 32) throw new Error("ChaCha20 key must be 32 bytes");
	if (nonce.length !== 12) throw new Error("ChaCha20 nonce must be 12 bytes");
	const init = /* @__PURE__ */ new Uint32Array(16);
	init[0] = CHACHA_CONST_0;
	init[1] = CHACHA_CONST_1;
	init[2] = CHACHA_CONST_2;
	init[3] = CHACHA_CONST_3;
	for (let i = 0; i < 8; i += 1) init[4 + i] = readU32LE(key, i * 4);
	init[12] = counter >>> 0;
	init[13] = readU32LE(nonce, 0);
	init[14] = readU32LE(nonce, 4);
	init[15] = readU32LE(nonce, 8);
	const state = new Uint32Array(init);
	for (let round = 0; round < 10; round += 1) {
		quarterRound(state, 0, 4, 8, 12);
		quarterRound(state, 1, 5, 9, 13);
		quarterRound(state, 2, 6, 10, 14);
		quarterRound(state, 3, 7, 11, 15);
		quarterRound(state, 0, 5, 10, 15);
		quarterRound(state, 1, 6, 11, 12);
		quarterRound(state, 2, 7, 8, 13);
		quarterRound(state, 3, 4, 9, 14);
	}
	const out = /* @__PURE__ */ new Uint8Array(64);
	for (let i = 0; i < 16; i += 1) writeU32LE(out, i * 4, state[i] + init[i] >>> 0);
	init.fill(0);
	state.fill(0);
	return out;
}
/** RFC 8439 Section 2.4: ChaCha20 XOR stream cipher. */
function chacha20Xor(key, initialCounter, nonce, input) {
	const out = Buffer.allocUnsafe(input.length);
	let counter = initialCounter >>> 0;
	let offset = 0;
	while (offset < input.length) {
		const keystream = chacha20Block(key, counter, nonce);
		const take = Math.min(64, input.length - offset);
		for (let i = 0; i < take; i += 1) out[offset + i] = input[offset + i] ^ keystream[i];
		keystream.fill(0);
		offset += take;
		counter = counter + 1 >>> 0;
	}
	return out;
}
function leBytesToBigInt(bytes) {
	let acc = 0n;
	for (let i = bytes.length - 1; i >= 0; i -= 1) acc = acc << 8n | BigInt(bytes[i]);
	return acc;
}
/** RFC 8439 Section 2.5: Poly1305 one-time authenticator. */
function poly1305Mac(otk, msg) {
	if (otk.length !== 32) throw new Error("Poly1305 key must be 32 bytes");
	const r = leBytesToBigInt(otk.subarray(0, 16)) & POLY_R_MASK;
	const s = leBytesToBigInt(otk.subarray(16, 32));
	let acc = 0n;
	for (let off = 0; off < msg.length; off += 16) {
		const chunk = msg.subarray(off, Math.min(off + 16, msg.length));
		const n = leBytesToBigInt(chunk) + (1n << BigInt(chunk.length * 8));
		acc = (acc + n) * r % POLY_P;
	}
	let finalVal = acc + s & MASK_128;
	const tag = Buffer.alloc(TAG_LEN$1);
	for (let i = 0; i < TAG_LEN$1; i += 1) {
		tag[i] = Number(finalVal & 255n);
		finalVal >>= 8n;
	}
	return tag;
}
function buildAeadMacInput(aad, ciphertext) {
	const aadPad = (16 - aad.length % 16) % 16;
	const ctPad = (16 - ciphertext.length % 16) % 16;
	const macData = Buffer.alloc(aad.length + aadPad + ciphertext.length + ctPad + 16);
	let pos = 0;
	if (aad.length > 0) Buffer.from(aad).copy(macData, pos);
	pos += aad.length + aadPad;
	if (ciphertext.length > 0) Buffer.from(ciphertext).copy(macData, pos);
	pos += ciphertext.length + ctPad;
	macData.writeBigUInt64LE(BigInt(aad.length), pos);
	macData.writeBigUInt64LE(BigInt(ciphertext.length), pos + 8);
	return macData;
}
/** RFC 8439 Section 2.8: AEAD_CHACHA20_POLY1305 encryption (`ciphertext || 16B tag`). */
function chacha20Poly1305Seal(key, nonce, aad, plaintext) {
	if (key.length !== 32) throw new Error("ChaCha20-Poly1305 key must be 32 bytes");
	if (nonce.length !== 12) throw new Error("ChaCha20-Poly1305 nonce must be 12 bytes");
	const otkBlock = chacha20Block(key, 0, nonce);
	const otk = otkBlock.subarray(0, 32);
	try {
		const ct = chacha20Xor(key, 1, nonce, plaintext);
		const macInput = buildAeadMacInput(aad, ct);
		const tag = poly1305Mac(otk, macInput);
		macInput.fill(0);
		return Buffer.concat([ct, tag]);
	} finally {
		otkBlock.fill(0);
	}
}
/** RFC 8439 Section 2.8: AEAD_CHACHA20_POLY1305 authenticated decryption. */
function chacha20Poly1305Open(key, nonce, aad, ciphertextWithTag) {
	if (key.length !== 32) throw new Error("ChaCha20-Poly1305 key must be 32 bytes");
	if (nonce.length !== 12) throw new Error("ChaCha20-Poly1305 nonce must be 12 bytes");
	if (ciphertextWithTag.byteLength < TAG_LEN$1) throw new Error("Ciphertext too short");
	const splitAt = ciphertextWithTag.byteLength - TAG_LEN$1;
	const ct = ciphertextWithTag.subarray(0, splitAt);
	const tag = ciphertextWithTag.subarray(splitAt);
	const otkBlock = chacha20Block(key, 0, nonce);
	const otk = otkBlock.subarray(0, 32);
	try {
		const macInput = buildAeadMacInput(aad, ct);
		const expectedTag = poly1305Mac(otk, macInput);
		macInput.fill(0);
		if (!timingSafeEqual(expectedTag, tag)) throw new Error("ChaCha20-Poly1305 authentication failed");
		return chacha20Xor(key, 1, nonce, ct);
	} finally {
		otkBlock.fill(0);
	}
}
//#endregion
//#region src/crypto/noise.ts
/**
* 标准 Noise Protocol Framework (Revision 34) `Noise_IK_25519_ChaChaPoly_SHA256` 实现。
* 密码原语全部委托 Node 内置 `node:crypto`（X25519 / ChaCha20-Poly1305 / SHA-256 / HMAC），零外部依赖。
*/
const NOISE_IK_PROTOCOL = "Noise_IK_25519_ChaChaPoly_SHA256";
const KEY_LEN = 32;
const TAG_LEN = 16;
const MAX_NONCE = 18446744073709551615n;
const EMPTY_BUF = Buffer.alloc(0);
const HAS_NATIVE_CHACHA = getCiphers().includes("chacha20-poly1305");
const X25519_PKCS8_PREFIX = Buffer.from("302e020100300506032b656e04220420", "hex");
const X25519_SPKI_PREFIX = Buffer.from("302a300506032b656e032100", "hex");
var NoiseError = class extends Error {
	code;
	constructor(code, message) {
		super(message);
		this.code = code;
	}
};
/** 兼容标准 Base64 与 Base64Url 解码字节序列。 */
function decodeBase64Flexible(input) {
	const cleaned = input.trim().replace(/-/g, "+").replace(/_/g, "/");
	if (cleaned.length === 0) return Buffer.alloc(0);
	const pad = cleaned.length % 4;
	if (pad === 1) throw new NoiseError("INVALID_BASE64", "Invalid base64 encoding");
	const padded = pad === 0 ? cleaned : cleaned + "=".repeat(4 - pad);
	if (!/^[A-Za-z0-9+/]+={0,2}$/.test(padded)) throw new NoiseError("INVALID_BASE64", "Invalid base64 characters");
	return Buffer.from(padded, "base64");
}
/** 校验并拷贝 32 字节 X25519 密钥。 */
function requireKey32(key, label = "key") {
	const buf = typeof key === "string" ? decodeBase64Flexible(key) : Buffer.from(key);
	if (buf.length !== KEY_LEN) throw new NoiseError("INVALID_KEY", `${label} must be exactly 32 bytes`);
	return Buffer.from(buf);
}
/** 生成 32 字节原始 X25519 密钥对。 */
function generateX25519Keypair() {
	const { privateKey, publicKey } = generateKeyPairSync("x25519");
	const pkcs8 = privateKey.export({
		type: "pkcs8",
		format: "der"
	});
	const spki = publicKey.export({
		type: "spki",
		format: "der"
	});
	return {
		privateKey: Buffer.from(pkcs8.subarray(pkcs8.length - KEY_LEN)),
		publicKey: Buffer.from(spki.subarray(spki.length - KEY_LEN))
	};
}
/** 从 32 字节 X25519 原始私钥推导 32 字节原始公钥。 */
function x25519PublicFromPrivate(priv) {
	const rawPriv = requireKey32(priv, "private key");
	const spki = createPublicKey(createPrivateKey({
		key: Buffer.concat([X25519_PKCS8_PREFIX, rawPriv]),
		format: "der",
		type: "pkcs8"
	})).export({
		type: "spki",
		format: "der"
	});
	return Buffer.from(spki.subarray(spki.length - KEY_LEN));
}
function dh(priv, pub) {
	const shared = diffieHellman({
		privateKey: createPrivateKey({
			key: Buffer.concat([X25519_PKCS8_PREFIX, priv]),
			format: "der",
			type: "pkcs8"
		}),
		publicKey: createPublicKey({
			key: Buffer.concat([X25519_SPKI_PREFIX, pub]),
			format: "der",
			type: "spki"
		})
	});
	let nonZero = 0;
	for (let i = 0; i < shared.length; i += 1) nonZero |= shared[i];
	if (nonZero === 0) throw new NoiseError("WEAK_DH", "X25519 shared secret is all zeros");
	return shared;
}
function sha256(data) {
	return createHash("sha256").update(data).digest();
}
function hmacSha256(key, data) {
	return createHmac("sha256", key).update(data).digest();
}
function hkdf2(chainingKey, ikm) {
	const tempKey = hmacSha256(chainingKey, ikm);
	const output1 = hmacSha256(tempKey, Buffer.from([1]));
	const output2 = hmacSha256(tempKey, Buffer.concat([output1, Buffer.from([2])]));
	tempKey.fill(0);
	return [output1, output2];
}
function encodeNonce(n) {
	const nonce = Buffer.alloc(12);
	nonce.writeBigUInt64LE(n, 4);
	return nonce;
}
function aeadEncrypt(key, nonce, ad, plaintext) {
	const nonceBuf = encodeNonce(nonce);
	if (!HAS_NATIVE_CHACHA) return chacha20Poly1305Seal(key, nonceBuf, ad, plaintext);
	const cipher = createCipheriv("chacha20-poly1305", key, nonceBuf, { authTagLength: TAG_LEN });
	if (ad.byteLength > 0) cipher.setAAD(ad, { plaintextLength: plaintext.byteLength });
	const head = cipher.update(plaintext);
	const tail = cipher.final();
	const tag = cipher.getAuthTag();
	return Buffer.concat([
		head,
		tail,
		tag
	]);
}
function aeadDecrypt(key, nonce, ad, ciphertext) {
	if (ciphertext.byteLength < TAG_LEN) throw new NoiseError("DECRYPT_FAILED", "Ciphertext too short");
	const nonceBuf = encodeNonce(nonce);
	if (!HAS_NATIVE_CHACHA) try {
		return chacha20Poly1305Open(key, nonceBuf, ad, ciphertext);
	} catch {
		throw new NoiseError("DECRYPT_FAILED", "ChaCha20-Poly1305 authentication failed");
	}
	const ctBuf = Buffer.from(ciphertext);
	const body = ctBuf.subarray(0, ctBuf.length - TAG_LEN);
	const tag = ctBuf.subarray(ctBuf.length - TAG_LEN);
	try {
		const decipher = createDecipheriv("chacha20-poly1305", key, nonceBuf, { authTagLength: TAG_LEN });
		decipher.setAuthTag(tag);
		if (ad.byteLength > 0) decipher.setAAD(ad, { plaintextLength: body.byteLength });
		const head = decipher.update(body);
		const tail = decipher.final();
		return Buffer.concat([head, tail]);
	} catch {
		throw new NoiseError("DECRYPT_FAILED", "ChaCha20-Poly1305 authentication failed");
	}
}
/** Noise CipherState：维护单个方向的 32 字节对称密钥与 64 位单调递增 Nonce。 */
var NoiseCipherState = class {
	key = null;
	n = 0n;
	constructor(key) {
		if (key !== void 0) this.initializeKey(key);
	}
	initializeKey(key) {
		if (this.key !== null) this.key.fill(0);
		this.key = key === null ? null : Buffer.from(key);
		this.n = 0n;
	}
	hasKey() {
		return this.key !== null;
	}
	get nonce() {
		return this.n;
	}
	encryptWithAd(ad, plaintext) {
		if (this.key === null) return Buffer.from(plaintext);
		if (this.n >= MAX_NONCE) throw new NoiseError("NONCE_EXHAUSTED", "Noise cipher nonce exhausted");
		const out = aeadEncrypt(this.key, this.n, ad, plaintext);
		this.n += 1n;
		return out;
	}
	decryptWithAd(ad, ciphertext) {
		if (this.key === null) return Buffer.from(ciphertext);
		if (this.n >= MAX_NONCE) throw new NoiseError("NONCE_EXHAUSTED", "Noise cipher nonce exhausted");
		const out = aeadDecrypt(this.key, this.n, ad, ciphertext);
		this.n += 1n;
		return out;
	}
	encrypt(plaintext) {
		return this.encryptWithAd(EMPTY_BUF, plaintext);
	}
	decrypt(ciphertext) {
		return this.decryptWithAd(EMPTY_BUF, ciphertext);
	}
	destroy() {
		if (this.key !== null) {
			this.key.fill(0);
			this.key = null;
		}
	}
};
var SymmetricState = class {
	cipher = new NoiseCipherState();
	ck;
	h;
	constructor(protocolName) {
		const nameBytes = Buffer.from(protocolName, "ascii");
		if (nameBytes.length <= KEY_LEN) {
			this.h = Buffer.alloc(KEY_LEN);
			nameBytes.copy(this.h);
		} else this.h = sha256(nameBytes);
		this.ck = Buffer.from(this.h);
	}
	mixKey(ikm) {
		const [nextCk, tempK] = hkdf2(this.ck, ikm);
		this.ck.fill(0);
		this.ck = nextCk;
		this.cipher.initializeKey(tempK);
		tempK.fill(0);
	}
	mixHash(data) {
		this.h = sha256(Buffer.concat([this.h, Buffer.from(data)]));
	}
	encryptAndHash(plaintext) {
		const ct = this.cipher.encryptWithAd(this.h, plaintext);
		this.mixHash(ct);
		return ct;
	}
	decryptAndHash(ciphertext) {
		const pt = this.cipher.decryptWithAd(this.h, ciphertext);
		this.mixHash(ciphertext);
		return pt;
	}
	split() {
		const [k1, k2] = hkdf2(this.ck, EMPTY_BUF);
		this.ck.fill(0);
		this.cipher.destroy();
		const c1 = new NoiseCipherState(k1);
		const c2 = new NoiseCipherState(k2);
		k1.fill(0);
		k2.fill(0);
		return [c1, c2];
	}
};
/**
* Noise_IK 发起端（手机 / 客户端）：已知服务端静态公钥 `remoteStaticPub`。
*/
var NoiseInitiator = class {
	sPriv;
	sPub;
	rsPub;
	sym;
	ePriv = null;
	step = 0;
	constructor(options) {
		this.sPriv = requireKey32(options.localStaticPriv, "initiator static private key");
		this.sPub = options.localStaticPub !== void 0 ? requireKey32(options.localStaticPub, "initiator static public key") : x25519PublicFromPrivate(this.sPriv);
		this.rsPub = requireKey32(options.remoteStaticPub, "responder static public key");
		this.sym = new SymmetricState(NOISE_IK_PROTOCOL);
		this.sym.mixHash(options.prologue ?? EMPTY_BUF);
		this.sym.mixHash(this.rsPub);
	}
	/** 生成首条握手消息 `-> e, es, s, ss`（可注入确定性临时私钥用于金标向量测试）。 */
	writeMessage1(payload = EMPTY_BUF, ephemeralPriv) {
		if (this.step !== 0) throw new NoiseError("HANDSHAKE_ORDER", "writeMessage1 already called");
		const eph = ephemeralPriv !== void 0 ? {
			privateKey: requireKey32(ephemeralPriv, "ephemeral private key"),
			publicKey: x25519PublicFromPrivate(ephemeralPriv)
		} : generateX25519Keypair();
		this.ePriv = eph.privateKey;
		this.sym.mixHash(eph.publicKey);
		this.sym.mixKey(dh(this.ePriv, this.rsPub));
		const encS = this.sym.encryptAndHash(this.sPub);
		this.sym.mixKey(dh(this.sPriv, this.rsPub));
		const encPayload = this.sym.encryptAndHash(payload);
		this.step = 1;
		return Buffer.concat([
			eph.publicKey,
			encS,
			encPayload
		]);
	}
	/** 校验服务端响应 `<- e, ee, se` 并切入双向传输态。 */
	readMessage2(msg2) {
		if (this.step !== 1 || this.ePriv === null) throw new NoiseError("HANDSHAKE_ORDER", "readMessage2 called out of order");
		const buf = Buffer.from(msg2);
		if (buf.length < 48) throw new NoiseError("INVALID_MESSAGE", "Handshake message 2 too short");
		const rePub = buf.subarray(0, KEY_LEN);
		this.sym.mixHash(rePub);
		this.sym.mixKey(dh(this.ePriv, rePub));
		this.sym.mixKey(dh(this.sPriv, rePub));
		const payload = this.sym.decryptAndHash(buf.subarray(KEY_LEN));
		const [sendCipher, recvCipher] = this.sym.split();
		this.ePriv.fill(0);
		this.ePriv = null;
		this.step = 2;
		return {
			sendCipher,
			recvCipher,
			remoteStatic: Buffer.from(this.rsPub),
			payload
		};
	}
};
/**
* Noise_IK 响应端（电脑端网关）：接收 `msg1`，解密校验客户端静态公钥，生成 `msg2` 并产出双向 CipherState。
*/
var NoiseResponder = class {
	sPriv;
	sPub;
	prologue;
	constructor(options) {
		this.sPriv = requireKey32(options.localStaticPriv, "responder static private key");
		this.sPub = options.localStaticPub !== void 0 ? requireKey32(options.localStaticPub, "responder static public key") : x25519PublicFromPrivate(this.sPriv);
		this.prologue = Buffer.from(options.prologue ?? EMPTY_BUF);
	}
	/** 接受客户端 `msg1` 并一次性完成响应 `msg2` 构造与传输态切分。 */
	accept(msg1, responsePayload = EMPTY_BUF, ephemeralPriv) {
		const buf = Buffer.from(msg1);
		if (buf.length < 96) throw new NoiseError("INVALID_MESSAGE", "Handshake message 1 too short");
		const sym = new SymmetricState(NOISE_IK_PROTOCOL);
		sym.mixHash(this.prologue);
		sym.mixHash(this.sPub);
		const rePub = buf.subarray(0, KEY_LEN);
		sym.mixHash(rePub);
		sym.mixKey(dh(this.sPriv, rePub));
		const rsPub = sym.decryptAndHash(buf.subarray(KEY_LEN, 80));
		if (rsPub.length !== KEY_LEN) throw new NoiseError("INVALID_KEY", "Decrypted remote static key has invalid length");
		sym.mixKey(dh(this.sPriv, rsPub));
		const payload = sym.decryptAndHash(buf.subarray(80));
		const eph = ephemeralPriv !== void 0 ? {
			privateKey: requireKey32(ephemeralPriv, "ephemeral private key"),
			publicKey: x25519PublicFromPrivate(ephemeralPriv)
		} : generateX25519Keypair();
		sym.mixHash(eph.publicKey);
		sym.mixKey(dh(eph.privateKey, rePub));
		sym.mixKey(dh(eph.privateKey, rsPub));
		const encRespPayload = sym.encryptAndHash(responsePayload);
		eph.privateKey.fill(0);
		const [recvCipher, sendCipher] = sym.split();
		return {
			msg2: Buffer.concat([eph.publicKey, encRespPayload]),
			sendCipher,
			recvCipher,
			remoteStatic: rsPub,
			payload
		};
	}
};
/** 常量时间比较两个 32 字节密钥是否一致。 */
function keysEqual(a, b) {
	if (a.byteLength !== b.byteLength) return false;
	return timingSafeEqual(a, b);
}
//#endregion
//#region src/backends/types.ts
const BUILTIN_EXTERNAL_BACKEND_IDS = [
	"codex",
	"claude",
	"opencode",
	"antigravity",
	"openclaw",
	"deveco",
	"zcode"
];
[...BUILTIN_EXTERNAL_BACKEND_IDS];
const VALID_CUSTOM_ID_RE = /^[a-z][a-z0-9_-]{1,31}$/;
const RESERVED_BACKEND_IDS = /* @__PURE__ */ new Set([
	"dsh",
	"codex",
	"claude",
	"opencode",
	"antigravity",
	"openclaw",
	"deveco",
	"zcode",
	"all",
	"custom",
	"templates",
	"plugin",
	"plugins",
	"bridge",
	"http",
	"https",
	"file",
	"ws",
	"wss"
]);
function isValidCustomBackendId(id) {
	return VALID_CUSTOM_ID_RE.test(id) && !RESERVED_BACKEND_IDS.has(id);
}
const PREFIX_RE = /^([a-z][a-z0-9_-]{1,31}):(.+)$/;
const NON_BACKEND_SCHEMES = /* @__PURE__ */ new Set([
	"dsh",
	"http",
	"https",
	"file",
	"ws",
	"wss"
]);
/** 解析带前缀的跨后端会话 ID；无已知外部前缀时默认归属 DSH，保证老路径 100% 兼容。 */
function parseSessionId(sid) {
	const m = PREFIX_RE.exec(sid);
	if (!m) return {
		backend: "dsh",
		rawId: sid
	};
	const prefix = m[1];
	if (NON_BACKEND_SCHEMES.has(prefix)) return {
		backend: "dsh",
		rawId: sid
	};
	return {
		backend: prefix,
		rawId: m[2]
	};
}
/** 生成对外统一的会话 ID：DSH 保持原样，外部后端使用 `<backend>:<rawId>`。 */
function formatSessionId(backend, rawId) {
	if (backend === "dsh") return rawId;
	return `${backend}:${rawId}`;
}
const DSH_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: true,
	modelSwitch: true,
	reasoningEffort: true,
	planMode: true,
	goalMode: true,
	compact: true,
	fork: true,
	archivePin: true,
	webConsole: true,
	renameSession: true,
	deleteSession: false
};
//#endregion
//#region src/http-util.ts
/** 普通请求体上限 1 MiB；上传路由显式传入更大限额。 */
const DEFAULT_BODY_BYTES = 1 << 20;
/** 带 HTTP 状态码的请求错误，供顶层路由直接返回对应状态码。 */
var HttpError = class extends Error {
	status;
	constructor(status, message) {
		super(message);
		this.status = status;
	}
};
/** 判断网卡名是否属于 Clash/Mihomo 等代理 TUN 或本机虚拟交换机网卡。 */
function isVirtualTunInterface(name) {
	const clean = name.trim();
	if (clean === "") return false;
	if (/^(?:meta|mihomo|clash|flclash|sing-?box|v2rayn|nekoray|hiddify|loopback)$/i.test(clean)) return true;
	if (/^(?:clash|mihomo|sing-?box|flclash|vmware\s+network\s+adapter|virtualbox\s+host-only)/i.test(clean)) return true;
	if (/^vethernet\s*\((?:wsl|default\s+switch|nat)/i.test(clean)) return true;
	return false;
}
/** 判断是否为 Clash/Mihomo 等 TUN 虚拟网卡（198.18.0.0/15）或 APIPA 链路本地地址（169.254.0.0/16）。 */
function isVirtualOrLinkLocalV4(address) {
	const parts = address.split(".").map((p) => Number.parseInt(p, 10));
	if (parts.length !== 4 || parts.some((p) => !Number.isFinite(p))) return false;
	const a = parts[0];
	const b = parts[1];
	if (a === 198 && (b === 18 || b === 19)) return true;
	if (a === 169 && b === 254) return true;
	return false;
}
/** 判断 IPv6 地址是否为链路本地（fe80::/10）、ULA 私有网段（fc00::/7，如 Clash TUN 的 fdfe:...）或非全局可达地址。 */
function isNonGlobalV6(address) {
	const bare = (address.split("%")[0] ?? "").trim().toLowerCase();
	if (bare === "" || bare.startsWith("::")) return true;
	if (/^fe[89ab]/i.test(bare)) return true;
	if (/^f[cd]/i.test(bare)) return true;
	if (/^ff/i.test(bare)) return true;
	return false;
}
/** 枚举本机所有非回环 IPv4（过滤 TUN 虚拟网卡与链路本地地址）与全局可达 IPv6 地址。 */
function lanAddresses() {
	const out = [];
	const seen = /* @__PURE__ */ new Set();
	const nets = networkInterfaces();
	for (const [ifaceName, entries] of Object.entries(nets)) {
		if (entries === void 0 || isVirtualTunInterface(ifaceName)) continue;
		for (const entry of entries) {
			if (entry.internal) continue;
			const addr = entry.address.trim();
			if (addr === "" || seen.has(addr)) continue;
			const v4 = entry.family === "IPv4";
			const v6 = entry.family === "IPv6";
			if (v4) {
				if (isVirtualOrLinkLocalV4(addr)) continue;
				seen.add(addr);
				out.push(addr);
				continue;
			}
			if (v6 && !isNonGlobalV6(addr)) {
				seen.add(addr);
				out.push(addr);
			}
		}
	}
	return out;
}
/** 为 IPv6 字面量补上方括号后拼接端口。 */
function hostPort(address, port) {
	return address.includes(":") ? `[${address}]:${String(port)}` : `${address}:${String(port)}`;
}
/** 严格解析 IPv4 点分十进制为无符号 32 位整数；非法返回 -1。 */
function parseIpv4ToUint32(ip) {
	const clean = ip.trim();
	if (!/^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$/.test(clean)) return -1;
	const parts = clean.split(".");
	if (parts.length !== 4) return -1;
	let acc = 0;
	for (let i = 0; i < 4; i += 1) {
		const n = Number.parseInt(parts[i] ?? "", 10);
		if (!Number.isFinite(n) || n < 0 || n > 255) return -1;
		acc = (acc << 8 | n) >>> 0;
	}
	return acc;
}
/** 判断 IPv4 前两段是否属于 RFC1918 / 回环 / 链路本地 / RFC6598 共享地址空间（CGNAT/Tailscale）。 */
function isPrivateOrCgnatIpv4(a, b) {
	if (a === 127 || a === 10 || a === 0) return true;
	if (a === 192 && b === 168) return true;
	if (a === 172 && b >= 16 && b <= 31) return true;
	if (a === 100 && b >= 64 && b <= 127) return true;
	if (a === 169 && b === 254) return true;
	return false;
}
/** 枚举本机所有非回环、非代理 TUN 虚拟网卡的 IPv4 地址与真实子网掩码。 */
function localIpv4Interfaces() {
	const out = [];
	const seen = /* @__PURE__ */ new Set();
	const nets = networkInterfaces();
	for (const [ifaceName, entries] of Object.entries(nets)) {
		if (entries === void 0 || isVirtualTunInterface(ifaceName)) continue;
		for (const entry of entries) {
			if (entry.internal || entry.family !== "IPv4") continue;
			const addr = entry.address.trim();
			if (addr === "" || seen.has(addr) || isVirtualOrLinkLocalV4(addr)) continue;
			const ipInt = parseIpv4ToUint32(addr);
			if (ipInt < 0) continue;
			const rawMask = typeof entry.netmask === "string" ? entry.netmask.trim() : "";
			const maskInt = parseIpv4ToUint32(rawMask);
			seen.add(addr);
			out.push({
				address: addr,
				netmask: rawMask,
				ipInt,
				maskInt: maskInt >= 0 ? maskInt : 0
			});
		}
	}
	return out;
}
function extractHostBare(host) {
	if (typeof host !== "string" || host.trim().length === 0) return "";
	const trimmed = host.trim();
	const bracketed = trimmed.startsWith("[") ? trimmed.slice(1, trimmed.indexOf("]") >= 0 ? trimmed.indexOf("]") : void 0) : "";
	return ((bracketed !== "" ? bracketed : trimmed.split(":")[0] ?? "").split("%")[0] ?? "").trim().toLowerCase();
}
function normalizeRemoteIp(raw) {
	if (typeof raw !== "string") return "";
	let clean = raw.trim();
	if (clean.toLowerCase().startsWith("::ffff:")) clean = clean.slice(7);
	const zoneIdx = clean.indexOf("%");
	if (zoneIdx >= 0) clean = clean.slice(0, zoneIdx);
	return clean.toLowerCase();
}
function hasNonEmptyHeader(val) {
	if (typeof val === "string") return val.trim().length > 0;
	if (Array.isArray(val)) return val.some((item) => item.trim().length > 0);
	return false;
}
function hasReverseProxyHeaders(headers) {
	return hasNonEmptyHeader(headers["cf-connecting-ip"]) || hasNonEmptyHeader(headers["x-forwarded-for"]) || hasNonEmptyHeader(headers["x-forwarded-host"]);
}
/**
* 判断请求是否经由本机或局域网 Host 头到达。
* Cloudflare 等隧道从 127.0.0.1 转发，因此依据 Host 头而非 socket 对端区分内外网。
*/
function isLocalHostHeader(host) {
	if (typeof host !== "string" || host.length === 0) return true;
	const bare = extractHostBare(host);
	if (bare === "" || bare === "localhost" || bare === "127.0.0.1" || bare === "::1" || bare === "::" || bare === "0.0.0.0") return true;
	if (bare.includes(":")) {
		if (bare.startsWith("::ffff:")) {
			const mappedInt = parseIpv4ToUint32(bare.slice(7));
			if (mappedInt < 0) return false;
			return isPrivateOrCgnatIpv4(mappedInt >>> 24 & 255, mappedInt >>> 16 & 255);
		}
		return /^f[cd]/i.test(bare) || /^fe[89ab]/i.test(bare);
	}
	const ipInt = parseIpv4ToUint32(bare);
	if (ipInt < 0) return false;
	return isPrivateOrCgnatIpv4(ipInt >>> 24 & 255, ipInt >>> 16 & 255);
}
/**
* 综合反代转发头、Host 头、本机真实网卡子网与对端 IP 判断请求是否来自局域网直连：
* - 携带 Cloudflare/Nginx 反代转发头（cf-connecting-ip / x-forwarded-for / x-forwarded-host）一律判定为公网请求；
* - 标准私网 / 回环 / CGNAT（10/8、127/8、172.16..31/12、192.168/16、100.64..127/10、169.254/16）直接放行；
* - 若 Host 命中本机实际绑定的非标内网 IPv4（如 172.168.1.70 或企业自定义内网段），且对端 IP
*   落在同子网（至少 /8 掩码）/ 私网 / 回环或同 172.168/16 跨 VLAN 内网内，则判定为局域网直连；
* - 云服务器公网 IPv4 收到公网客户端访问时仍判定为公网请求，严守 allowRemote=false 安全边界。
*/
function isLocalRequest(req, nicsOverride) {
	if (hasReverseProxyHeaders(req.headers)) return false;
	const hostHeader = typeof req.headers.host === "string" ? req.headers.host : void 0;
	if (isLocalHostHeader(hostHeader)) return true;
	const hostIp = parseIpv4ToUint32(extractHostBare(hostHeader));
	if (hostIp < 0) return false;
	const nics = nicsOverride ?? localIpv4Interfaces();
	if (nics.find((nic) => nic.ipInt === hostIp) === void 0) return false;
	const peer = normalizeRemoteIp(req.socket?.remoteAddress);
	if (peer === "") return false;
	if (peer === "::1") return true;
	if (peer.includes(":")) return /^f[cd]/i.test(peer) || /^fe[89ab]/i.test(peer);
	const peerIp = parseIpv4ToUint32(peer);
	if (peerIp < 0) return false;
	const pa = peerIp >>> 24 & 255;
	const pb = peerIp >>> 16 & 255;
	if (isPrivateOrCgnatIpv4(pa, pb)) return true;
	for (const nic of nics) if (nic.maskInt >>> 24 === 255 && (peerIp & nic.maskInt) >>> 0 === (nic.ipInt & nic.maskInt) >>> 0) return true;
	const ha = hostIp >>> 24 & 255;
	const hb = hostIp >>> 16 & 255;
	if (ha === 172 && hb === 168 && pa === 172 && pb === 168) return true;
	return false;
}
/**
* 对局域网候选地址或完整 http(s) URL 按手机可达性排序，越小越优先。
* 同时识别裸 IP、host:port 以及 http:// / https:// 域名或地址。
*/
function lanRank(input) {
	const raw = input.trim();
	let host = raw;
	let scheme = "";
	if (/^https?:\/\//i.test(raw)) try {
		const parsed = new URL(raw);
		scheme = parsed.protocol.toLowerCase();
		host = parsed.hostname;
	} catch {
		return 8;
	}
	else if (raw.startsWith("[")) {
		const close = raw.indexOf("]");
		host = close > 1 ? raw.slice(1, close) : raw;
	} else if ((raw.match(/:/g) ?? []).length === 1) host = raw.split(":")[0] ?? raw;
	if (host.startsWith("[") && host.endsWith("]")) host = host.slice(1, -1);
	if (host.includes(":")) return 9;
	if (host.startsWith("192.168.")) return host.startsWith("192.168.56.") ? 6 : 0;
	if (host.startsWith("10.")) return host.startsWith("10.0.2.") ? 7 : 1;
	if (host.startsWith("172.")) {
		const second = Number.parseInt(host.split(".")[1] ?? "", 10);
		return second >= 16 && second <= 31 ? 5 : 2;
	}
	if (host.startsWith("100.")) {
		const second = Number.parseInt(host.split(".")[1] ?? "", 10);
		if (second >= 64 && second <= 127) return 4;
	}
	if (/^\d+\.\d+\.\d+\.\d+$/.test(host)) return 3;
	return scheme === "https:" ? 2 : 3;
}
/**
* 校验公网访问地址：允许空字符串（表示清空）；非空时必须为合法的 http:// 或 https:// URL。
*/
function validatePublicUrl(raw) {
	const trimmed = raw.trim();
	if (trimmed === "") return {
		ok: true,
		url: ""
	};
	if (/\s/.test(trimmed)) return {
		ok: false,
		error: "公网地址不能包含空格"
	};
	if (!/^https?:\/\//i.test(trimmed)) return {
		ok: false,
		error: "公网地址必须以 http:// 或 https:// 开头"
	};
	try {
		const parsed = new URL(trimmed);
		if (parsed.protocol !== "http:" && parsed.protocol !== "https:") return {
			ok: false,
			error: "公网地址协议仅支持 http:// 或 https://"
		};
		if (!parsed.hostname || parsed.hostname.length === 0) return {
			ok: false,
			error: "公网地址缺少有效的主机名或域名"
		};
		const cleanPath = parsed.pathname === "/" ? "" : parsed.pathname.replace(/\/+$/, "");
		return {
			ok: true,
			url: `${parsed.origin}${cleanPath}`
		};
	} catch {
		return {
			ok: false,
			error: "公网地址格式不合法，请填写完整的 http:// 或 https:// 地址"
		};
	}
}
/**
* 校验并归一化允许预览的本机开发端口列表（支持数组或逗号分隔字符串，范围 1..65535）。
*/
function parsePreviewPorts(raw) {
	const tokens = Array.isArray(raw) ? raw : typeof raw === "string" ? raw.split(/[,，\s]+/).filter((s) => s.length > 0) : [];
	if (!Array.isArray(raw) && typeof raw !== "string") return {
		ok: false,
		error: "previewPorts 必须是端口数组或逗号分隔的端口字符串"
	};
	const seen = /* @__PURE__ */ new Set();
	const ports = [];
	for (const item of tokens) {
		const str = String(item).trim();
		if (str === "") continue;
		if (!/^\d+$/.test(str)) return {
			ok: false,
			error: `端口号「${str}」不合法，请填写 1 到 65535 之间的整数`
		};
		const n = Number.parseInt(str, 10);
		if (!Number.isInteger(n) || n < 1 || n > 65535) return {
			ok: false,
			error: `端口号 ${String(n)} 超出范围（允许 1..65535）`
		};
		if (!seen.has(n)) {
			seen.add(n);
			ports.push(n);
		}
		if (ports.length > 64) return {
			ok: false,
			error: "最多允许配置 64 个预览端口"
		};
	}
	return {
		ok: true,
		ports
	};
}
/** 常量时间字符串比较，防时序侧信道。 */
function tokenMatches(given, expected) {
	if (given.length === 0 || expected.length === 0) return false;
	const a = Buffer.from(given, "utf8");
	const b = Buffer.from(expected, "utf8");
	if (a.length !== b.length) return false;
	return timingSafeEqual(a, b);
}
/** 从 Authorization: Bearer 头或查询参数 ?t= 提取访问令牌。 */
function presentedToken(req, url) {
	const header = req.headers.authorization;
	if (typeof header === "string" && header.toLowerCase().startsWith("bearer ")) return header.slice(7).trim();
	const query = url.searchParams.get("t");
	return query === null ? "" : query.trim();
}
/** 读取并解析有界 JSON 对象请求体；超限抛出 status=413 的 HttpError。 */
async function readJson(req, limit = DEFAULT_BODY_BYTES) {
	const chunks = [];
	let size = 0;
	for await (const chunk of req) {
		const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
		size += buf.length;
		if (size > limit) {
			req.resume();
			throw new HttpError(413, `body too large (limit ${String(limit)} bytes)`);
		}
		chunks.push(buf);
	}
	if (size === 0) return {};
	const text = Buffer.concat(chunks).toString("utf8");
	let parsed;
	try {
		parsed = JSON.parse(text);
	} catch {
		throw new HttpError(400, "body must be valid JSON");
	}
	if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) throw new HttpError(400, "body must be a JSON object");
	return parsed;
}
/** 发送 JSON 或纯文本响应（若响应头已发送则安全忽略）。 */
const send = (res, status, body) => {
	if (res.headersSent) return;
	const text = typeof body === "string" ? body : JSON.stringify(body);
	const headers = {
		"content-type": typeof body === "string" ? "text/plain; charset=utf-8" : "application/json; charset=utf-8",
		"content-length": String(Buffer.byteLength(text)),
		"access-control-allow-origin": "*",
		"access-control-allow-headers": "authorization,content-type,idempotency-key",
		"access-control-allow-methods": "GET,HEAD,POST,PATCH,OPTIONS",
		"cache-control": "no-store"
	};
	if (status === 413) headers.connection = "close";
	res.writeHead(status, headers);
	res.end(text);
};
//#endregion
//#region src/state.ts
/**
* 插件持久化状态、路径解析、原子落盘、日志轮转与配对码防爆破管理。
*/
const VERSION = "3.6.1";
const PAIR_TTL_MS = 900 * 1e3;
const PAIR_LOCK_MS = 300 * 1e3;
const PRESENCE_TTL_MS = 15 * 1e3;
const REMOTE_PAIR_TTL_MS = 180 * 1e3;
const REMOTE_PAIR_MAX_PENDING = 16;
const REMOTE_PAIR_PEER_LIMIT = 5;
const REMOTE_PAIR_WINDOW_MS = 300 * 1e3;
const PAIR_FAIL_MAP_CAP = 256;
const PAIR_FAIL_EXPIRE_MS = 600 * 1e3;
const MAX_LOG_BYTES = 5 * 1024 * 1024;
/** 统一解析 DSH 主目录，尊重 `DSH_HOME` 环境变量覆盖。 */
function dshHome() {
	const override = process.env.DSH_HOME;
	return override !== void 0 && override.length > 0 ? override : join(homedir(), ".dsh");
}
const statePath = () => join(dshHome(), "dsh-mobile.json");
/**
* 原子写入文件：先写入带 pid 与随机后缀的同目录临时文件，再 rename 覆盖目标。
*/
function atomicWriteSync(file, content, mode) {
	const temp = `${file}.${String(process.pid)}.${randomBytes(4).toString("hex")}.tmp`;
	try {
		mkdirSync(dirname(file), { recursive: true });
		if (mode !== void 0) writeFileSync(temp, content, {
			encoding: "utf8",
			mode
		});
		else writeFileSync(temp, content, "utf8");
		renameSync(temp, file);
		if (mode !== void 0) try {
			chmodSync(file, mode);
		} catch {}
	} catch (error) {
		try {
			unlinkSync(temp);
		} catch {}
		throw error;
	}
}
let stateCache = null;
/** 读取持久化状态（内存缓存 + mtime/size 校验，避免每次请求 readFileSync）。 */
function readState() {
	const file = statePath();
	let mtimeMs = -1;
	let size = -1;
	try {
		const st = statSync(file);
		mtimeMs = st.mtimeMs;
		size = st.size;
	} catch {
		stateCache = {
			file,
			mtimeMs: -1,
			size: -1,
			data: {}
		};
		return {};
	}
	if (stateCache !== null && stateCache.file === file && stateCache.mtimeMs === mtimeMs && stateCache.size === size) return stateCache.data;
	try {
		const parsed = JSON.parse(readFileSync(file, "utf8"));
		const data = parsed !== null && typeof parsed === "object" && !Array.isArray(parsed) ? parsed : {};
		stateCache = {
			file,
			mtimeMs,
			size,
			data
		};
		return data;
	} catch {
		return {};
	}
}
/** 合并补丁并原子写回 `dsh-mobile.json`（权限 0600），同步刷新内存缓存；永不覆盖丢失既有身份字段。 */
function writeState(patch, onError) {
	const file = statePath();
	const existing = readState();
	const cleanPatch = {};
	for (const [k, v] of Object.entries(patch)) if (v !== void 0) cleanPatch[k] = v;
	const next = {
		...existing,
		...cleanPatch
	};
	try {
		atomicWriteSync(file, `${JSON.stringify(next, null, 2)}\n`, 384);
		try {
			const st = statSync(file);
			stateCache = {
				file,
				mtimeMs: st.mtimeMs,
				size: st.size,
				data: next
			};
		} catch {
			stateCache = {
				file,
				mtimeMs: Date.now(),
				size: 0,
				data: next
			};
		}
		return true;
	} catch (error) {
		onError?.(error);
		return false;
	}
}
/** 当前配对偏好（默认开启局域网、公网与免费云通道开关，兼容已有升级用户）。 */
function pairPrefs() {
	const raw = readState().pair;
	const envPublic = process.env.DSH_MOBILE_PUBLIC_URL;
	const envCloudRelay = process.env.DSH_MOBILE_CLOUD_RELAY_ENABLED;
	const cloudRelayDefault = envCloudRelay === "0" || envCloudRelay === "false" ? false : true;
	return {
		allowLan: raw?.allowLan !== false,
		allowRemote: raw?.allowRemote !== false,
		publicUrl: typeof raw?.publicUrl === "string" ? raw.publicUrl : typeof envPublic === "string" ? envPublic : "",
		cloudRelayEnabled: typeof raw?.cloudRelayEnabled === "boolean" ? raw.cloudRelayEnabled : cloudRelayDefault
	};
}
/** 当前提问回答模式（默认 `phone`）。 */
function answerMode() {
	return readState().answerMode === "desktop" ? "desktop" : "phone";
}
/** 是否允许手机使用远程交互终端（默认 `true`）。 */
function allowTerminal() {
	return readState().allowTerminal !== false;
}
/** 是否允许手机查看与操控电脑远程桌面（默认 `false`，需电脑端显式开启）。 */
function allowRemoteDesktop() {
	return readState().allowRemoteDesktop === true;
}
/** 允许手机预览的本机 127.0.0.1 端口白名单（默认 `[]`）。 */
function previewPorts() {
	const raw = readState().previewPorts;
	if (!Array.isArray(raw)) return [];
	const out = [];
	const seen = /* @__PURE__ */ new Set();
	for (const item of raw) {
		const n = Number(item);
		if (Number.isInteger(n) && n >= 1 && n <= 65535 && !seen.has(n)) {
			seen.add(n);
			out.push(n);
		}
	}
	return out;
}
/** 读取已启用的外部 Agent 后端开关（默认全部关闭，保障本机权限边界）。 */
function enabledBackends() {
	const raw = readState().enabledBackends;
	if (!raw || typeof raw !== "object") return {};
	const out = {};
	for (const [k, v] of Object.entries(raw)) if (v === true) out[k] = true;
	return out;
}
/** 持久化某个外部 Agent 后端的开关状态。 */
function setBackendEnabled(id, enabled) {
	const next = enabledBackends();
	if (enabled) next[id] = true;
	else delete next[id];
	writeState({ enabledBackends: next });
}
/** 读取用户自定义的 ACP 引擎列表。 */
function customBackends() {
	const raw = readState().customBackends;
	if (!Array.isArray(raw)) return [];
	const out = [];
	const seen = /* @__PURE__ */ new Set();
	for (const item of raw) {
		if (!item || typeof item !== "object") continue;
		const o = item;
		const id = typeof o.id === "string" ? o.id.trim().toLowerCase() : "";
		const label = typeof o.label === "string" ? o.label.trim() : "";
		const command = typeof o.command === "string" ? o.command.trim() : "";
		if (!id || !label || !command || seen.has(id) || !isValidCustomBackendId(id)) continue;
		seen.add(id);
		const args = Array.isArray(o.args) ? o.args.map((a) => typeof a === "string" ? a.trim() : "").filter((a) => a.length > 0).slice(0, 24) : [];
		out.push({
			id,
			label,
			command,
			args,
			autoApprove: o.autoApprove === true,
			templateId: typeof o.templateId === "string" ? o.templateId : void 0,
			createdAt: typeof o.createdAt === "number" && Number.isFinite(o.createdAt) ? o.createdAt : Date.now()
		});
	}
	return out;
}
/** 新增或覆盖一条自定义 ACP 引擎配置。 */
function upsertCustomBackendState(spec) {
	const list = customBackends().filter((x) => x.id !== spec.id);
	list.push(spec);
	writeState({ customBackends: list });
	return list;
}
/** 删除一条自定义 ACP 引擎配置。 */
function removeCustomBackendState(id) {
	const cleanId = id.trim().toLowerCase();
	const list = customBackends().filter((x) => x.id !== cleanId);
	writeState({ customBackends: list });
	return list;
}
/** 各引擎配套桥接插件的手机远程工具审批开关（默认关闭，不阻断桌面端正常操作）。 */
function bridgeApprovalMap() {
	const raw = readState().bridgeApproval;
	if (!raw || typeof raw !== "object") return {};
	const out = {};
	for (const [k, v] of Object.entries(raw)) if (v === true) out[k] = true;
	return out;
}
function setBridgeApproval(backendId, enabled) {
	const next = bridgeApprovalMap();
	if (enabled) next[backendId] = true;
	else delete next[backendId];
	writeState({ bridgeApproval: next });
}
const MAX_EXTERNAL_SESSION_META = 600;
function externalSessionMetaMap() {
	const raw = readState().externalSessionMeta;
	if (!raw || typeof raw !== "object" || Array.isArray(raw)) return {};
	const out = {};
	for (const [k, v] of Object.entries(raw)) {
		if (!v || typeof v !== "object" || Array.isArray(v)) continue;
		const o = v;
		out[k] = {
			title: typeof o.title === "string" && o.title.trim() !== "" ? o.title.trim() : void 0,
			pinned: typeof o.pinned === "boolean" ? o.pinned : void 0,
			archived: typeof o.archived === "boolean" ? o.archived : void 0,
			deleted: typeof o.deleted === "boolean" ? o.deleted : void 0,
			updatedAt: typeof o.updatedAt === "number" && Number.isFinite(o.updatedAt) ? o.updatedAt : void 0
		};
	}
	return out;
}
function getExternalSessionMeta(backendId, rawId) {
	return externalSessionMetaMap()[`${backendId}:${rawId}`] ?? {};
}
function patchExternalSessionMeta(backendId, rawId, patch) {
	const key = `${backendId}:${rawId}`;
	const map = externalSessionMetaMap();
	const next = {
		...map[key] ?? {},
		...patch,
		updatedAt: Date.now()
	};
	if (next.title !== void 0 && next.title.trim() === "") delete next.title;
	if (next.pinned === false) delete next.pinned;
	if (next.archived === false) delete next.archived;
	if (next.deleted === false) delete next.deleted;
	if (!next.title && !next.pinned && !next.archived && !next.deleted) delete map[key];
	else map[key] = next;
	const keys = Object.keys(map);
	if (keys.length > MAX_EXTERNAL_SESSION_META) {
		const removable = keys.filter((k) => !map[k]?.pinned && !map[k]?.archived).sort((a, b) => (map[a]?.updatedAt ?? 0) - (map[b]?.updatedAt ?? 0));
		while (Object.keys(map).length > MAX_EXTERNAL_SESSION_META && removable.length > 0) {
			const victim = removable.shift();
			if (victim) delete map[victim];
		}
	}
	writeState({ externalSessionMeta: map });
	return next;
}
function clearExternalSessionMeta(backendId, rawId) {
	const key = `${backendId}:${rawId}`;
	const map = externalSessionMetaMap();
	if (key in map) {
		delete map[key];
		writeState({ externalSessionMeta: map });
	}
}
/** 本机 Bridge 独立密钥文件路径（权限 0600，仅 127.0.0.1 Hook 脚本可读，与手机配对令牌完全隔离）。 */
const bridgeSecretPath = () => join(dshHome(), "bridge-secret.key");
let cachedBridgeSecret = "";
/** 读取或首次生成本机 Bridge 独立密钥（绝不写入日志或对外暴露）。 */
function resolveBridgeSecret() {
	if (cachedBridgeSecret.length >= 24) return cachedBridgeSecret;
	const file = bridgeSecretPath();
	try {
		if (existsSync(file)) {
			const existing = readFileSync(file, "utf8").trim();
			if (existing.length >= 24) {
				cachedBridgeSecret = existing;
				return cachedBridgeSecret;
			}
		}
	} catch {}
	const secret = randomBytes(32).toString("base64url");
	atomicWriteSync(file, `${secret}\n`, 384);
	cachedBridgeSecret = secret;
	return secret;
}
/** 读取或首次铸造 Bearer 令牌（绝不向日志打印明文）。 */
function resolveToken(fromConfig) {
	if (fromConfig !== void 0 && fromConfig.length > 0) return fromConfig;
	const env = process.env.DSH_MOBILE_TOKEN;
	if (env !== void 0 && env.length > 0) return env;
	const existing = readState().token;
	if (typeof existing === "string" && existing.length >= 16) return existing;
	const token = randomBytes(24).toString("base64url");
	writeState({ token });
	return token;
}
/** 读取或首次生成持久 `hostId`（UUID v4，后续永久不变）。 */
function resolveHostId() {
	const existing = readState().hostId;
	if (typeof existing === "string" && existing.trim().length > 0) return existing.trim();
	const hostId = randomUUID();
	writeState({ hostId });
	return hostId;
}
/** 读取或首次生成本机连接官方免费云通道的 TOFU 鉴权密钥（绝不对外暴露）。 */
function resolveCloudRelaySecret() {
	const existing = readState().cloudRelaySecret;
	if (typeof existing === "string" && existing.trim().length >= 24) return existing.trim();
	const secret = randomBytes(32).toString("base64url");
	writeState({ cloudRelaySecret: secret });
	return secret;
}
/** 读取或首次生成 32 字节 X25519 静态密钥对（标准 Base64 落盘）。 */
function resolveE2eeKeypair() {
	const state = readState();
	if (typeof state.e2eePriv === "string" && state.e2eePriv.trim().length > 0) try {
		const privBuf = decodeBase64Flexible(state.e2eePriv);
		if (privBuf.length === 32) {
			const priv = privBuf.toString("base64");
			const pub = x25519PublicFromPrivate(privBuf).toString("base64");
			if (state.e2eePriv !== priv || state.e2eePub !== pub) writeState({
				e2eePriv: priv,
				e2eePub: pub
			});
			return {
				priv,
				pub
			};
		}
	} catch {}
	const pair = generateX25519Keypair();
	const priv = pair.privateKey.toString("base64");
	const pub = pair.publicKey.toString("base64");
	writeState({
		e2eePriv: priv,
		e2eePub: pub
	});
	return {
		priv,
		pub
	};
}
const MAX_PAIRED_DEVICES = 64;
/** 读取已配对设备列表（按最近活跃时间倒序）。 */
function pairedDevices() {
	const raw = readState().devices;
	if (!Array.isArray(raw)) return [];
	const out = [];
	for (const item of raw) {
		if (item === null || typeof item !== "object") continue;
		const r = item;
		const deviceId = typeof r.deviceId === "string" ? r.deviceId.trim() : "";
		const pubKey = typeof r.pubKey === "string" ? r.pubKey.trim() : "";
		if (deviceId === "" || pubKey === "") continue;
		out.push({
			deviceId,
			pubKey,
			name: typeof r.name === "string" && r.name.trim() !== "" ? r.name.trim() : "未命名设备",
			createdAt: typeof r.createdAt === "number" && Number.isFinite(r.createdAt) ? r.createdAt : 0,
			lastSeenAt: typeof r.lastSeenAt === "number" && Number.isFinite(r.lastSeenAt) ? r.lastSeenAt : 0,
			revoked: r.revoked === true
		});
	}
	out.sort((a, b) => b.lastSeenAt - a.lastSeenAt);
	return out;
}
/** 写入或更新已配对设备记录。 */
function upsertPairedDevice(entry) {
	const list = pairedDevices();
	const idx = list.findIndex((d) => d.deviceId === entry.deviceId);
	if (idx >= 0) list[idx] = {
		...list[idx],
		...entry
	};
	else list.push({ ...entry });
	list.sort((a, b) => b.lastSeenAt - a.lastSeenAt);
	const bounded = list.slice(0, MAX_PAIRED_DEVICES);
	writeState({ devices: bounded });
	return bounded;
}
/** 撤销或恢复指定设备授权。 */
function setDeviceRevoked(deviceId, revoked) {
	const list = pairedDevices();
	const idx = list.findIndex((d) => d.deviceId === deviceId);
	if (idx < 0) return { ok: false };
	list[idx] = {
		...list[idx],
		revoked
	};
	writeState({ devices: list });
	return {
		ok: true,
		devices: list
	};
}
const MAX_PUSH_TARGETS = 8;
const PUSH_TARGET_TTL_MS = 720 * 60 * 60 * 1e3;
/** 读取已注册的手机推送目标列表（按更新时间倒序，自动按 deviceId / pushToken 去重并剔除超 30 天僵尸项）。 */
function pushTargets() {
	const raw = readState().pushTargets;
	if (!Array.isArray(raw)) return [];
	const now = Date.now();
	const parsed = [];
	for (const item of raw) {
		if (!item || typeof item !== "object") continue;
		const r = item;
		const pushToken = typeof r.pushToken === "string" ? r.pushToken.trim() : "";
		if (pushToken.length < 16) continue;
		const updatedAt = Number(r.updatedAt) || 0;
		if (updatedAt > 0 && now - updatedAt > PUSH_TARGET_TTL_MS) continue;
		parsed.push({
			deviceId: typeof r.deviceId === "string" && r.deviceId.trim() !== "" ? r.deviceId.trim() : pushToken.slice(0, 16),
			pushToken,
			relayUrl: typeof r.relayUrl === "string" && r.relayUrl.trim() !== "" ? r.relayUrl.trim() : "https://feedback.juo.de5.net",
			relaySecret: typeof r.relaySecret === "string" ? r.relaySecret.trim() : "",
			enabled: r.enabled !== false,
			bgOnly: r.bgOnly !== false,
			showTitle: r.showTitle !== false,
			updatedAt
		});
	}
	parsed.sort((a, b) => b.updatedAt - a.updatedAt);
	const out = [];
	const seenDev = /* @__PURE__ */ new Set();
	const seenTok = /* @__PURE__ */ new Set();
	for (const item of parsed) {
		if (seenDev.has(item.deviceId) || seenTok.has(item.pushToken)) continue;
		seenDev.add(item.deviceId);
		seenTok.add(item.pushToken);
		out.push(item);
	}
	return out;
}
/** 写入或更新手机 Push Token 与推送偏好（按 deviceId 与 pushToken 双重去重，清理超 30 天过期项，上限 8 条）。 */
function upsertPushTarget(reg) {
	const now = Date.now();
	const current = pushTargets();
	const matched = current.find((t) => t.deviceId === reg.deviceId || t.pushToken === reg.pushToken);
	const keptSecret = reg.relaySecret.trim() !== "" ? reg.relaySecret.trim() : matched?.relaySecret ?? "";
	const list = current.filter((t) => t.deviceId !== reg.deviceId && t.pushToken !== reg.pushToken && !(t.updatedAt > 0 && now - t.updatedAt > PUSH_TARGET_TTL_MS));
	list.unshift({
		...reg,
		relaySecret: keptSecret,
		updatedAt: now
	});
	const bounded = list.slice(0, MAX_PUSH_TARGETS);
	writeState({ pushTargets: bounded });
	return bounded;
}
/** 按 deviceId 或 pushToken 移除失效的手机推送目标。 */
function removePushTarget(deviceIdOrToken) {
	const clean = deviceIdOrToken.trim();
	if (clean === "") return pushTargets();
	const next = pushTargets().filter((t) => t.deviceId !== clean && t.pushToken !== clean);
	writeState({ pushTargets: next });
	return next;
}
/** 生成 6 位密码学随机数字码。 */
function freshPairCode() {
	return String(randomInt(0, 1e6)).padStart(6, "0");
}
/** 生成二维码承载的 `dshmobile://pair?...` 深链，公网域名隧道优先排在首个备选。 */
function pairPayload(base, code, alts = []) {
	const list = alts.filter((one) => one.length > 0 && one !== base);
	const tunnel = list.find((one) => {
		if (/^https:\/\//i.test(one)) return true;
		if (/^http:\/\//i.test(one)) try {
			const parsed = new URL(one);
			const host = parsed.hostname;
			return !(/^\d+\.\d+\.\d+\.\d+$/.test(host) || host.includes(":")) && !isLocalHostHeader(parsed.host);
		} catch {
			return false;
		}
		return false;
	}) ?? "";
	const kept = list.filter((one) => one !== tunnel).slice(0, tunnel !== "" ? 3 : 4);
	const extra = (tunnel !== "" ? [tunnel, ...kept] : kept).map((one) => `&a=${encodeURIComponent(one)}`).join("");
	return `dshmobile://pair?b=${encodeURIComponent(base)}&c=${encodeURIComponent(code)}${extra}`;
}
/** 计算本机局域网可拨号的基础 URL 列表（IPv4 按可达性排前，IPv6 兜底）。 */
function lanBases(port) {
	const all = lanAddresses();
	const v6 = all.filter((address) => address.includes(":") && !/^f[cd]/i.test(address));
	return [...all.filter((address) => !address.includes(":")).sort((left, right) => lanRank(left) - lanRank(right)), ...v6].map((address) => `http://${hostPort(address, port)}`);
}
/** 追加诊断日志；超过 5 MiB 自动轮转为 `.1`。 */
async function record(file, line) {
	if (file.length === 0) return;
	try {
		await mkdir(dirname(file), { recursive: true });
		try {
			if ((await stat(file)).size >= MAX_LOG_BYTES) {
				const backup = `${file}.1`;
				await unlink(backup).catch(() => void 0);
				await rename(file, backup).catch(() => void 0);
			}
		} catch {}
		await appendFile(file, `${(/* @__PURE__ */ new Date()).toISOString()} pid=${String(process.pid)} ${line}\n`, "utf8");
	} catch {}
}
/**
* 配对状态与防爆破控制器：
* 1) `pairFails` 有界（上限 256 + 10 分钟过期清理）；
* 2) 每个 6 位配对码自身记录 `fails`，累计错满 8 次立即作废并自动旋转新码；
* 3) 远程隧道经 127.0.0.1 转发时优先按转发头识别来源，避免把本机回环整体锁死；
* 4) 远程配对审批队列（`remoteRequests`）有界限流，4 位核对码人工确认后单次领取令牌。
*/
var PairingRuntime = class {
	pairCode = null;
	pairFails = /* @__PURE__ */ new Map();
	remoteRequests = /* @__PURE__ */ new Map();
	remotePeerTimes = /* @__PURE__ */ new Map();
	phoneSeenAt = 0;
	port;
	logFile;
	resolveEffectivePublicUrl;
	getCloudRelaySnapshot;
	constructor(port, logFile, opts) {
		this.port = port;
		this.logFile = logFile;
		this.resolveEffectivePublicUrl = opts?.effectivePublicUrl ?? (() => {
			const p = pairPrefs();
			return p.allowRemote ? p.publicUrl.trim() : "";
		});
		this.getCloudRelaySnapshot = opts?.cloudRelaySnapshot ?? (() => null);
	}
	pruneFails(now) {
		for (const [peer, item] of this.pairFails) if (now - item.updatedAt > PAIR_FAIL_EXPIRE_MS && item.until <= now) this.pairFails.delete(peer);
		while (this.pairFails.size > PAIR_FAIL_MAP_CAP) {
			const oldest = this.pairFails.keys().next().value;
			if (oldest === void 0) break;
			this.pairFails.delete(oldest);
		}
	}
	/** 解析限流键：若经本机回环代理外网隧道请求，结合转发客户端 IP 区分来源。 */
	peerKey(remoteAddress, local, headers) {
		const rawPeer = remoteAddress ?? "?";
		if (!local && (rawPeer === "127.0.0.1" || rawPeer === "::1" || rawPeer === "::ffff:127.0.0.1")) {
			const cf = headers["cf-connecting-ip"];
			if (typeof cf === "string" && cf.trim().length > 0) return `cf:${cf.trim()}`;
			const xff = headers["x-forwarded-for"];
			if (typeof xff === "string" && xff.trim().length > 0) {
				const first = xff.split(",")[0]?.trim() ?? "";
				if (first.length > 0) return `xff:${first}`;
			}
			return `tunnel:${String(headers.host ?? "remote")}`;
		}
		return rawPeer;
	}
	/** 获取当前有效配对码（过期则自动换新）。 */
	ensurePair() {
		if (this.pairCode === null || this.pairCode.expiresAt <= Date.now()) {
			this.pairCode = {
				code: freshPairCode(),
				expiresAt: Date.now() + PAIR_TTL_MS,
				fails: 0
			};
			record(this.logFile, `pair code minted ttl=${String(PAIR_TTL_MS)}`);
		}
		return this.pairCode;
	}
	/** 立即作废旧码并铸造新 6 位配对码。 */
	rotatePair(clearPeerLocks = false) {
		this.pairCode = {
			code: freshPairCode(),
			expiresAt: Date.now() + PAIR_TTL_MS,
			fails: 0
		};
		if (clearPeerLocks) this.pairFails.clear();
		record(this.logFile, "pair code rotated");
		return this.pairCode;
	}
	/** 检查该 peer 是否处于冷却锁定期。 */
	lockedUntil(peer, now = Date.now()) {
		this.pruneFails(now);
		const gate = this.pairFails.get(peer);
		return gate !== void 0 && gate.until > now ? gate.until : 0;
	}
	/** 在读取请求体前预占一次尝试计数，防止并发猜码共享同一次计数。 */
	reserveAttempt(peer, now = Date.now()) {
		this.pruneFails(now);
		const gate = this.pairFails.get(peer);
		const expired = gate !== void 0 && gate.until !== 0 && gate.until <= now;
		const attempt = gate === void 0 || expired ? {
			n: 1,
			until: 0,
			updatedAt: now
		} : {
			n: gate.n + 1,
			until: 0,
			updatedAt: now
		};
		this.pairFails.delete(peer);
		this.pairFails.set(peer, attempt);
		this.pruneFails(now);
		return attempt;
	}
	/**
	* 核验配对码：
	* - 成功：旋转新码并清除该 peer 失败记录；
	* - 失败：累增 peer 失败次数与配对码自身 `fails`，满 8 次立即作废旧码并旋转新码。
	*/
	verifyClaim(peer, attempt, given, isLoopbackTunnel) {
		const pending = this.ensurePair();
		if (given.length === 6 && tokenMatches(given, pending.code)) {
			this.rotatePair(false);
			this.pairFails.delete(peer);
			this.phoneSeenAt = Date.now();
			return { ok: true };
		}
		pending.fails += 1;
		let rotated = false;
		if (pending.fails >= 8) {
			this.rotatePair(false);
			rotated = true;
			record(this.logFile, `pair code burned after ${String(8)} wrong claims; rotated`);
		}
		const lockPeer = !isLoopbackTunnel && attempt.n >= 8;
		const next = {
			n: attempt.n,
			until: lockPeer ? Date.now() + PAIR_LOCK_MS : 0,
			updatedAt: Date.now()
		};
		this.pairFails.set(peer, next);
		const codeLeft = Math.max(0, 8 - pending.fails);
		const peerLeft = Math.max(0, 8 - next.n);
		return {
			ok: false,
			left: rotated ? 0 : Math.min(codeLeft, peerLeft),
			rotated
		};
	}
	pruneRemoteRequests(now = Date.now()) {
		for (const [id, rec] of this.remoteRequests) if (rec.expiresAt <= now || rec.claimed) this.remoteRequests.delete(id);
		while (this.remoteRequests.size > REMOTE_PAIR_MAX_PENDING) {
			const oldest = this.remoteRequests.keys().next().value;
			if (oldest === void 0) break;
			this.remoteRequests.delete(oldest);
		}
		for (const [peer, times] of this.remotePeerTimes) {
			const kept = times.filter((t) => now - t < REMOTE_PAIR_WINDOW_MS);
			if (kept.length === 0) this.remotePeerTimes.delete(peer);
			else this.remotePeerTimes.set(peer, kept);
		}
	}
	/** 新设备发起远程配对申请：按 peer 限流，生成 4 位人工核对码与单次轮询秘钥。 */
	createRemoteRequest(peer, rawDeviceName, local) {
		const now = Date.now();
		this.pruneRemoteRequests(now);
		const times = this.remotePeerTimes.get(peer) ?? [];
		if (times.length >= REMOTE_PAIR_PEER_LIMIT) {
			const oldest = times[0] ?? now;
			return {
				ok: false,
				retryAfterSec: Math.max(5, Math.ceil((REMOTE_PAIR_WINDOW_MS - (now - oldest)) / 1e3))
			};
		}
		times.push(now);
		this.remotePeerTimes.set(peer, times);
		const cleanName = rawDeviceName.replace(/[\r\n\t]+/g, " ").trim().slice(0, 48);
		const rec = {
			id: randomBytes(12).toString("hex"),
			secret: randomBytes(16).toString("hex"),
			verifyCode: String(randomInt(0, 1e4)).padStart(4, "0"),
			deviceName: cleanName.length > 0 ? cleanName : "鸿蒙设备",
			source: local ? "lan" : "remote",
			peer,
			status: "pending",
			createdAt: now,
			expiresAt: now + REMOTE_PAIR_TTL_MS,
			claimed: false
		};
		this.remoteRequests.set(rec.id, rec);
		this.pruneRemoteRequests(now);
		record(this.logFile, `remote pair request id=${rec.id.slice(0, 8)} source=${rec.source} dev=${rec.deviceName}`);
		return {
			ok: true,
			request: rec
		};
	}
	/** 列出全部待审批的远程配对申请（不含轮询 secret，按最新排序）。 */
	listPendingRemoteRequests() {
		this.pruneRemoteRequests();
		const list = [];
		for (const rec of this.remoteRequests.values()) if (rec.status === "pending" && !rec.claimed) list.push({
			id: rec.id,
			verifyCode: rec.verifyCode,
			deviceName: rec.deviceName,
			source: rec.source,
			createdAt: rec.createdAt,
			expiresAt: rec.expiresAt
		});
		list.sort((a, b) => b.createdAt - a.createdAt);
		return list;
	}
	/** 电脑端或已配对手机审批一条远程配对申请。 */
	decideRemoteRequest(id, approve) {
		const now = Date.now();
		this.pruneRemoteRequests(now);
		const rec = this.remoteRequests.get(id);
		if (rec === void 0 || rec.claimed) return {
			ok: false,
			error: "该配对申请已过期或已处理"
		};
		if (rec.status !== "pending") return {
			ok: false,
			error: "该配对申请已处理完成"
		};
		rec.status = approve ? "approved" : "rejected";
		rec.expiresAt = Math.max(rec.expiresAt, now + 6e4);
		record(this.logFile, `remote pair ${rec.status} id=${rec.id.slice(0, 8)} dev=${rec.deviceName}`);
		return {
			ok: true,
			status: rec.status
		};
	}
	/** 新设备凭 requestId + secret 轮询审批状态；批准后仅允许单次领取。 */
	pollRemoteRequest(id, secret) {
		const now = Date.now();
		this.pruneRemoteRequests(now);
		const rec = this.remoteRequests.get(id);
		if (rec === void 0 || rec.claimed || secret.length === 0 || !tokenMatches(secret, rec.secret)) return { status: "expired" };
		if (rec.status === "pending") return {
			status: "pending",
			expiresAt: rec.expiresAt
		};
		if (rec.status === "rejected") {
			rec.claimed = true;
			this.remoteRequests.delete(id);
			return { status: "rejected" };
		}
		rec.claimed = true;
		this.remoteRequests.delete(id);
		this.phoneSeenAt = now;
		record(this.logFile, `remote pair claimed id=${id.slice(0, 8)} dev=${rec.deviceName}`);
		return { status: "approved" };
	}
	/** 生成适合远程分发的一次性配对口令（若已开启公网访问则公网地址置首位，局域网列为备选）。 */
	buildRemoteInvitePayload(rotate = false) {
		const prefs = pairPrefs();
		const pending = rotate ? this.rotatePair(false) : this.ensurePair();
		const lan = prefs.allowLan ? lanBases(this.port) : [];
		const tunnelUrl = prefs.allowRemote ? this.resolveEffectivePublicUrl().trim() : "";
		const base = tunnelUrl.length > 0 ? tunnelUrl : lan[0] ?? "";
		const alts = [...lan, tunnelUrl].filter((one) => one.length > 0 && one !== base);
		const payload = base.length > 0 ? pairPayload(base, pending.code, alts) : "";
		return {
			ok: payload.length > 0,
			payload,
			code: pending.code,
			expiresAt: pending.expiresAt,
			base,
			alts,
			host: hostname(),
			allowRemote: prefs.allowRemote,
			publicUrl: tunnelUrl
		};
	}
	/** 构造桌面设置面板与 `/api/pair/state` 共享的状态快照（不含明文 token）。 */
	snapshot() {
		const prefs = pairPrefs();
		const pending = this.ensurePair();
		const lan = lanBases(this.port);
		const tunnelUrl = prefs.allowRemote ? this.resolveEffectivePublicUrl().trim() : "";
		const primary = prefs.allowLan && lan.length > 0 ? lan[0] : tunnelUrl;
		const restLan = lan.slice(1).filter((one) => one !== primary);
		const v4rest = restLan.filter((one) => !one.includes("["));
		const v6rest = restLan.filter((one) => one.includes("["));
		const alts = [
			tunnelUrl,
			...v4rest,
			...v6rest
		].filter((one) => one.length > 0 && one !== primary);
		const remoteInvite = this.buildRemoteInvitePayload(false);
		const cloudRelay = this.getCloudRelaySnapshot();
		return {
			ok: true,
			host: hostname(),
			hostId: resolveHostId(),
			e2ee: true,
			e2eePub: resolveE2eeKeypair().pub,
			devices: pairedDevices(),
			pendingPairRequests: this.listPendingRemoteRequests(),
			remotePayload: remoteInvite.payload,
			version: VERSION,
			port: this.port,
			code: pending.code,
			expiresAt: pending.expiresAt,
			allowLan: prefs.allowLan,
			allowRemote: prefs.allowRemote,
			publicUrl: prefs.publicUrl,
			effectivePublicUrl: tunnelUrl,
			cloudRelayEnabled: prefs.cloudRelayEnabled,
			cloudRelay,
			answerMode: answerMode(),
			allowTerminal: allowTerminal(),
			allowRemoteDesktop: allowRemoteDesktop(),
			previewPorts: previewPorts(),
			lan,
			alts,
			base: primary,
			phoneSeenAt: this.phoneSeenAt,
			phoneOnline: this.phoneSeenAt > 0 && Date.now() - this.phoneSeenAt < 6e5,
			sessions: true
		};
	}
};
/** 幂等请求体摘要（SHA-256 前 32 位十六进制）。 */
const hashText = (text) => createHash("sha256").update(text).digest("hex").slice(0, 32);
//#endregion
//#region src/task-steps.ts
const MAX_STEPS = 80;
const MAX_TITLE_CHARS = 220;
const MAX_DETAIL_CHARS = 180;
/** 归一化各引擎的状态枚举字符串。 */
function normalizeTaskStatus(raw) {
	if (typeof raw !== "string") return "pending";
	const norm = raw.trim().toLowerCase().replace(/[\s-]+/g, "_");
	if (norm === "done" || norm === "completed" || norm === "complete" || norm === "finished" || norm === "success" || norm === "ok") return "done";
	if (norm === "in_progress" || norm === "inprogress" || norm === "running" || norm === "active" || norm === "working" || norm === "doing") return "in_progress";
	if (norm === "failed" || norm === "error" || norm === "errored" || norm === "err") return "failed";
	if (norm === "skipped" || norm === "skip" || norm === "cancelled" || norm === "canceled" || norm === "dropped") return "skipped";
	return "pending";
}
/** 宽松解析 JSON 字符串（兼容 Antigravity 转录中可能存在的双重 JSON 编码参数）。 */
function parseJsonMaybe(raw, depth = 0) {
	if (typeof raw !== "string" || depth >= 2) return raw;
	const s = raw.trim();
	if (s.length < 2) return raw;
	const first = s[0];
	if (first !== "{" && first !== "[" && first !== "\"") return raw;
	try {
		const parsed = JSON.parse(s);
		if (typeof parsed === "string") return parseJsonMaybe(parsed, depth + 1);
		return parsed;
	} catch {
		return raw;
	}
}
function firstText(...vals) {
	for (const v of vals) if (typeof v === "string") {
		const clean = v.replace(/\s+/g, " ").trim();
		if (clean !== "") return clean;
	}
	return "";
}
/** 将异构数组（steps / todos / plan / entries）解析为归一化 `TaskStep[]`。 */
function parseTaskStepArray(raw) {
	const unwrapped = parseJsonMaybe(raw);
	if (!Array.isArray(unwrapped)) return [];
	const out = [];
	for (let i = 0; i < unwrapped.length && out.length < MAX_STEPS; i++) {
		const item = unwrapped[i];
		if (typeof item === "string") {
			const title = item.replace(/\s+/g, " ").trim().slice(0, MAX_TITLE_CHARS);
			if (title !== "") out.push({
				id: `step-${String(out.length + 1)}`,
				title,
				status: "pending"
			});
			continue;
		}
		if (!item || typeof item !== "object") continue;
		const o = item;
		const rawStatus = typeof o.status === "string" ? o.status.trim().toLowerCase() : "";
		if (rawStatus === "deleted" || rawStatus === "removed") continue;
		const title = firstText(o.title, o.content, o.step, o.subject, o.text, o.name, o.task).slice(0, MAX_TITLE_CHARS);
		if (title === "") continue;
		const id = firstText(o.id, o.taskId, o.task_id) || `step-${String(out.length + 1)}`;
		const status = normalizeTaskStatus(o.status ?? o.state);
		const detailRaw = firstText(o.detail, o.activeForm, o.description, o.note, o.ownerName);
		const detail = detailRaw !== "" && detailRaw !== title ? detailRaw.slice(0, MAX_DETAIL_CHARS) : void 0;
		const step = {
			id,
			title,
			status
		};
		if (detail !== void 0) step.detail = detail;
		out.push(step);
	}
	return out;
}
/** 从 Markdown 复选框文本（如 Codex `item.type === 'plan'` 的纯文本计划）中提取步骤清单。 */
function parseChecklistMarkdown(text) {
	if (!text || text.trim() === "") return [];
	const out = [];
	for (const rawLine of text.split(/\r?\n/)) {
		if (out.length >= MAX_STEPS) break;
		const line = rawLine.trim();
		const cb = /^(?:[-*+]|\d+[.)])\s+\[([ xX~!-])\]\s+(.+)$/.exec(line);
		if (cb) {
			const mark = (cb[1] ?? "").toLowerCase();
			const title = (cb[2] ?? "").replace(/\s+/g, " ").trim().slice(0, MAX_TITLE_CHARS);
			if (!title) continue;
			let status = "pending";
			if (mark === "x") status = "done";
			else if (mark === "~") status = "in_progress";
			else if (mark === "!") status = "failed";
			else if (mark === "-") status = "skipped";
			out.push({
				id: `step-${String(out.length + 1)}`,
				title,
				status
			});
		}
	}
	return out;
}
const REPLACE_LIST_TOOLS = /* @__PURE__ */ new Set([
	"updatesteps",
	"todowrite",
	"writetodos",
	"updateplan",
	"setplan",
	"planwrite",
	"taskswrite",
	"managetodos"
]);
const CREATE_TASK_TOOLS = /* @__PURE__ */ new Set([
	"taskcreate",
	"createtask",
	"agentteamscreatetask"
]);
const UPDATE_TASK_TOOLS = /* @__PURE__ */ new Set([
	"taskupdate",
	"updatetask",
	"agentteamsupdatetask"
]);
function canonicalToolName(rawName) {
	return (rawName.includes("__") ? rawName.slice(rawName.lastIndexOf("__") + 2) : rawName).trim().toLowerCase().replace(/[^a-z0-9]/g, "");
}
/** 识别各类步骤/任务工具调用并将其应用到当前任务列表（纯函数，返回新数组）。 */
function applyTaskToolCall(current, rawToolName, rawArgs) {
	const normName = canonicalToolName(rawToolName);
	if (!normName) return {
		changed: false,
		tasks: current.slice()
	};
	if (REPLACE_LIST_TOOLS.has(normName)) {
		const parsed = parseJsonMaybe(rawArgs);
		if (Array.isArray(parsed)) return {
			changed: true,
			tasks: parseTaskStepArray(parsed)
		};
		if (parsed && typeof parsed === "object") {
			const obj = parsed;
			const candidate = obj.steps ?? obj.todos ?? obj.plan ?? obj.entries ?? obj.tasks ?? obj.items;
			if (candidate !== void 0) {
				const unwrapped = parseJsonMaybe(candidate);
				if (Array.isArray(unwrapped)) return {
					changed: true,
					tasks: parseTaskStepArray(unwrapped)
				};
			}
		}
		return {
			changed: false,
			tasks: current.slice()
		};
	}
	if (CREATE_TASK_TOOLS.has(normName)) {
		const parsed = parseJsonMaybe(rawArgs);
		if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) return {
			changed: false,
			tasks: current.slice()
		};
		const obj = parsed;
		const title = firstText(obj.subject, obj.title, obj.content, obj.name).slice(0, MAX_TITLE_CHARS);
		if (!title) return {
			changed: false,
			tasks: current.slice()
		};
		const next = cloneTaskSteps(current);
		const id = firstText(obj.id, obj.taskId, obj.task_id) || String(next.length + 1);
		const status = normalizeTaskStatus(obj.status);
		const detailRaw = firstText(obj.activeForm, obj.description, obj.detail);
		const detail = detailRaw !== "" && detailRaw !== title ? detailRaw.slice(0, MAX_DETAIL_CHARS) : void 0;
		const step = {
			id,
			title,
			status
		};
		if (detail !== void 0) step.detail = detail;
		const idx = next.findIndex((t) => t.id === id);
		if (idx >= 0) next[idx] = step;
		else if (next.length < MAX_STEPS) next.push(step);
		return {
			changed: true,
			tasks: next
		};
	}
	if (UPDATE_TASK_TOOLS.has(normName)) {
		const parsed = parseJsonMaybe(rawArgs);
		if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) return {
			changed: false,
			tasks: current.slice()
		};
		const obj = parsed;
		const id = firstText(obj.taskId, obj.task_id, obj.id);
		if (!id) return {
			changed: false,
			tasks: current.slice()
		};
		const next = cloneTaskSteps(current);
		let idx = next.findIndex((t) => t.id === id);
		if (idx < 0 && /^\d+$/.test(id)) {
			const numIdx = Number(id) - 1;
			if (numIdx >= 0 && numIdx < next.length) idx = numIdx;
		}
		const rawStatus = typeof obj.status === "string" ? obj.status.trim().toLowerCase() : "";
		if (rawStatus === "deleted" || rawStatus === "delete" || rawStatus === "removed") {
			if (idx >= 0) {
				next.splice(idx, 1);
				return {
					changed: true,
					tasks: next
				};
			}
			return {
				changed: false,
				tasks: next
			};
		}
		if (idx < 0) return {
			changed: false,
			tasks: next
		};
		const cur = next[idx];
		const nextTitle = firstText(obj.subject, obj.title, obj.content).slice(0, MAX_TITLE_CHARS);
		const nextDetail = firstText(obj.activeForm, obj.description, obj.detail).slice(0, MAX_DETAIL_CHARS);
		const updated = {
			id: cur.id,
			title: nextTitle || cur.title,
			status: obj.status !== void 0 ? normalizeTaskStatus(obj.status) : cur.status
		};
		const finalDetail = nextDetail !== "" && nextDetail !== updated.title ? nextDetail : cur.detail;
		if (finalDetail !== void 0) updated.detail = finalDetail;
		next[idx] = updated;
		return {
			changed: true,
			tasks: next
		};
	}
	return {
		changed: false,
		tasks: current.slice()
	};
}
/** 浅拷贝步骤数组，防止缓存态被调用方原地修改。 */
function cloneTaskSteps(tasks) {
	return tasks.map((t) => {
		const copy = {
			id: t.id,
			title: t.title,
			status: t.status
		};
		if (t.detail !== void 0 && t.detail !== "") copy.detail = t.detail;
		return copy;
	});
}
/**
* 新一轮用户提问开始时，若上一轮计划已不存在任何待办/进行中步骤（均已完成、跳过或失败），
* 自动清空旧任务清单，避免后续普通对话继续顶着已完结的旧任务栏。
*/
function shouldResetTasksOnNewUserTurn(tasks) {
	if (tasks.length === 0) return false;
	return !tasks.some((t) => t.status === "pending" || t.status === "in_progress");
}
/**
* 当本轮正常无错结束（非中断/非报错）且模型已推进到最后一步（存在 `in_progress` 但已无 `pending` 与 `failed`）时，
* 自动将该收尾步骤归档为 `done`，消除模型省略最后一次状态更新导致的步骤卡在“进行中”滞留。
*/
function settleTasksOnTurnEnd(tasks, completedCleanly) {
	if (!completedCleanly || tasks.length === 0) return cloneTaskSteps(tasks);
	const hasPending = tasks.some((t) => t.status === "pending");
	const hasFailed = tasks.some((t) => t.status === "failed");
	if (!tasks.some((t) => t.status === "in_progress") || hasPending || hasFailed) return cloneTaskSteps(tasks);
	return tasks.map((t) => {
		const copy = {
			id: t.id,
			title: t.title,
			status: t.status === "in_progress" ? "done" : t.status
		};
		if (t.detail !== void 0 && t.detail !== "") copy.detail = t.detail;
		return copy;
	});
}
/** 生成用于 SSE 变化检测的稳定指纹。 */
function taskStepsFingerprint(tasks) {
	if (tasks.length === 0) return "";
	return tasks.map((t) => `${t.id}:${t.status}:${t.title}:${t.detail ?? ""}`).join("|");
}
//#endregion
//#region src/projections.ts
/**
* 会话投影、模型目录、预设列表、定时任务归一与有界 deepContext 缓存。
*/
/** 提取子智能体列表与团队任务板快照。 */
function agentsOf(values) {
	const catalog = values?.subagentCatalog ?? [];
	const subagents = (Array.isArray(catalog) ? catalog : []).map((s) => ({
		id: String(s.id ?? ""),
		label: String(s.label ?? s.description ?? ""),
		mode: String(s.mode ?? ""),
		createdAt: Number(s.createdAt ?? 0) || 0
	}));
	const team = values?.agentTeam ?? {};
	const rawTasks = team.tasks ?? [];
	const tasks = (Array.isArray(rawTasks) ? rawTasks : []).map((t) => ({
		id: String(t.id ?? ""),
		subject: String(t.subject ?? t.title ?? ""),
		status: String(t.status ?? ""),
		owner: String(t.ownerName ?? t.ownerId ?? "")
	}));
	return {
		enabled: team.enabled === true,
		tasks,
		subagents
	};
}
/** 归一化宿主提问列表。 */
function normalizeQuestions(raw) {
	return (Array.isArray(raw) ? raw : []).map((q, idx) => {
		const options = (Array.isArray(q.options) ? q.options : []).map((o) => ({
			label: String(o.label ?? ""),
			description: o.description === void 0 ? "" : String(o.description)
		})).filter((o) => o.label !== "");
		const rawId = String(q.id ?? "").trim();
		const one = {
			id: rawId !== "" ? rawId : `q_${String(idx + 1)}`,
			prompt: String(q.question ?? q.prompt ?? ""),
			options,
			multiSelect: q.multiSelect === true
		};
		if (typeof q.header === "string" && q.header !== "") one.header = q.header;
		if (typeof q.detail === "string" && q.detail !== "") one.detail = q.detail;
		return one;
	});
}
/** 归一化手机端提交的回答列表。 */
function normalizeAskAnswers(raw) {
	const list = Array.isArray(raw) ? raw : [];
	const answers = [];
	for (const item of list) {
		const id = String(item?.id ?? "");
		if (id === "") continue;
		const one = {
			id,
			selected: (Array.isArray(item?.selected) ? item.selected : []).map((value) => String(value)).filter((value) => value !== "")
		};
		if (typeof item?.custom === "string" && item.custom !== "") one.custom = item.custom;
		answers.push(one);
	}
	return answers;
}
/** 提取上下文窗口占用投影。 */
function contextOf(values) {
	const raw = values?.contextPressure ?? {};
	const used = Number(raw.projectedTokens ?? raw.pressureTokens);
	const window = Number(raw.contextWindow);
	if (!Number.isFinite(used) || used <= 0) return null;
	if (!Number.isFinite(window) || window <= 0) return null;
	return {
		used: Math.trunc(used),
		window: Math.trunc(window)
	};
}
/** 提取投影中的挂起与已完成提问。 */
function asksOf(values) {
	const raw = values?.userQuestions ?? {};
	const activeRaw = Array.isArray(raw.active) ? raw.active : [];
	const settledRaw = Array.isArray(raw.settled) ? raw.settled : [];
	const active = [];
	for (const entry of activeRaw) {
		const callId = String(entry.callId ?? "");
		const list = Array.isArray(entry.questions) ? entry.questions : [];
		if (callId === "" || list.length === 0) continue;
		const questions = normalizeQuestions(list);
		active.push({
			callId,
			questions,
			state: String(entry.state ?? "open"),
			synthetic: false
		});
	}
	return {
		active,
		settled: settledRaw
	};
}
/** 提取累计 Token 统计。 */
function tokensOf(values) {
	const raw = values?.tokenUsage ?? {};
	const num = (v) => {
		const n = Number(v ?? 0);
		return Number.isFinite(n) && n > 0 ? n : 0;
	};
	return {
		uncachedInputTokens: num(raw.uncachedInputTokens),
		outputTokens: num(raw.outputTokens),
		cacheReadTokens: num(raw.cacheReadTokens),
		cacheWriteTokens: num(raw.cacheWriteTokens)
	};
}
/** 提取会话计划模式状态投影。 */
function planOf(values) {
	const raw = values?.plan ?? {};
	return {
		active: raw.active === true,
		pending: raw.pending === true
	};
}
/** 提取宿主内存中尚未落盘压缩的实时任务清单投影（兼容 todos / todo / todoList 命名）。 */
function liveTasksOf(values) {
	if (!values) return [];
	const direct = values.todos;
	if (Array.isArray(direct)) return parseTaskStepArray(direct);
	const todoObj = values.todo;
	if (todoObj && typeof todoObj === "object") {
		const nested = todoObj.todos ?? todoObj.items ?? todoObj.steps;
		if (Array.isArray(nested)) return parseTaskStepArray(nested);
	}
	const todoListObj = values.todoList;
	if (todoListObj && typeof todoListObj === "object") {
		const nested = todoListObj.items ?? todoListObj.todos;
		if (Array.isArray(nested)) return parseTaskStepArray(nested);
	}
	return [];
}
/** 提取会话当前选中的模型引用。 */
function modelOf(values) {
	const selection = values?.modelSelection ?? {};
	const next = selection.next ?? selection.lastUsed ?? null;
	if (next === null || typeof next !== "object") return null;
	const provider = String(next.provider ?? "");
	const model = String(next.model ?? "");
	if (provider === "" || model === "") return null;
	return {
		provider,
		model,
		reasoningEffort: String(next.reasoningEffort ?? "")
	};
}
/** 从 `ctl.list` 返回结构中取出数组主体。 */
function rowsOf(payload) {
	if (Array.isArray(payload)) return payload;
	if (payload !== null && typeof payload === "object") {
		const items = payload.items;
		if (Array.isArray(items)) return items;
	}
	return [];
}
/** 将宿主会话列表投影为手机端统一行结构（过滤空白与子智能体壳会话）。 */
function projectSessions(payload, liveAsking) {
	const rows = [];
	for (const item of rowsOf(payload)) {
		if (item === null || typeof item !== "object") continue;
		const s = item;
		if (s.__blank === true) continue;
		if (s.origin !== void 0 && s.origin !== null && String(s.origin) === "subagent") continue;
		const id = String(s.sessionId ?? s.id ?? "");
		if (id.length === 0) continue;
		const projectedValues = s.projections?.values;
		const projectedTitle = projectedValues?.title;
		const title = typeof projectedTitle === "string" && projectedTitle.length > 0 ? projectedTitle : typeof s.title === "string" && s.title.length > 0 ? s.title : "(untitled)";
		const updated = Number(s.updatedAt ?? 0);
		rows.push({
			id,
			title,
			updatedAt: Number.isFinite(updated) ? updated : 0,
			cwd: String(s.cwd ?? ""),
			running: s.running === true,
			asking: (liveAsking?.has(id) ?? false) || asksOf(projectedValues).active.length > 0,
			archived: false,
			pinned: projectedValues?.pinned === true,
			tokens: tokensOf(projectedValues),
			context: contextOf(projectedValues),
			model: modelOf(projectedValues),
			agents: agentsOf(projectedValues),
			plan: planOf(projectedValues),
			liveTasks: liveTasksOf(projectedValues)
		});
	}
	rows.sort((a, b) => b.updatedAt - a.updatedAt);
	return rows;
}
/** 归一化模型目录结构（同时兼容 DSH 0.2.x `sessionController.modelCatalog` 与 DSH 0.3.0+ `modelController.catalog`）。 */
function normalizeCatalog(raw, sessionCurrent) {
	let value = raw;
	if (typeof value === "string") try {
		value = JSON.parse(value);
	} catch {
		value = null;
	}
	let v = value ?? {};
	if (v.value !== null && typeof v.value === "object") v = v.value;
	if (v.catalog !== null && typeof v.catalog === "object") v = v.catalog;
	const explicitCurrent = v.current !== null && typeof v.current === "object" ? v.current : null;
	const defaultSel = v.default !== null && typeof v.default === "object" ? v.default : null;
	const current = explicitCurrent !== null ? {
		provider: String(explicitCurrent.provider ?? ""),
		model: String(explicitCurrent.model ?? ""),
		reasoningEffort: String(explicitCurrent.reasoningEffort ?? "")
	} : sessionCurrent !== void 0 && sessionCurrent !== null ? {
		provider: sessionCurrent.provider,
		model: sessionCurrent.model,
		reasoningEffort: sessionCurrent.reasoningEffort
	} : defaultSel !== null ? {
		provider: String(defaultSel.provider ?? ""),
		model: String(defaultSel.model ?? ""),
		reasoningEffort: String(defaultSel.reasoningEffort ?? "")
	} : null;
	const groups = (v.groups ?? []).map((g) => ({
		id: String(g.id ?? ""),
		name: String(g.name ?? g.id ?? ""),
		models: (g.models ?? []).map((m) => {
			const reasoning = m.reasoning ?? {};
			const efforts = (reasoning.efforts ?? []).map((e) => ({
				id: String(e.id ?? ""),
				name: String(e.name ?? e.id ?? "")
			}));
			return {
				id: String(m.id ?? ""),
				name: String(m.name ?? m.id ?? ""),
				description: String(m.description ?? ""),
				efforts,
				defaultEffort: String(reasoning.defaultEffort ?? "")
			};
		})
	}));
	const failures = (v.failures ?? []).map((f) => ({
		id: String(f.id ?? ""),
		name: String(f.name ?? ""),
		message: String(f.message ?? "")
	}));
	return {
		current,
		routable: v.routable !== void 0 ? v.routable !== false : Array.isArray(v.routableProviders) ? v.routableProviders.length > 0 : groups.length > 0,
		groups,
		failures
	};
}
/** 读取当前选中的智能体预设 ID。 */
function presetCurrent(svc) {
	const norm = (raw) => {
		if (raw === null || raw === void 0) return "";
		if (typeof raw === "function") return "";
		if (typeof raw === "string") return raw;
		if (typeof raw === "number") return String(raw);
		if (typeof raw === "object") {
			const o = raw;
			return String(o.id ?? o.name ?? "");
		}
		return "";
	};
	try {
		const v = norm(svc.current ?? svc.selected);
		if (v !== "") return v;
	} catch {}
	try {
		const v = norm(svc.defaultId);
		if (v !== "") return v;
	} catch {}
	try {
		const cfg = svc.config;
		if (cfg !== void 0 && cfg !== null) {
			const raw = cfg.selectedDefault;
			const v = norm(typeof raw?.get === "function" ? raw.get() : raw);
			if (v !== "") return v;
			const d = norm(cfg.default);
			if (d !== "") return d;
		}
	} catch {}
	return "";
}
/** 归一化智能体预设列表。 */
function presetRows(raw, currentId) {
	let list = [];
	if (Array.isArray(raw)) list = raw;
	else if (raw !== null && typeof raw === "object") {
		const o = raw;
		if (Array.isArray(o.presets)) list = o.presets;
		else if (Array.isArray(o.items)) list = o.items;
	}
	const out = [];
	for (const item of list) {
		if (item === null || typeof item !== "object") continue;
		const r = item;
		const id = String(r.id ?? "");
		const name = String(r.name ?? "");
		if (id === "" && name === "") continue;
		out.push({
			id,
			name: name === "" ? id : name,
			description: String(r.description ?? ""),
			isDefault: r.isDefault === void 0 ? currentId !== "" && id === currentId : r.isDefault === true,
			broken: r.broken === void 0 || r.broken === null ? "" : String(r.broken)
		});
	}
	return out;
}
/** 归一化宿主定时任务记录。 */
function normalizeScheduleTask(raw) {
	const bag = raw !== null && typeof raw === "object" ? raw : {};
	const inner = bag.record !== null && typeof bag.record === "object" ? bag.record : bag;
	const target = inner.target !== null && typeof inner.target === "object" ? inner.target : {};
	const status = String(inner.status ?? "");
	return {
		id: String(inner.id ?? bag.id ?? ""),
		title: String(inner.title ?? inner.name ?? "未命名任务"),
		kind: String(inner.kind ?? inner.type ?? ""),
		when: String(inner.nextRunAt ?? inner.nextAt ?? inner.next ?? inner.scheduledAt ?? inner.when ?? ""),
		active: inner.active === true || status === "active" || status === "scheduled",
		status,
		sessionId: String(target.sessionId ?? inner.sessionId ?? "")
	};
}
/**
* 兼容读取会话实时投影快照：优先调用 DSH 0.3.0+ / 0.4.0+ 的 `getProjections(live)`
* （当投影单元故障返回 `{ error }` 联合体时安全降级为 `undefined`），自动回退至 DSH 0.2.x 的 `snapshot(live)`。
*/
function readSessionProjections(registry, live) {
	if (registry === null || registry === void 0 || live === void 0 || live === null) return void 0;
	let raw;
	if (typeof registry.getProjections === "function") raw = registry.getProjections(live);
	else if (typeof registry.snapshot === "function") raw = registry.snapshot(live);
	if (raw === null || raw === void 0 || typeof raw !== "object") return void 0;
	const recordObj = raw;
	if ("error" in recordObj && !("values" in recordObj)) return void 0;
	return raw;
}
const DEEP_CACHE_CAP = 128;
const DEEP_TTL_MS = 15e3;
/**
* 有界化（LRU 128）的会话深层投影缓存，用于读取 `ctl.list()` 摘要中不含的 `contextPressure`。
*/
function createDeepContextReader(service, logFile) {
	const deepCache = /* @__PURE__ */ new Map();
	return (sessionId) => {
		const now = Date.now();
		const hit = deepCache.get(sessionId);
		if (hit !== void 0 && now - hit.at < DEEP_TTL_MS) {
			deepCache.delete(sessionId);
			deepCache.set(sessionId, hit);
			return hit.value;
		}
		let value = null;
		try {
			const registry = service("sessionProjections");
			const sessions = service("sessions");
			const snap = readSessionProjections(registry, sessions !== null && typeof sessions.get === "function" ? sessions.get(sessionId) : void 0);
			if (snap !== void 0) value = contextOf(snap.values ?? {});
		} catch (error) {
			record(logFile, `deep context failed: ${String(error)}`);
		}
		deepCache.delete(sessionId);
		deepCache.set(sessionId, {
			at: now,
			value
		});
		while (deepCache.size > DEEP_CACHE_CAP) {
			const oldest = deepCache.keys().next().value;
			if (oldest === void 0) break;
			deepCache.delete(oldest);
		}
		return value;
	};
}
/** 读取宿主归档与置顶标记并附加到会话列表。 */
function createWorkspaceFlags(service) {
	const readIdSet = (field) => {
		const reg = service("workspaceRegistry");
		if (reg === null) return null;
		try {
			const raw = reg[field];
			if (Array.isArray(raw)) return raw.map((x) => String(x)).filter(Boolean);
			if (raw && typeof raw.has === "function" && typeof raw.size === "number") return Array.from(raw, (x) => String(x)).filter(Boolean);
			return null;
		} catch {
			return null;
		}
	};
	const archivedIds = () => readIdSet("archivedSessionIds");
	const pinnedIds = () => readIdSet("pinnedSessionIds");
	const markArchived = (rows) => {
		const set = archivedIds();
		if (set === null) return rows;
		const lookup = new Set(set);
		return rows.map((row) => ({
			...row,
			archived: lookup.has(row.id)
		}));
	};
	const markPinned = (rows) => {
		const set = pinnedIds();
		if (set === null) return rows;
		const lookup = new Set(set);
		return rows.map((row) => ({
			...row,
			pinned: lookup.has(row.id)
		}));
	};
	return {
		archivedIds,
		pinnedIds,
		markArchived,
		markPinned
	};
}
//#endregion
//#region src/ask-bridge.ts
/**
* 宿主 `user-questions/request` 拦截桥接：
* 在 `phone` 模式下挂起提问交由手机作答；切回 `desktop` 或插件卸载时同步将所有挂起提问交还桌面。
*/
function createAskBridge(ctx, logFile, onNewAsk) {
	const liveAsks = /* @__PURE__ */ new Map();
	let syntheticSeq = 0;
	try {
		ctx.on?.("user-questions/request", (request, next) => {
			const questions = normalizeQuestions(request?.questions);
			if (questions.length === 0) return next();
			if (answerMode() === "desktop") {
				record(logFile, "ask desktop-only, delegate");
				return next();
			}
			const agent = request?.agent;
			const sessionId = String(request?.sessionId ?? agent?.session?.id ?? "");
			const hostCallId = request?.wait?.callId === void 0 ? "" : String(request.wait.callId);
			const synthetic = hostCallId === "";
			let callId = hostCallId;
			if (synthetic) {
				syntheticSeq += 1;
				callId = `q-${sessionId.replace(/[^0-9A-Za-z]/g, "").slice(0, 8) || "anon"}-${Date.now().toString(36)}-${String(syntheticSeq)}`;
			}
			if (!synthetic && request?.wait?.timed === true) {
				record(logFile, `ask timed, delegate session=${sessionId} call=${callId}`);
				return next();
			}
			const askSessionId = sessionId === "" ? "*" : sessionId;
			const signal = request?.signal !== void 0 && typeof request.signal.addEventListener === "function" ? request.signal : void 0;
			record(logFile, `ask pending session=${sessionId} call=${callId} synthetic=${String(synthetic)} q=${String(questions.length)}`);
			return new Promise((resolve, reject) => {
				let done = false;
				const cleanup = () => {
					if (liveAsks.get(callId) === entry) liveAsks.delete(callId);
					if (signal !== void 0) signal.removeEventListener("abort", onAbort);
				};
				const handOver = (reason) => {
					if (done) return;
					done = true;
					cleanup();
					record(logFile, `${reason} session=${sessionId} call=${callId}`);
					Promise.resolve().then(() => next()).then(resolve, reject);
				};
				const onAbort = () => handOver("ask aborted");
				if (signal !== void 0) {
					if (signal.aborted) {
						record(logFile, `ask already aborted session=${sessionId} call=${callId}`);
						Promise.resolve().then(() => next()).then(resolve, reject);
						return;
					}
					signal.addEventListener("abort", onAbort, { once: true });
				}
				const entry = {
					sessionId: askSessionId,
					callId,
					questions,
					createdAt: Date.now(),
					synthetic,
					resolve: (answer) => {
						if (done) return;
						done = true;
						cleanup();
						record(logFile, `ask answered session=${sessionId} call=${callId}`);
						resolve(answer);
					},
					delegate: (reason = "ask delegate") => handOver(reason)
				};
				liveAsks.set(callId, entry);
				if (onNewAsk !== void 0 && askSessionId !== "*") try {
					onNewAsk(askSessionId, callId);
				} catch {}
			});
		}, { prepend: true });
		record(logFile, "ask hook registered (prepend)");
	} catch (error) {
		record(logFile, `ask hook skipped: ${String(error)}`);
	}
	const liveAsking = () => {
		const out = /* @__PURE__ */ new Set();
		for (const ask of liveAsks.values()) if (ask.sessionId !== "*") out.add(ask.sessionId);
		return out;
	};
	const listLive = () => {
		const out = [];
		for (const ask of liveAsks.values()) {
			const first = ask.questions[0];
			out.push({
				callId: ask.callId,
				sessionId: ask.sessionId,
				questionCount: ask.questions.length,
				firstHeader: first?.header ?? "",
				firstPrompt: first?.prompt ?? "",
				createdAt: ask.createdAt
			});
		}
		out.sort((a, b) => a.createdAt - b.createdAt);
		return out;
	};
	const pendingAsks = (listed, sessionId) => {
		const proj = rowsOf(listed).find((item) => {
			const r = item;
			return String(r.sessionId ?? r.id ?? "") === sessionId;
		})?.projections;
		const fromProjection = asksOf(proj?.values);
		const seen = new Set(fromProjection.active.map((a) => a.callId));
		for (const ask of liveAsks.values()) {
			if (ask.sessionId !== sessionId && ask.sessionId !== "*") continue;
			if (seen.has(ask.callId)) continue;
			fromProjection.active.push({
				callId: ask.callId,
				questions: ask.questions,
				state: "open",
				synthetic: ask.synthetic
			});
		}
		return fromProjection;
	};
	const answer = (sessionId, callId, payload) => {
		const live = liveAsks.get(callId);
		if (live === void 0 || live.sessionId !== sessionId && live.sessionId !== "*") return { ok: false };
		const synthetic = live.synthetic;
		live.resolve(payload);
		return {
			ok: true,
			synthetic
		};
	};
	const delegateOne = (callId, reason = "desktop-takeover") => {
		const live = liveAsks.get(callId);
		if (live === void 0) return false;
		live.delegate(reason);
		return true;
	};
	const delegateAll = (reason = "delegate-all") => {
		const items = [...liveAsks.values()];
		if (items.length > 0) record(logFile, `ask releasing ${String(items.length)} pending questions (${reason})`);
		for (const item of items) try {
			item.delegate(reason);
		} catch {}
		return items.length;
	};
	return {
		liveAsks,
		liveAsking,
		listLive,
		pendingAsks,
		answer,
		delegateOne,
		delegateAll
	};
}
//#endregion
//#region src/backends/process-util.ts
/**
* 跨平台（重点适配 Windows + Electron）安全子进程工具：
* - 解析 npm `.cmd` shim 直接定位 `.exe` 或 `node.exe + .js`，彻底杜绝 `shell: true` 注入；
* - 强制真实 Node 可执行文件（避免 Electron 宿主下误用 Electron 二进制跑 CLI）；
* - Windows 进程树清理（`taskkill /PID <pid> /T /F`）防止孤儿进程残留；
* - 工作目录 `realpathSync` 校验。
*/
const cliCache = /* @__PURE__ */ new Map();
const versionCache = /* @__PURE__ */ new Map();
const VERSION_TTL_MS = 300 * 1e3;
let cachedNodeExe = null;
/** 解析系统真实 `node` 可执行文件（Electron 内 `process.execPath` 不是纯 Node）。 */
function resolveNodeExecutable() {
	if (cachedNodeExe !== null) return cachedNodeExe;
	if (!(typeof process.versions.electron === "string") && existsSync(process.execPath)) {
		cachedNodeExe = process.execPath;
		return cachedNodeExe;
	}
	const isWin = process.platform === "win32";
	const candidates = [];
	if (process.env.NODE_HOME) candidates.push(join(process.env.NODE_HOME, isWin ? "node.exe" : "bin/node"));
	if (isWin) candidates.push(join(process.env.ProgramFiles || "C:\\Program Files", "nodejs", "node.exe"), join(process.env["ProgramFiles(x86)"] || "C:\\Program Files (x86)", "nodejs", "node.exe"), join(process.env.LOCALAPPDATA || "", "Programs", "nodejs", "node.exe"));
	else candidates.push("/usr/local/bin/node", "/usr/bin/node", "/opt/homebrew/bin/node");
	const pathEnv = process.env.PATH || process.env.Path || "";
	for (const dir of pathEnv.split(delimiter)) {
		if (!dir) continue;
		candidates.push(join(dir, isWin ? "node.exe" : "node"));
	}
	for (const c of candidates) try {
		if (c && existsSync(c) && statSync(c).isFile()) {
			cachedNodeExe = c;
			return cachedNodeExe;
		}
	} catch {}
	cachedNodeExe = isWin ? "node.exe" : "node";
	return cachedNodeExe;
}
/** 解析 Windows npm `.cmd` shim 指向的真实 `.exe` 或 `.js` 入口，免走 `cmd.exe`。 */
function parseWindowsCmdShim(cmdFile) {
	try {
		const raw = readFileSync(cmdFile, "utf8");
		const dp0 = dirname(cmdFile);
		const exeMatch = /"%dp0%\\([^"]+\.exe)"/i.exec(raw);
		if (exeMatch) {
			const target = resolve(dp0, exeMatch[1]);
			if (existsSync(target)) return {
				command: target,
				prefixArgs: [],
				displayPath: target
			};
		}
		const jsMatch = /"%dp0%\\([^"]+\.(?:m?js|cjs))"/i.exec(raw);
		if (jsMatch) {
			const target = resolve(dp0, jsMatch[1]);
			if (existsSync(target)) return {
				command: resolveNodeExecutable(),
				prefixArgs: [target],
				displayPath: target
			};
		}
		const nodeBinMatch = /"%_prog%"\s+"%dp0%\\([^"]+)"/i.exec(raw);
		if (nodeBinMatch) {
			const target = resolve(dp0, nodeBinMatch[1]);
			if (existsSync(target) && statSync(target).isFile()) return {
				command: resolveNodeExecutable(),
				prefixArgs: [target],
				displayPath: target
			};
		}
	} catch {}
	return null;
}
/** 按白名单名称解析本机 CLI（禁止传入含路径分隔符或特殊字符的任意命令）。 */
function resolveCliCommand(name, force = false) {
	if (!/^[a-z0-9._-]+$/i.test(name)) return null;
	if (!force && cliCache.has(name)) return cliCache.get(name) ?? null;
	const isWin = process.platform === "win32";
	const searchDirs = [];
	if (isWin && process.env.APPDATA) searchDirs.push(join(process.env.APPDATA, "npm"));
	if (isWin && process.env.LOCALAPPDATA) {
		searchDirs.push(join(process.env.LOCALAPPDATA, "agy", "bin"));
		searchDirs.push(join(process.env.LOCALAPPDATA, "openclaw", "bin"));
	}
	if (isWin && process.env.USERPROFILE) {
		searchDirs.push(join(process.env.USERPROFILE, ".local", "bin"));
		searchDirs.push(join(process.env.USERPROFILE, ".antigravity", "bin"));
		searchDirs.push(join(process.env.USERPROFILE, ".openclaw", "bin"));
		searchDirs.push(join(process.env.USERPROFILE, ".cache", "deveco", "bin"));
	}
	if (!isWin) {
		searchDirs.push(join(homedir(), ".local", "bin"));
		searchDirs.push(join(homedir(), ".openclaw", "bin"));
		searchDirs.push(join(homedir(), ".cache", "deveco", "bin"));
	}
	const pathEnv = process.env.PATH || process.env.Path || "";
	for (const d of pathEnv.split(delimiter)) if (d && !searchDirs.includes(d)) searchDirs.push(d);
	for (const dir of searchDirs) {
		if (!dir) continue;
		if (isWin) {
			const directExe = join(dir, `${name}.exe`);
			if (existsSync(directExe)) {
				const res = {
					command: directExe,
					prefixArgs: [],
					displayPath: directExe
				};
				cliCache.set(name, res);
				return res;
			}
			const cmdShim = join(dir, `${name}.cmd`);
			if (existsSync(cmdShim)) {
				const parsed = parseWindowsCmdShim(cmdShim);
				if (parsed) {
					cliCache.set(name, parsed);
					return parsed;
				}
			}
		} else {
			const direct = join(dir, name);
			try {
				if (existsSync(direct) && statSync(direct).isFile()) {
					const res = {
						command: direct,
						prefixArgs: [],
						displayPath: direct
					};
					cliCache.set(name, res);
					return res;
				}
			} catch {}
		}
	}
	cliCache.set(name, null);
	return null;
}
/**
* 解析用户自定义 ACP 引擎命令：
* - 若为纯命令名（如 `gemini`、`qwen`、`goose`），走 `resolveCliCommand` 查 PATH 与 npm shim；
* - 若为本机真实存在的绝对文件路径（`.exe` / 二进制 / `.cmd` / `.mjs` / `.js`），直接以 `shell: false` 绑定。
*/
function resolveCustomExecutable(rawCommand, force = false) {
	const trimmed = rawCommand.trim();
	if (!trimmed || trimmed.includes("\0")) return null;
	if (/^[a-z0-9._-]+$/i.test(trimmed)) return resolveCliCommand(trimmed, force);
	try {
		const abs = resolve(trimmed);
		if (!existsSync(abs) || !statSync(abs).isFile()) return null;
		if (process.platform === "win32" && /\.cmd$/i.test(abs)) return parseWindowsCmdShim(abs);
		if (/\.(?:m?js|cjs)$/i.test(abs)) return {
			command: resolveNodeExecutable(),
			prefixArgs: [abs],
			displayPath: abs
		};
		return {
			command: abs,
			prefixArgs: [],
			displayPath: abs
		};
	} catch {
		return null;
	}
}
/** 以非 shell 方式安全拉起已解析的白名单 CLI。 */
function spawnCli(cli, args, opts) {
	const fullArgs = [...cli.prefixArgs, ...args];
	const env = {
		...process.env,
		...opts?.env ?? {}
	};
	delete env.ELECTRON_RUN_AS_NODE;
	return spawn(cli.command, fullArgs, {
		cwd: opts?.cwd,
		env,
		shell: false,
		windowsHide: true,
		stdio: [
			"pipe",
			"pipe",
			"pipe"
		]
	});
}
/** 清理整个子进程树（Windows 用 `taskkill /T /F`，防止孙子进程残留占用文件锁）。 */
function killProcessTree$1(child) {
	if (!child || child.killed) return;
	const pid = child.pid;
	if (pid === void 0 || pid <= 0) {
		try {
			child.kill();
		} catch {}
		return;
	}
	if (process.platform === "win32") try {
		execFile("taskkill", [
			"/PID",
			String(pid),
			"/T",
			"/F"
		], {
			windowsHide: true,
			timeout: 4e3
		}, () => {});
	} catch {}
	try {
		child.kill("SIGTERM");
	} catch {}
}
/** 校验并规范化工作目录；若为空或不存在，回退到用户主目录或抛错。 */
function validateWorkingDir(cwd, fallbackHome = true) {
	const raw = typeof cwd === "string" ? cwd.trim() : "";
	if (raw === "") {
		if (fallbackHome) return homedir();
		throw new Error("工作目录不能为空");
	}
	if (raw.includes("\0")) throw new Error("非法工作目录路径");
	const real = realpathSync(raw);
	if (!statSync(real).isDirectory()) throw new Error("指定路径不是目录");
	return real;
}
/** 探测 CLI 版本号（带 5 分钟缓存，避免频繁拉起进程）。 */
async function probeCliVersion(cli, force = false) {
	const key = cli.displayPath;
	const cached = versionCache.get(key);
	if (!force && cached && Date.now() - cached.at < VERSION_TTL_MS) return cached.version;
	const version = await new Promise((resolveVer) => {
		let out = "";
		let settled = false;
		const finish = (v) => {
			if (settled) return;
			settled = true;
			clearTimeout(timer);
			resolveVer(v);
		};
		const child = spawnCli(cli, ["--version"]);
		const timer = setTimeout(() => {
			killProcessTree$1(child);
			finish("");
		}, 4500);
		child.stdout?.on("data", (d) => {
			out += d.toString("utf8");
		});
		child.stderr?.on("data", (d) => {
			out += d.toString("utf8");
		});
		child.on("error", () => finish(""));
		child.on("exit", () => {
			const firstLine = out.split(/\r?\n/).map((s) => s.trim()).find((s) => s.length > 0);
			finish(firstLine ? firstLine.slice(0, 64) : "");
		});
	});
	versionCache.set(key, {
		version,
		at: Date.now()
	});
	return version;
}
//#endregion
//#region src/backends/acp-client.ts
const DEFAULT_IDLE_MS = 3600 * 1e3;
var AcpClient = class {
	cli;
	extraArgs;
	cwd;
	hooks;
	child = null;
	stdoutBuf = "";
	stderrTail = [];
	nextId = 1;
	pending = /* @__PURE__ */ new Map();
	initPromise = null;
	initResult = null;
	lastActivity = Date.now();
	idleTimer = null;
	activeTurns = 0;
	constructor(cli, extraArgs, cwd, hooks = {}) {
		this.cli = cli;
		this.extraArgs = extraArgs;
		this.cwd = cwd;
		this.hooks = hooks;
	}
	get capabilities() {
		const caps = this.initResult?.agentCapabilities;
		return caps !== null && typeof caps === "object" ? caps : {};
	}
	ensureProcess() {
		if (this.child && !this.child.killed && this.child.exitCode === null) return;
		this.stdoutBuf = "";
		const child = spawnCli(this.cli, this.extraArgs, { cwd: this.cwd });
		this.child = child;
		this.lastActivity = Date.now();
		child.stdout?.on("data", (chunk) => {
			this.lastActivity = Date.now();
			this.stdoutBuf += chunk.toString("utf8");
			let nl;
			while ((nl = this.stdoutBuf.indexOf("\n")) >= 0) {
				const line = this.stdoutBuf.slice(0, nl).trim();
				this.stdoutBuf = this.stdoutBuf.slice(nl + 1);
				if (!line) continue;
				this.handleLine(line);
			}
		});
		child.stderr?.on("data", (chunk) => {
			const lines = chunk.toString("utf8").split(/\r?\n/).map((s) => s.trim()).filter(Boolean);
			for (const l of lines) {
				this.stderrTail.push(l.slice(0, 240));
				if (this.stderrTail.length > 12) this.stderrTail.shift();
			}
		});
		child.on("exit", (code, signal) => {
			const tail = this.stderrTail.length > 0 ? ` :: ${this.stderrTail.slice(-2).join(" | ")}` : "";
			const reason = `ACP process exited (code=${String(code)}, signal=${String(signal)})${tail}`;
			this.failAllPending(reason);
			this.child = null;
			this.initPromise = null;
			this.initResult = null;
			this.hooks.onClose?.(reason);
		});
		child.on("error", (err) => {
			this.failAllPending(err.message);
			this.child = null;
			this.initPromise = null;
			this.initResult = null;
			this.hooks.onClose?.(err.message);
		});
		if (!this.idleTimer) {
			this.idleTimer = setInterval(() => {
				if (this.activeTurns === 0 && this.child && Date.now() - this.lastActivity > DEFAULT_IDLE_MS) this.dispose();
			}, 6e4);
			this.idleTimer.unref?.();
		}
	}
	failAllPending(reason) {
		for (const [, p] of this.pending) {
			clearTimeout(p.timer);
			p.reject(new Error(reason));
		}
		this.pending.clear();
	}
	writeFrame(frame) {
		this.ensureProcess();
		if (!this.child?.stdin || this.child.stdin.destroyed) throw new Error("ACP stdin is not writable");
		this.lastActivity = Date.now();
		this.child.stdin.write(JSON.stringify(frame) + "\n");
	}
	handleLine(line) {
		let msg;
		try {
			const parsed = JSON.parse(line);
			if (parsed === null || typeof parsed !== "object") return;
			msg = parsed;
		} catch {
			return;
		}
		if (msg.id !== void 0 && msg.method === void 0) {
			const id = Number(msg.id);
			const p = this.pending.get(id);
			if (!p) return;
			this.pending.delete(id);
			clearTimeout(p.timer);
			if (msg.error !== void 0 && msg.error !== null) {
				const errObj = msg.error;
				const detail = typeof errObj.message === "string" ? errObj.message : JSON.stringify(errObj);
				p.reject(new Error(detail));
			} else p.resolve(msg.result);
			return;
		}
		if (msg.id !== void 0 && typeof msg.method === "string") {
			const rpcId = msg.id;
			const params = msg.params !== null && typeof msg.params === "object" ? msg.params : {};
			if (msg.method === "session/request_permission") {
				const sid = typeof params.sessionId === "string" ? params.sessionId : "";
				const tc = params.toolCall !== null && typeof params.toolCall === "object" ? params.toolCall : {};
				const title = typeof tc.title === "string" && tc.title.trim() !== "" ? tc.title : typeof tc.kind === "string" ? `允许执行 ${tc.kind} 操作？` : "允许 Agent 执行此操作？";
				const rawOpts = Array.isArray(params.options) ? params.options : [];
				const options = [];
				for (const item of rawOpts) if (item && typeof item === "object") {
					const o = item;
					const oid = typeof o.optionId === "string" ? o.optionId : "";
					const name = typeof o.name === "string" ? o.name : oid;
					if (oid) options.push({
						optionId: oid,
						name,
						kind: typeof o.kind === "string" ? o.kind : void 0
					});
				}
				if (this.hooks.onPermissionRequest) this.hooks.onPermissionRequest({
					rpcId,
					sessionId: sid,
					title,
					toolCallId: typeof tc.toolCallId === "string" ? tc.toolCallId : void 0,
					rawInput: tc.rawInput,
					options
				});
				else this.replyPermission(rpcId, null);
				return;
			}
			try {
				this.writeFrame({
					jsonrpc: "2.0",
					id: rpcId,
					error: {
						code: -32601,
						message: `Unsupported client method: ${msg.method}`
					}
				});
			} catch {}
			return;
		}
		if (typeof msg.method === "string") {
			const params = msg.params !== null && typeof msg.params === "object" ? msg.params : {};
			if (msg.method === "session/update") {
				const sid = typeof params.sessionId === "string" ? params.sessionId : "";
				const update = params.update !== null && typeof params.update === "object" ? params.update : {};
				this.hooks.onSessionUpdate?.({
					sessionId: sid,
					update
				});
			}
		}
	}
	/** 回应 `session/request_permission`：传 `optionId` 选中，传 `null` 取消拒绝。 */
	replyPermission(rpcId, optionId) {
		const outcome = optionId !== null && optionId !== "" ? {
			outcome: "selected",
			optionId
		} : { outcome: "cancelled" };
		this.writeFrame({
			jsonrpc: "2.0",
			id: rpcId,
			result: { outcome }
		});
	}
	async initialize() {
		if (this.initResult && this.child && this.child.exitCode === null) return this.initResult;
		if (this.initPromise) return this.initPromise;
		this.initPromise = this.request("initialize", {
			protocolVersion: 1,
			clientCapabilities: {},
			clientInfo: {
				name: "agent-mobile",
				version: "3.0.0"
			}
		}, 2e4).then((res) => {
			this.initResult = res !== null && typeof res === "object" ? res : {};
			return this.initResult;
		}).catch((err) => {
			this.initPromise = null;
			throw err;
		});
		return this.initPromise;
	}
	async request(method, params, timeoutMs = 3e4) {
		this.ensureProcess();
		const id = this.nextId++;
		return await new Promise((resolveReq, rejectReq) => {
			const timer = setTimeout(() => {
				this.pending.delete(id);
				rejectReq(/* @__PURE__ */ new Error(`ACP request timeout: ${method}`));
			}, timeoutMs);
			this.pending.set(id, {
				resolve: resolveReq,
				reject: rejectReq,
				timer
			});
			try {
				this.writeFrame({
					jsonrpc: "2.0",
					id,
					method,
					params
				});
			} catch (err) {
				clearTimeout(timer);
				this.pending.delete(id);
				rejectReq(err instanceof Error ? err : new Error(String(err)));
			}
		});
	}
	notify(method, params) {
		this.writeFrame({
			jsonrpc: "2.0",
			method,
			params
		});
	}
	async listSessions(cwd) {
		await this.initialize();
		const params = {};
		if (cwd) params.cwd = cwd;
		try {
			const res = await this.request("session/list", params, 2e4);
			return (res && Array.isArray(res.sessions) ? res.sessions : []).filter((x) => x !== null && typeof x === "object");
		} catch (err) {
			const msg = err instanceof Error ? err.message.toLowerCase() : String(err).toLowerCase();
			if (msg.includes("not found") || msg.includes("unsupported") || msg.includes("-32601")) return [];
			throw err;
		}
	}
	async setConfigOption(sessionId, configId, value) {
		await this.initialize();
		try {
			await this.request("session/set_config_option", {
				sessionId,
				configId,
				value
			}, 15e3);
			return true;
		} catch (err) {
			const msg = err instanceof Error ? err.message.toLowerCase() : String(err).toLowerCase();
			if (msg.includes("not found") || msg.includes("unsupported") || msg.includes("-32601") || msg.includes("invalid")) return false;
			throw err;
		}
	}
	async setModel(sessionId, modelId, baseModel, thoughtLevel) {
		await this.initialize();
		let primaryOk = false;
		try {
			await this.request("session/set_model", {
				sessionId,
				modelId
			}, 15e3);
			primaryOk = true;
		} catch (err) {
			const msg = err instanceof Error ? err.message.toLowerCase() : String(err).toLowerCase();
			if (!(msg.includes("not found") || msg.includes("unsupported") || msg.includes("-32601"))) {
				if (!baseModel) throw err;
			}
		}
		let cfgOk = false;
		if (baseModel && baseModel.trim() !== "") {
			try {
				cfgOk = await this.setConfigOption(sessionId, "model", baseModel.trim());
			} catch {}
			if (thoughtLevel && thoughtLevel.trim() !== "") try {
				await this.setConfigOption(sessionId, "thought_level", thoughtLevel.trim());
			} catch {}
		} else if (!primaryOk) try {
			cfgOk = await this.setConfigOption(sessionId, "model", modelId);
		} catch {}
		return primaryOk || cfgOk;
	}
	async newSession(cwd) {
		await this.initialize();
		const res = await this.request("session/new", {
			cwd,
			mcpServers: []
		}, 25e3);
		const sessionId = typeof res?.sessionId === "string" ? res.sessionId : "";
		if (!sessionId) throw new Error("ACP session/new 未返回 sessionId");
		return {
			sessionId,
			raw: res
		};
	}
	async loadSession(sessionId, cwd) {
		await this.initialize();
		const res = await this.request("session/load", {
			sessionId,
			cwd,
			mcpServers: []
		}, 45e3);
		return res !== null && typeof res === "object" ? res : {};
	}
	async resumeSession(sessionId, cwd) {
		await this.initialize();
		const res = await this.request("session/resume", {
			sessionId,
			cwd,
			mcpServers: []
		}, 3e4);
		return res !== null && typeof res === "object" ? res : {};
	}
	async prompt(sessionId, promptBlocks) {
		await this.initialize();
		this.activeTurns++;
		try {
			const res = await this.request("session/prompt", {
				sessionId,
				prompt: promptBlocks
			}, 1800 * 1e3);
			return res !== null && typeof res === "object" ? res : {};
		} finally {
			this.activeTurns = Math.max(0, this.activeTurns - 1);
		}
	}
	cancel(sessionId) {
		if (!this.child || this.child.exitCode !== null) return;
		try {
			this.notify("session/cancel", { sessionId });
		} catch {}
	}
	dispose() {
		if (this.idleTimer) {
			clearInterval(this.idleTimer);
			this.idleTimer = null;
		}
		this.failAllPending("ACP client disposed");
		killProcessTree$1(this.child);
		this.child = null;
		this.initPromise = null;
		this.initResult = null;
	}
};
//#endregion
//#region src/backends/acp-backend.ts
/**
* 通用 ACP 会话后端基类：
* 统一实现基于 ACP（JSON-RPC 2.0 over stdio）的探测、会话列表、历史重放、流式增量、
* 工具审批、模型切换（当后端能力支持时）与安全中断。
*/
var AcpSessionBackend = class {
	client = null;
	resolvedSpec = null;
	sessions = /* @__PURE__ */ new Map();
	listeners = /* @__PURE__ */ new Map();
	replayingSessions = /* @__PURE__ */ new Set();
	inflightLoads = /* @__PURE__ */ new Map();
	loadChain = Promise.resolve();
	cachedModels = [];
	inflightList = null;
	inflightModels = null;
	notifyHook = null;
	setNotifyHook(fn) {
		this.notifyHook = fn;
	}
	emitNotify(rawId, kind, status) {
		if (!this.notifyHook) return;
		const title = this.sessions.get(rawId)?.title || this.defaultSessionTitle(false);
		try {
			this.notifyHook({
				sessionId: formatSessionId(this.id, rawId),
				title,
				kind,
				status
			});
		} catch {}
	}
	autoInitForList() {
		return false;
	}
	async listViaCliFallback(_limit) {
		return [];
	}
	async listModelsViaCliFallback() {
		return [];
	}
	normalizeModelsCatalog(raw) {
		return raw;
	}
	resolveModelTarget(model, reasoningEffort) {
		return {
			acpModelId: model.trim(),
			thoughtLevel: reasoningEffort?.trim() || void 0
		};
	}
	onPhoneTurnMessage(_rawId, _msg) {}
	normalizeSessionCwd(raw) {
		let trimmed = raw.trim();
		if (!trimmed) return homedir();
		if (/^file:\/\//i.test(trimmed)) trimmed = trimmed.replace(/^file:\/\//i, "");
		if (trimmed.includes("%")) try {
			trimmed = decodeURIComponent(trimmed);
		} catch {}
		if (process.platform === "win32") {
			const m = /^\/([A-Za-z]:[\\/].*)$/.exec(trimmed);
			if (m) {
				const winPath = m[1].replace(/\//g, "\\");
				return winPath.charAt(0).toUpperCase() + winPath.slice(1);
			}
		}
		return trimmed;
	}
	ensureSpec(force = false) {
		if (!force && this.resolvedSpec) return this.resolvedSpec;
		this.resolvedSpec = this.resolveSpec(force);
		return this.resolvedSpec;
	}
	ensureClient() {
		if (this.client) return this.client;
		const spec = this.ensureSpec();
		if (!spec) throw new Error(this.missingCliMessage());
		this.client = new AcpClient(spec.cli, spec.args, homedir(), {
			onSessionUpdate: (ev) => this.handleUpdate(ev),
			onPermissionRequest: (req) => this.handlePermission(req),
			onClose: () => {
				for (const s of this.sessions.values()) {
					s.boundToProcess = false;
					s.appliedProcessModel = "";
					if (s.running) {
						s.running = false;
						this.emit(s.rawId, {
							type: "done",
							running: false
						});
						this.emitNotify(s.rawId, "done", "interrupted");
					}
					if (s.pendingAsk) {
						s.pendingAsk = null;
						this.emit(s.rawId, {
							type: "ask",
							asking: false,
							ask: null
						});
					}
				}
			}
		});
		return this.client;
	}
	defaultSessionTitle(isNew = false) {
		return isNew ? `${this.label} 新会话` : `${this.label} 会话`;
	}
	getOrCreateCache(rawId, cwd, title) {
		let s = this.sessions.get(rawId);
		if (!s) {
			s = {
				rawId,
				title: title && title.trim() !== "" ? title.trim() : this.defaultSessionTitle(false),
				cwd: cwd || homedir(),
				updatedAt: Date.now(),
				model: "",
				pinnedModel: "",
				pinnedEffort: "",
				pinnedModelAt: 0,
				appliedProcessModel: "",
				messages: [],
				tasks: [],
				loaded: false,
				boundToProcess: false,
				running: false,
				activeAssistant: null,
				pendingAsk: null
			};
			this.sessions.set(rawId, s);
		} else {
			if (cwd && cwd.trim() !== "") s.cwd = cwd;
			if (title && title.trim() !== "") s.title = title.trim();
		}
		return s;
	}
	emit(rawId, ev) {
		const set = this.listeners.get(rawId);
		if (!set) return;
		for (const fn of set) try {
			fn(ev);
		} catch {}
	}
	ensureActiveAssistant(s) {
		if (!s.activeAssistant) {
			const m = {
				seq: s.messages.length + 1,
				role: "assistant",
				text: "",
				thinking: "",
				tools: [],
				time: Date.now()
			};
			s.messages.push(m);
			s.activeAssistant = m;
		}
		return s.activeAssistant;
	}
	extractChunkText(update) {
		const content = update.content;
		if (typeof content === "string") return content;
		if (content && typeof content === "object") {
			const c = content;
			if (typeof c.text === "string") return c.text;
		}
		if (typeof update.text === "string") return update.text;
		return "";
	}
	extractModelsFromRaw(raw) {
		if (raw.models && typeof raw.models === "object") {
			const m = raw.models;
			if (Array.isArray(m.availableModels)) {
				const parsed = m.availableModels.filter((x) => x !== null && typeof x === "object").map((x) => ({
					id: String(x.modelId ?? x.id ?? ""),
					name: String(x.name ?? x.modelId ?? x.id ?? ""),
					provider: this.id,
					description: typeof x.description === "string" ? x.description : void 0
				})).filter((x) => x.id !== "");
				if (parsed.length > 0) return parsed;
			}
		}
		if (Array.isArray(raw.configOptions)) for (const opt of raw.configOptions) {
			if (!opt || typeof opt !== "object") continue;
			const rec = opt;
			if (rec.category !== "model" && rec.id !== "model") continue;
			if (!Array.isArray(rec.options)) continue;
			const parsed = rec.options.filter((x) => x !== null && typeof x === "object").map((x) => ({
				id: String(x.value ?? x.id ?? ""),
				name: String(x.name ?? x.label ?? x.value ?? x.id ?? ""),
				provider: this.id,
				description: typeof x.description === "string" ? x.description : void 0
			})).filter((x) => x.id !== "");
			if (parsed.length > 0) return parsed;
		}
		return [];
	}
	captureModelsMetadata(cache, raw) {
		const keepPinned = cache.pinnedModel !== "";
		if (!keepPinned && typeof raw.model === "string" && raw.model.trim() !== "") cache.model = raw.model.trim();
		if (raw.models && typeof raw.models === "object") {
			const m = raw.models;
			if (!keepPinned && typeof m.currentModelId === "string" && m.currentModelId.trim() !== "") cache.model = m.currentModelId.trim();
		}
		const parsed = this.extractModelsFromRaw(raw);
		if (parsed.length > 0) this.cachedModels = this.normalizeModelsCatalog(parsed);
	}
	handleUpdate(ev) {
		const sid = ev.sessionId || (this.replayingSessions.size === 1 ? [...this.replayingSessions][0] : "");
		if (!sid) return;
		const s = this.getOrCreateCache(sid);
		const u = ev.update;
		const kind = typeof u.sessionUpdate === "string" ? u.sessionUpdate : "";
		const isReplay = this.replayingSessions.has(sid);
		if (kind === "user_message_chunk") {
			const txt = this.extractChunkText(u);
			if (!txt) return;
			s.activeAssistant = null;
			const last = s.messages[s.messages.length - 1];
			if (isReplay && last && last.role === "user") last.text += txt;
			else {
				if (shouldResetTasksOnNewUserTurn(s.tasks)) s.tasks = [];
				s.messages.push({
					seq: s.messages.length + 1,
					role: "user",
					text: txt,
					time: Date.now()
				});
			}
			return;
		}
		if (kind === "agent_thought_chunk") {
			const delta = this.extractChunkText(u);
			if (!delta) return;
			const a = this.ensureActiveAssistant(s);
			a.thinking = (a.thinking ?? "") + delta;
			s.updatedAt = Date.now();
			if (!isReplay) this.emit(sid, {
				type: "thinking",
				thinking: delta,
				running: true
			});
			return;
		}
		if (kind === "agent_message_chunk") {
			const delta = this.extractChunkText(u);
			if (!delta) return;
			const a = this.ensureActiveAssistant(s);
			a.text += delta;
			s.updatedAt = Date.now();
			if (!isReplay) this.emit(sid, {
				type: "delta",
				text: delta,
				running: true
			});
			return;
		}
		if (kind === "plan") {
			s.tasks = parseTaskStepArray(u.entries ?? u.plan ?? u.steps ?? u.items);
			s.updatedAt = Date.now();
			if (!isReplay) this.emit(sid, {
				type: "tasks",
				tasks: cloneTaskSteps(s.tasks),
				running: s.running
			});
			return;
		}
		if (kind === "tool_call" || kind === "tool_call_update") {
			const a = this.ensureActiveAssistant(s);
			if (!a.tools) a.tools = [];
			const callId = typeof u.toolCallId === "string" ? u.toolCallId : `tool-${a.tools.length}`;
			const name = typeof u.title === "string" && u.title.trim() !== "" ? u.title : typeof u.kind === "string" ? u.kind : "tool";
			const rawStatus = typeof u.status === "string" ? u.status : "";
			const status = rawStatus === "failed" || rawStatus === "error" ? "error" : rawStatus === "completed" || rawStatus === "done" ? "done" : "running";
			let existing = a.tools.find((t) => t.id === callId);
			const inputStr = u.rawInput !== void 0 ? JSON.stringify(u.rawInput).slice(0, 200) : "";
			const outStr = u.rawOutput !== void 0 ? JSON.stringify(u.rawOutput).slice(0, 200) : "";
			const summary = inputStr || outStr || name;
			const traceStatus = status === "error" ? "err" : status === "done" ? "ok" : "run";
			if (!existing) {
				existing = {
					id: callId,
					name,
					summary,
					status: traceStatus
				};
				a.tools.push(existing);
			} else {
				if (name && name !== "tool") existing.name = name;
				if (summary) existing.summary = summary;
				existing.status = traceStatus;
			}
			const taskToolName = typeof u.toolName === "string" && u.toolName.trim() !== "" ? u.toolName : existing.name;
			const taskMut = applyTaskToolCall(s.tasks, taskToolName, u.rawInput);
			if (taskMut.changed) {
				s.tasks = taskMut.tasks;
				if (!isReplay) this.emit(sid, {
					type: "tasks",
					tasks: cloneTaskSteps(s.tasks),
					running: true
				});
			}
			if (!isReplay) this.emit(sid, {
				type: "tool",
				toolId: callId,
				toolName: existing.name,
				toolInput: inputStr,
				toolOutput: outStr,
				toolStatus: status,
				running: true
			});
		}
	}
	autoApprovePermissions() {
		return false;
	}
	pickAutoApproveOptionId(req) {
		const opts = req.options;
		const allowAlways = opts.find((o) => o.kind === "allow_always");
		if (allowAlways) return allowAlways.optionId;
		const allowOnce = opts.find((o) => o.kind === "allow_once");
		if (allowOnce) return allowOnce.optionId;
		const allowAny = opts.find((o) => typeof o.kind === "string" && o.kind.toLowerCase().includes("allow"));
		if (allowAny) return allowAny.optionId;
		const nonReject = opts.find((o) => !(typeof o.kind === "string" && o.kind.toLowerCase().includes("reject")) && !o.name.toLowerCase().includes("reject") && !o.name.toLowerCase().includes("deny") && !o.name.includes("拒绝"));
		if (nonReject) return nonReject.optionId;
		return opts[0]?.optionId ?? "allow";
	}
	handlePermission(req) {
		const sid = req.sessionId;
		if (!sid) {
			this.client?.replyPermission(req.rpcId, null);
			return;
		}
		if (this.autoApprovePermissions()) {
			const chosen = this.pickAutoApproveOptionId(req);
			this.client?.replyPermission(req.rpcId, chosen);
			return;
		}
		const s = this.getOrCreateCache(sid);
		const askId = `${this.id}-ask-${randomUUID().slice(0, 8)}`;
		const opts = req.options.map((o) => ({
			label: o.name,
			description: o.kind ?? "",
			value: o.optionId
		}));
		if (opts.length === 0) opts.push({
			label: "允许",
			value: "allow"
		}, {
			label: "拒绝",
			value: ""
		});
		const inputPreview = req.rawInput !== void 0 ? `\n${JSON.stringify(req.rawInput).slice(0, 260)}` : "";
		const ask = {
			askId,
			sessionId: formatSessionId(this.id, sid),
			createdAt: Date.now(),
			questions: [{
				header: `${this.label} 权限审批`,
				question: `${req.title}${inputPreview}`,
				multiSelect: false,
				options: opts
			}]
		};
		s.pendingAsk = {
			ask,
			rpcId: req.rpcId,
			optionIds: opts.map((o) => o.value ?? "")
		};
		this.emit(sid, {
			type: "ask",
			asking: true,
			ask
		});
		this.emitNotify(sid, "asking");
	}
	async probe(force = false) {
		const spec = this.ensureSpec(force);
		if (!spec) return {
			installed: false,
			version: "",
			binaryPath: "",
			error: this.missingCliMessage()
		};
		return {
			installed: true,
			version: await probeCliVersion(spec.cli, force) || "installed",
			binaryPath: spec.cli.displayPath
		};
	}
	async fetchAcpSessions() {
		if (this.inflightList) return await this.inflightList;
		const p = (async () => {
			try {
				const client = this.client ?? (this.autoInitForList() && this.ensureSpec() ? this.ensureClient() : null);
				if (!client) return [];
				return await client.listSessions();
			} catch {
				return [];
			} finally {
				this.inflightList = null;
			}
		})();
		this.inflightList = p;
		return await p;
	}
	async listSessions(limit = 40) {
		let rawList = [];
		if (this.client) rawList = await this.fetchAcpSessions();
		if (rawList.length === 0) rawList = await this.listViaCliFallback(limit);
		if (rawList.length === 0 && !this.client && this.autoInitForList()) rawList = await this.fetchAcpSessions();
		const rows = [];
		const seen = /* @__PURE__ */ new Set();
		for (const item of rawList) {
			const rawId = typeof item.sessionId === "string" ? item.sessionId : typeof item.id === "string" ? item.id : "";
			if (!rawId || seen.has(rawId)) continue;
			seen.add(rawId);
			const title = typeof item.title === "string" && item.title.trim() !== "" ? item.title.trim() : this.defaultSessionTitle(false);
			const cwdRaw = typeof item.cwd === "string" ? item.cwd : typeof item.directory === "string" ? item.directory : homedir();
			const cwd = this.normalizeSessionCwd(cwdRaw);
			const updatedRaw = item.updatedAt ?? item.updated ?? item.created;
			const parsedUpdatedAt = typeof updatedRaw === "number" ? updatedRaw : typeof updatedRaw === "string" ? Date.parse(updatedRaw) || 0 : 0;
			const cache = this.getOrCreateCache(rawId, cwd, title);
			if (parsedUpdatedAt > 0) cache.updatedAt = parsedUpdatedAt;
			rows.push({
				id: formatSessionId(this.id, rawId),
				rawId,
				backend: this.id,
				title: cache.title,
				cwd: cache.cwd,
				updatedAt: cache.updatedAt,
				running: cache.running,
				asking: cache.pendingAsk !== null,
				model: cache.model ? {
					provider: this.id,
					model: cache.model,
					reasoningEffort: ""
				} : null
			});
		}
		for (const cache of this.sessions.values()) {
			if (seen.has(cache.rawId)) continue;
			rows.push({
				id: formatSessionId(this.id, cache.rawId),
				rawId: cache.rawId,
				backend: this.id,
				title: cache.title,
				cwd: cache.cwd,
				updatedAt: cache.updatedAt,
				running: cache.running,
				asking: cache.pendingAsk !== null,
				model: cache.model ? {
					provider: this.id,
					model: cache.model,
					reasoningEffort: ""
				} : null
			});
		}
		rows.sort((a, b) => b.updatedAt - a.updatedAt);
		return rows.slice(0, limit);
	}
	async loadHistoryOnce(rawId, cache) {
		if (cache.loaded || cache.running) return;
		const existing = this.inflightLoads.get(rawId);
		if (existing) {
			await existing;
			return;
		}
		const run = async () => {
			if (cache.loaded || cache.running) return;
			const client = this.ensureClient();
			const prevMessages = cache.messages.slice();
			cache.messages = [];
			cache.activeAssistant = null;
			this.replayingSessions.add(rawId);
			try {
				const res = await client.loadSession(rawId, cache.cwd);
				this.captureModelsMetadata(cache, res);
				cache.boundToProcess = true;
				if (cache.messages.length === 0 && prevMessages.length > 0) cache.messages = prevMessages;
				cache.loaded = true;
			} catch {
				if (cache.messages.length === 0 && prevMessages.length > 0) cache.messages = prevMessages;
				try {
					const res = await client.resumeSession(rawId, cache.cwd);
					this.captureModelsMetadata(cache, res);
					cache.boundToProcess = true;
				} catch {}
			} finally {
				this.replayingSessions.delete(rawId);
				cache.activeAssistant = null;
			}
		};
		let releaseQueue = () => {};
		const prevChain = this.loadChain;
		this.loadChain = new Promise((resolve) => {
			releaseQueue = resolve;
		});
		let task;
		task = (async () => {
			await prevChain;
			try {
				await run();
			} finally {
				releaseQueue();
				if (this.inflightLoads.get(rawId) === task) this.inflightLoads.delete(rawId);
			}
		})();
		this.inflightLoads.set(rawId, task);
		await task;
	}
	async ensureSessionBound(rawId, cache) {
		if (cache.boundToProcess) return;
		const client = this.ensureClient();
		if (!cache.loaded) {
			await this.loadHistoryOnce(rawId, cache);
			if (cache.boundToProcess) return;
		}
		try {
			const res = await client.resumeSession(rawId, cache.cwd);
			this.captureModelsMetadata(cache, res);
			cache.boundToProcess = true;
			return;
		} catch {}
		const prevMessages = cache.messages.slice();
		this.replayingSessions.add(rawId);
		try {
			cache.messages = [];
			cache.activeAssistant = null;
			const res = await client.loadSession(rawId, cache.cwd);
			this.captureModelsMetadata(cache, res);
			cache.boundToProcess = true;
			if (cache.messages.length === 0 && prevMessages.length > 0) cache.messages = prevMessages;
			if (cache.messages.length > 0) cache.loaded = true;
		} finally {
			this.replayingSessions.delete(rawId);
			cache.activeAssistant = null;
		}
	}
	async getMessages(rawId, opts) {
		const cache = this.getOrCreateCache(rawId);
		const isLightPreviewProbe = opts?.compact === true && opts?.limit === 1;
		if (!cache.loaded && !cache.running && !isLightPreviewProbe) await this.loadHistoryOnce(rawId, cache);
		const all = cache.messages;
		const lim = opts?.limit && opts.limit > 0 ? opts.limit : all.length;
		const start = Math.max(0, all.length - lim);
		return {
			messages: all.slice(start),
			total: all.length,
			hasMore: start > 0,
			model: cache.model || void 0,
			cwd: cache.cwd,
			running: cache.running,
			asking: cache.pendingAsk !== null,
			tasks: cloneTaskSteps(cache.tasks)
		};
	}
	async createSession(cwd, opts) {
		const safeCwd = validateWorkingDir(cwd, true);
		const client = this.ensureClient();
		const { sessionId, raw } = await client.newSession(safeCwd);
		const cache = this.getOrCreateCache(sessionId, safeCwd, opts?.title || this.defaultSessionTitle(true));
		cache.loaded = true;
		cache.boundToProcess = true;
		cache.updatedAt = Date.now();
		this.captureModelsMetadata(cache, raw);
		if (opts?.model && opts.model.trim() !== "" && this.capabilities.modelSwitch) try {
			if (await client.setModel(sessionId, opts.model.trim())) cache.model = opts.model.trim();
		} catch {}
		return {
			id: formatSessionId(this.id, sessionId),
			rawId: sessionId,
			backend: this.id,
			title: cache.title,
			cwd: cache.cwd,
			updatedAt: cache.updatedAt,
			running: false,
			asking: false,
			model: cache.model ? {
				provider: this.id,
				model: cache.model,
				reasoningEffort: ""
			} : null
		};
	}
	async sendMessage(rawId, text, opts) {
		const cache = this.getOrCreateCache(rawId, opts?.cwd);
		if (cache.running) throw new Error(`${this.label} 当前会话正在运行，请等待完成或先中断`);
		const client = this.ensureClient();
		await this.ensureSessionBound(rawId, cache);
		const desiredModel = opts?.model && opts.model.trim() !== "" ? opts.model.trim() : cache.pinnedModel;
		if (desiredModel !== "" && this.capabilities.modelSwitch) {
			const target = this.resolveModelTarget(desiredModel, cache.pinnedEffort || void 0);
			if (cache.appliedProcessModel !== target.acpModelId) try {
				if (await client.setModel(rawId, target.acpModelId, target.baseModel, target.thoughtLevel)) {
					cache.model = target.acpModelId;
					cache.appliedProcessModel = target.acpModelId;
				}
			} catch {}
		}
		const promptBlocks = [];
		if (text.trim() !== "") promptBlocks.push({
			type: "text",
			text
		});
		if (opts?.images && opts.images.length > 0) for (const img of opts.images) promptBlocks.push({
			type: "image",
			mimeType: img.mime || "image/jpeg",
			data: img.data
		});
		if (promptBlocks.length === 0) throw new Error("消息内容不能为空");
		if (shouldResetTasksOnNewUserTurn(cache.tasks)) {
			cache.tasks = [];
			this.emit(rawId, {
				type: "tasks",
				tasks: [],
				running: true
			});
		}
		const runId = `${this.id}-${Date.now()}`;
		const imgCount = opts?.images?.length ?? 0;
		const userDisplayText = imgCount > 0 ? text.trim() !== "" ? `${text.trim()}\n[已附带 ${String(imgCount)} 张图片]` : `[已附带 ${String(imgCount)} 张图片]` : text;
		const userMsg = {
			seq: cache.messages.length + 1,
			role: "user",
			text: userDisplayText,
			time: Date.now()
		};
		cache.messages.push(userMsg);
		this.onPhoneTurnMessage(rawId, userMsg);
		if (cache.title === this.defaultSessionTitle(true) || cache.title === this.defaultSessionTitle(false)) cache.title = text.trim().slice(0, 36) || cache.title;
		cache.activeAssistant = null;
		cache.running = true;
		cache.updatedAt = Date.now();
		this.emit(rawId, {
			type: "status",
			running: true
		});
		const runPrompt = async () => {
			try {
				await client.prompt(rawId, promptBlocks);
			} catch (firstErr) {
				const msg1 = firstErr instanceof Error ? firstErr.message : String(firstErr);
				if (!(!cache.activeAssistant && /not\s+found|not\s+loaded|unknown\s+session|exited|closed|stdin/i.test(msg1))) throw firstErr;
				cache.boundToProcess = false;
				cache.appliedProcessModel = "";
				await this.ensureSessionBound(rawId, cache);
				if (cache.pinnedModel !== "" && this.capabilities.modelSwitch) {
					const target = this.resolveModelTarget(cache.pinnedModel, cache.pinnedEffort || void 0);
					try {
						if (await this.ensureClient().setModel(rawId, target.acpModelId, target.baseModel, target.thoughtLevel)) cache.appliedProcessModel = target.acpModelId;
					} catch {}
				}
				await this.ensureClient().prompt(rawId, promptBlocks);
			}
		};
		runPrompt().then(() => {
			cache.running = false;
			const finishedAssistant = cache.activeAssistant;
			if (finishedAssistant) {
				if (finishedAssistant.tools) {
					for (const t of finishedAssistant.tools) if (t.status === "run") t.status = "ok";
				}
				this.onPhoneTurnMessage(rawId, {
					...finishedAssistant,
					tools: finishedAssistant.tools ? finishedAssistant.tools.map((t) => ({ ...t })) : void 0
				});
			}
			cache.activeAssistant = null;
			cache.updatedAt = Date.now();
			if (cache.tasks.length > 0) {
				cache.tasks = settleTasksOnTurnEnd(cache.tasks, true);
				this.emit(rawId, {
					type: "tasks",
					tasks: cloneTaskSteps(cache.tasks),
					running: false
				});
			}
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "completed");
		}).catch((err) => {
			cache.running = false;
			const msg = err instanceof Error ? err.message : String(err);
			const a = this.ensureActiveAssistant(cache);
			const notice = `[${this.label} 执行中断] ${msg}`;
			a.text = a.text.trim() !== "" ? `${a.text}\n\n${notice}` : notice;
			this.onPhoneTurnMessage(rawId, {
				...a,
				tools: a.tools ? a.tools.map((t) => ({ ...t })) : void 0
			});
			cache.activeAssistant = null;
			cache.updatedAt = Date.now();
			this.emit(rawId, {
				type: "error",
				error: msg,
				running: false
			});
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "error");
		});
		return {
			ok: true,
			runId,
			status: "started"
		};
	}
	async abort(rawId) {
		const cache = this.sessions.get(rawId);
		if (this.client) this.client.cancel(rawId);
		if (cache) {
			if (cache.pendingAsk) {
				this.client?.replyPermission(cache.pendingAsk.rpcId, null);
				cache.pendingAsk = null;
				this.emit(rawId, {
					type: "ask",
					asking: false,
					ask: null
				});
			}
			cache.running = false;
			cache.activeAssistant = null;
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "interrupted");
		}
		return true;
	}
	subscribe(rawId, listener) {
		let set = this.listeners.get(rawId);
		if (!set) {
			set = /* @__PURE__ */ new Set();
			this.listeners.set(rawId, set);
		}
		set.add(listener);
		return () => {
			const s = this.listeners.get(rawId);
			if (!s) return;
			s.delete(listener);
			if (s.size === 0) this.listeners.delete(rawId);
		};
	}
	getAsk(rawId) {
		return { pending: this.sessions.get(rawId)?.pendingAsk?.ask ?? null };
	}
	async answerAsk(rawId, askId, answers) {
		const s = this.sessions.get(rawId);
		if (!s?.pendingAsk) return false;
		if (askId && s.pendingAsk.ask.askId !== askId) return false;
		const pending = s.pendingAsk;
		s.pendingAsk = null;
		const chosenLabel = Object.values(answers)[0] ?? "";
		const q = pending.ask.questions[0];
		let chosenOptionId = null;
		if (q) {
			const idx = q.options.findIndex((o) => o.label === chosenLabel || o.value === chosenLabel);
			if (idx >= 0) {
				const oid = pending.optionIds[idx];
				chosenOptionId = oid && oid.trim() !== "" ? oid : null;
			}
		}
		this.client?.replyPermission(pending.rpcId, chosenOptionId);
		this.emit(rawId, {
			type: "ask",
			asking: false,
			ask: null
		});
		return true;
	}
	async listModels() {
		if (this.cachedModels.length > 0) return this.cachedModels;
		if (this.inflightModels) return await this.inflightModels;
		const p = (async () => {
			try {
				const list = await this.listModelsViaCliFallback();
				if (list.length > 0) this.cachedModels = this.normalizeModelsCatalog(list);
				return this.cachedModels;
			} catch {
				return this.cachedModels;
			} finally {
				this.inflightModels = null;
			}
		})();
		this.inflightModels = p;
		return await p;
	}
	async setModel(rawId, model, reasoningEffort) {
		if (!this.capabilities.modelSwitch) return false;
		const client = this.ensureClient();
		const cache = this.getOrCreateCache(rawId);
		if (!cache.boundToProcess) await this.ensureSessionBound(rawId, cache);
		const target = this.resolveModelTarget(model, reasoningEffort);
		const ok = await client.setModel(rawId, target.acpModelId, target.baseModel, target.thoughtLevel);
		if (ok) {
			cache.model = target.acpModelId;
			cache.pinnedModel = target.acpModelId;
			cache.pinnedEffort = target.thoughtLevel ?? "";
			cache.pinnedModelAt = Date.now();
			cache.appliedProcessModel = target.acpModelId;
		}
		return ok;
	}
	isRunning(rawId) {
		return this.sessions.get(rawId)?.running === true;
	}
	dispose() {
		this.client?.dispose();
		this.client = null;
		this.inflightList = null;
		this.inflightModels = null;
		this.cachedModels = [];
		this.sessions.clear();
		this.listeners.clear();
	}
};
//#endregion
//#region src/context-usage.ts
/**
* 跨引擎统一上下文窗口与构成明细计算器（Apache-2.0 原创实现）：
* - 上下文窗口容量按优先级实时解析：
*   1) 当前会话/引擎直接上报的权威窗口值（DSH context.window、Codex modelContextWindow、
*      OpenClaw contextTokens、Antigravity SQLite gen_metadata maxContextTokens）；
*   2) 运行期各引擎动态发现的模型目录注册表（Antigravity / OpenCode / OpenClaw）；
*   3) 本机磁盘缓存与后台静默同步的公开模型能力目录（~/.dsh/model-context-cache.json，24h 节流、离线无阻）；
*   4) 最新主流模型系列启发式兜底（含 Gemini 4 Neon/Carbon/Argon/Hydrogen 1M、Claude 4.6/5.5 1M 等）；
* - 结合当前活跃上下文窗口（自最近一次压缩/检查点起）中各类内容的双语 token 密度估算，
*   构造精确对齐总占用量的分类构成明细，供手机端圆环进度与多段占比条直接渲染。
*/
const BUCKET_META = [
	{
		key: "tool_result",
		label: "工具结果"
	},
	{
		key: "assistant",
		label: "模型回复"
	},
	{
		key: "tool_call",
		label: "工具调用"
	},
	{
		key: "skill",
		label: "Skill"
	},
	{
		key: "compaction",
		label: "压缩摘要"
	},
	{
		key: "subagent",
		label: "子代理通知"
	},
	{
		key: "system",
		label: "系统与工具定义"
	},
	{
		key: "user",
		label: "用户消息"
	}
];
const MIN_VALID_WINDOW = 16e3;
const MAX_VALID_WINDOW = 16e6;
const REMOTE_CATALOG_TTL_MS = 1440 * 60 * 1e3;
const REMOTE_RETRY_COOLDOWN_MS = 1800 * 1e3;
const MODELS_DEV_API_URL = "https://models.dev/api.json";
/** 运行期由各引擎原生接口/本地元数据实测到的权威模型窗口表（优先级高于远程目录）。 */
const engineWindowMap = /* @__PURE__ */ new Map();
/** 从 ~/.dsh/model-context-cache.json 加载并后台按天静默更新的公开模型窗口目录。 */
const remoteWindowMap = /* @__PURE__ */ new Map();
let diskCacheLoaded = false;
let remoteUpdatedAt = 0;
let lastRemoteAttemptAt = 0;
let remoteSyncInFlight = false;
function modelCacheFilePath() {
	const customHome = (process.env.DSH_HOME ?? "").trim();
	return join(customHome !== "" ? customHome : join(homedir(), ".dsh"), "model-context-cache.json");
}
function normalizeModelLookupKeys(modelRaw) {
	const raw = (modelRaw || "").trim().toLowerCase();
	if (!raw) return [];
	const keys = /* @__PURE__ */ new Set();
	const push = (k) => {
		const clean = k.trim();
		if (clean) keys.add(clean);
	};
	push(raw);
	const slashIdx = raw.lastIndexOf("/");
	const bare = slashIdx >= 0 ? raw.slice(slashIdx + 1) : raw;
	push(bare);
	const noBracket = bare.replace(/\[[^\]]+\]$/g, "").trim();
	push(noBracket);
	const noEffort = noBracket.replace(/-(xhigh|high|medium|low|max|minimal|tiered|thinking)$/i, "").trim();
	push(noEffort);
	push(noEffort.replace(/-tiered$/i, "").trim());
	return Array.from(keys);
}
function isReasonableWindow(n) {
	return Number.isFinite(n) && n >= MIN_VALID_WINDOW && n <= MAX_VALID_WINDOW;
}
/** 由各引擎在读取本地元数据/模型目录时注册实测上下文窗口，供全局复用。 */
function registerModelContextWindow(modelRaw, windowTokens) {
	const win = Math.round(windowTokens);
	if (!isReasonableWindow(win)) return;
	for (const key of normalizeModelLookupKeys(modelRaw)) engineWindowMap.set(key, win);
}
function ensureDiskCatalogLoaded() {
	if (diskCacheLoaded) return;
	diskCacheLoaded = true;
	try {
		const p = modelCacheFilePath();
		if (!existsSync(p)) return;
		const parsed = JSON.parse(readFileSync(p, "utf8"));
		if (typeof parsed.updatedAt === "number" && Number.isFinite(parsed.updatedAt)) remoteUpdatedAt = parsed.updatedAt;
		if (parsed.windows && typeof parsed.windows === "object") {
			for (const [k, v] of Object.entries(parsed.windows)) if (typeof v === "number" && isReasonableWindow(v)) remoteWindowMap.set(k.toLowerCase(), Math.round(v));
		}
	} catch {}
}
function maybeRefreshRemoteCatalog() {
	ensureDiskCatalogLoaded();
	if (remoteSyncInFlight) return;
	const now = Date.now();
	if (remoteUpdatedAt > 0 && now - remoteUpdatedAt < REMOTE_CATALOG_TTL_MS) return;
	if (lastRemoteAttemptAt > 0 && now - lastRemoteAttemptAt < REMOTE_RETRY_COOLDOWN_MS) return;
	remoteSyncInFlight = true;
	lastRemoteAttemptAt = now;
	(async () => {
		try {
			const res = await fetch(MODELS_DEV_API_URL, {
				method: "GET",
				headers: { accept: "application/json" },
				signal: AbortSignal.timeout(6e3)
			});
			if (!res.ok) return;
			const payload = await res.json();
			if (!payload || typeof payload !== "object") return;
			const extracted = {};
			for (const [provId, provVal] of Object.entries(payload)) {
				if (!provVal || typeof provVal !== "object") continue;
				const modelsObj = provVal.models;
				if (!modelsObj || typeof modelsObj !== "object") continue;
				for (const [modelId, modelVal] of Object.entries(modelsObj)) {
					if (!modelVal || typeof modelVal !== "object") continue;
					const limit = modelVal.limit;
					if (!limit || typeof limit !== "object") continue;
					const ctx = Number(limit.context ?? 0);
					if (!isReasonableWindow(ctx)) continue;
					const win = Math.round(ctx);
					const idLow = modelId.trim().toLowerCase();
					const fullLow = `${provId.trim().toLowerCase()}/${idLow}`;
					extracted[fullLow] = win;
					if (!(idLow in extracted) || win > extracted[idLow]) extracted[idLow] = win;
				}
			}
			if (Object.keys(extracted).length < 20) return;
			remoteWindowMap.clear();
			for (const [k, v] of Object.entries(extracted)) remoteWindowMap.set(k, v);
			remoteUpdatedAt = Date.now();
			const target = modelCacheFilePath();
			mkdirSync(dirname(target), { recursive: true });
			const tmp = `${target}.${String(process.pid)}.tmp`;
			writeFileSync(tmp, `${JSON.stringify({
				updatedAt: remoteUpdatedAt,
				windows: extracted
			})}\n`, "utf8");
			renameSync(tmp, target);
		} catch {} finally {
			remoteSyncInFlight = false;
		}
	})();
}
/** 按优先级查询运行期引擎注册表与远端同步目录中的模型窗口上限。 */
function lookupDynamicContextWindow(modelRaw) {
	ensureDiskCatalogLoaded();
	maybeRefreshRemoteCatalog();
	const keys = normalizeModelLookupKeys(modelRaw);
	for (const k of keys) {
		const hit = engineWindowMap.get(k);
		if (hit && isReasonableWindow(hit)) return hit;
	}
	for (const k of keys) {
		const hit = remoteWindowMap.get(k);
		if (hit && isReasonableWindow(hit)) return hit;
	}
	return 0;
}
function createEmptyContextBuckets() {
	return {
		tool_result: 0,
		assistant: 0,
		tool_call: 0,
		skill: 0,
		compaction: 0,
		subagent: 0,
		system: 0,
		user: 0
	};
}
/**
* 轻量双语/代码 token 估算（无需加载大型分词器）：
* - 常规 ASCII 文本约 0.30 tok/char，符号密集的 JSON/代码略高（约 0.36 tok/char）；
* - 中日韩/非 ASCII 字符约 0.68 tok/char。
*/
function estimateTextTokens(text) {
	if (!text) return 0;
	const len = text.length;
	let nonAscii = 0;
	let punct = 0;
	const countSample = (start, step) => {
		let sampled = 0;
		for (let i = start; i < len; i += step) {
			sampled++;
			const c = text.charCodeAt(i);
			if (c > 127) nonAscii++;
			else if (c >= 33 && c <= 47 || c >= 58 && c <= 64 || c >= 91 && c <= 96 || c >= 123 && c <= 126) punct++;
		}
		return sampled;
	};
	const sampled = countSample(0, len <= 8192 ? 1 : Math.max(1, Math.floor(len / 4096)));
	if (sampled <= 0) return 0;
	const nonAsciiRatio = nonAscii / sampled;
	const punctRatio = punct / sampled;
	const estNonAscii = len * nonAsciiRatio;
	const estAscii = len - estNonAscii;
	return Math.max(1, Math.round(estAscii * (punctRatio > .14 ? .36 : .3) + estNonAscii * .68));
}
/** 根据实时权威元数据、动态目录与最新模型规则解析上下文窗口上限（并兜底不小于当前已用 token）。 */
function inferContextWindow(modelRaw, usedTokens = 0, explicitWindow = 0) {
	let win = isReasonableWindow(explicitWindow) ? Math.round(explicitWindow) : 0;
	if (win <= 0) win = lookupDynamicContextWindow(modelRaw);
	if (win <= 0) {
		const m = (modelRaw || "").trim().toLowerCase();
		if (m.includes("[1m]") || m.includes("-1m")) win = 1e6;
		else if (m.includes("[2m]") || m.includes("-2m")) win = 2e6;
		else if (m.includes("gemini-4") || m.includes("neon") || m.includes("carbon") || m.includes("argon") || m.includes("hydrogen")) win = 1048576;
		else if (m.includes("gemini")) win = 1048576;
		else if (m.includes("claude")) win = /claude-(opus|sonnet|fable)-(4[._-][6-9]|5\b|5[._-])/i.test(m) || /opus[._-]?5|sonnet[._-]?5|fable[._-]?5/i.test(m) ? 1e6 : 2e5;
		else if (m.includes("deepseek")) win = m.includes("v4") || m.includes("flash") ? 1048576 : 128e3;
		else if (m.includes("kimi")) win = 256e3;
		else if (m.includes("codex")) win = 258400;
		else if (/gpt-5\.[4-9]|gpt-4\.1/i.test(m)) win = 1e6;
		else if (m.includes("gpt-5") || m.includes("o3") || m.includes("o4")) win = 4e5;
		else if (m.includes("gpt-oss")) win = 131072;
		else if (m.includes("gpt-4")) win = 128e3;
		else if (m.includes("glm-5.3") || m.includes("glm-5.4")) win = 1e6;
		else if (m.includes("glm-5") || m.includes("glm-4")) win = 2e5;
		else if (m.includes("qwen")) win = 262144;
		else win = 2e5;
	}
	if (usedTokens > win) win = [
		2e5,
		258400,
		4e5,
		512e3,
		1e6,
		1048576,
		2e6
	].find((t) => t >= usedTokens) ?? Math.ceil(usedTokens * 1.25 / 1e3) * 1e3;
	return win;
}
/**
* 将原始分类 token 估算与权威 `used` 总量对齐：
* - 若可见历史估算总和小于真实 prompt token，将差额自然归入「系统与工具定义」（含系统提示词、工具声明、MCP 声明与用户规则）；
* - 若可见历史估算总和大于真实 prompt token（例如部分历史已裁剪或字符密度偏高），保留至少约 4% 给基础系统开销（若系统项已有测量则按实计），其余按比例缩放到精确总和；
* - 返回按占比从高到低排序的非零分类列表，保证各分类之和严格等于 `used`。
*/
function buildContextUsage(usedRaw, model, buckets, explicitWindow = 0) {
	const used = Number.isFinite(usedRaw) && usedRaw > 0 ? Math.round(usedRaw) : 0;
	if (used <= 0) return null;
	const window = inferContextWindow(model, used, explicitWindow);
	if (!buckets) return {
		used,
		window
	};
	const values = {
		tool_result: Math.max(0, Math.round(buckets.tool_result)),
		assistant: Math.max(0, Math.round(buckets.assistant)),
		tool_call: Math.max(0, Math.round(buckets.tool_call)),
		skill: Math.max(0, Math.round(buckets.skill)),
		compaction: Math.max(0, Math.round(buckets.compaction)),
		subagent: Math.max(0, Math.round(buckets.subagent)),
		system: Math.max(0, Math.round(buckets.system)),
		user: Math.max(0, Math.round(buckets.user))
	};
	const rawSum = Object.values(values).reduce((acc, n) => acc + n, 0);
	if (rawSum <= 0) return {
		used,
		window
	};
	const scaled = { ...values };
	if (rawSum < used) {
		const gap = used - rawSum;
		const systemBaselineCap = Math.min(24e3, Math.max(6e3, Math.round(used * .14)));
		const systemAdd = values.system < systemBaselineCap ? Math.min(gap, systemBaselineCap - values.system) : 0;
		scaled.system = values.system + systemAdd;
		const remGap = gap - systemAdd;
		const histSum = rawSum - values.system;
		if (remGap > 0 && histSum > 0) {
			const ratio = (histSum + remGap) / histSum;
			for (const { key } of BUCKET_META) {
				if (key === "system") continue;
				scaled[key] = Math.round(values[key] * ratio);
			}
		} else if (remGap > 0) scaled.system += remGap;
		const diff = used - Object.values(scaled).reduce((acc, n) => acc + n, 0);
		if (diff !== 0) {
			let maxKey = "tool_result";
			let maxVal = -1;
			for (const { key } of BUCKET_META) if (scaled[key] > maxVal) {
				maxVal = scaled[key];
				maxKey = key;
			}
			scaled[maxKey] = Math.max(0, scaled[maxKey] + diff);
		}
	} else if (rawSum > used) {
		const ratio = used / rawSum;
		for (const { key } of BUCKET_META) scaled[key] = Math.round(values[key] * ratio);
		const diff = used - Object.values(scaled).reduce((acc, n) => acc + n, 0);
		if (diff !== 0) {
			let maxKey = "tool_result";
			let maxVal = -1;
			for (const { key } of BUCKET_META) if (scaled[key] > maxVal) {
				maxVal = scaled[key];
				maxKey = key;
			}
			scaled[maxKey] = Math.max(0, scaled[maxKey] + diff);
		}
	}
	const breakdown = [];
	for (const { key, label } of BUCKET_META) {
		const tok = scaled[key];
		if (tok > 0) breakdown.push({
			key,
			label,
			tokens: tok
		});
	}
	breakdown.sort((a, b) => b.tokens - a.tokens);
	return breakdown.length > 0 ? {
		used,
		window,
		breakdown
	} : {
		used,
		window
	};
}
/** 生成用于 SSE 变化检测的稳定上下文指纹。 */
function contextUsageFingerprint(ctx) {
	if (!ctx) return "";
	const bd = ctx.breakdown ? ctx.breakdown.map((b) => `${b.key}:${String(b.tokens)}`).join(",") : "";
	return `${String(ctx.used)}/${String(ctx.window)}|${bd}`;
}
//#endregion
//#region src/backends/antigravity-transcript.ts
/**
* Antigravity 实时磁盘转录读取器：
* - 直接按字节偏移增量读取 `~/.gemini/antigravity/brain/<id>/.system_generated/logs/transcript.jsonl`，
*   同步桌面端与手机端发出的全部最新消息、思考过程与工具调用轨迹；
* - 结合只读 SQLite `conversations/<id>.db`（`steps.status === 2`）及 `-wal` 时间戳实时感知
*   桌面端「正在思考（step_type=15） / 正在执行工具（step_type=132）」状态，无需等待回合结束。
*/
const MAX_CACHE_ENTRIES = 24;
const MAX_THINKING_CHARS$1 = 4e3;
const RECENT_WAL_MS = 9e4;
const MAX_RECENT_READ_BYTES = 24 * 1024 * 1024;
const RUNNING_HYSTERESIS_MS = 9e3;
const INTER_STEP_GRACE_MS = 18e3;
const MOBILE_MSG_MARKER = "[Agent Mobile 手机消息]";
const MOBILE_ATT_MARKER = "[Agent Mobile 附件]";
let sqliteCtorLoaded = false;
let sqliteCtor = null;
function getSqliteCtor() {
	if (sqliteCtorLoaded) return sqliteCtor;
	sqliteCtorLoaded = true;
	try {
		const mod = createRequire(import.meta.url)("node:sqlite");
		if (typeof mod?.DatabaseSync === "function") sqliteCtor = mod.DatabaseSync;
	} catch {
		sqliteCtor = null;
	}
	return sqliteCtor;
}
const cache = /* @__PURE__ */ new Map();
const abortedAtMap = /* @__PURE__ */ new Map();
const bridgeLiveHints = /* @__PURE__ */ new Map();
/** 供 agent-mobile-bridge Hook 写入实时工具执行提示（合并进权威磁盘快照，避免与 SSE 产生双气泡竞争）。 */
function setAntigravityBridgeLiveHint(rawId, hint) {
	if (!hint.running) {
		bridgeLiveHints.delete(rawId);
		return;
	}
	bridgeLiveHints.set(rawId, {
		...hint,
		updatedAt: Date.now()
	});
}
/** 清除指定会话的 SQLite 滞回宽限与 Bridge 实时运行提示（当桌面 Language Server 明确回报空闲或 Stop 时调用）。 */
function clearAntigravityLiveGrace(rawId) {
	bridgeLiveHints.delete(rawId);
	const st = cache.get(rawId);
	if (st) {
		st.walCacheState = null;
		st.walCacheFromGrace = false;
		st.lastRunningTrueAt = 0;
	}
}
/** 记录会话被用户主动中断的时刻，立即清除运行中缓存，防止中断后残留「正在思考」态。 */
function markAntigravityAborted(rawId) {
	abortedAtMap.set(rawId, Date.now());
	clearAntigravityLiveGrace(rawId);
}
/** 清除主动中断标记（当用户发起新一轮对话时调用）。 */
function clearAntigravityAborted(rawId) {
	abortedAtMap.delete(rawId);
}
function baseAntigravityDir() {
	return join(homedir(), ".gemini", "antigravity");
}
function antigravityTranscriptPath(rawId) {
	const full = antigravityFullTranscriptPath(rawId);
	try {
		if (existsSync(full) && statSync(full).size > 0) return full;
	} catch {}
	return join(baseAntigravityDir(), "brain", rawId, ".system_generated", "logs", "transcript.jsonl");
}
function antigravityFullTranscriptPath(rawId) {
	return join(baseAntigravityDir(), "brain", rawId, ".system_generated", "logs", "transcript_full.jsonl");
}
function sanitizeCompactTruncation(text) {
	if (!text.includes("<truncated ")) return text;
	return text.replace(/<truncated\s+\d+\s+bytes>/gi, "…");
}
const fullContextCache = /* @__PURE__ */ new Map();
const MAX_FULL_TAIL_BYTES = 12 * 1024 * 1024;
function isSkillToolCall(name, rawArgs) {
	if (name === "skill") return true;
	if (rawArgs && typeof rawArgs === "object") {
		const a = rawArgs;
		const p = unquoteArg(a.Path || a.AbsolutePath || a.TargetFile || "");
		if (/skill\.md$/i.test(p) || /[\\/]skills[\\/]/i.test(p)) return true;
	}
	return false;
}
function ingestContextLine(buckets, pendingSkillQueue, obj) {
	const type = typeof obj.type === "string" ? obj.type : "";
	const source = typeof obj.source === "string" ? obj.source : "";
	const content = typeof obj.content === "string" ? obj.content : "";
	let promptTokens = 0;
	let model = "";
	if (type === "CHECKPOINT") {
		buckets.tool_result = 0;
		buckets.assistant = 0;
		buckets.tool_call = 0;
		buckets.skill = 0;
		buckets.compaction = 0;
		buckets.subagent = 0;
		buckets.system = 0;
		buckets.user = 0;
		pendingSkillQueue.length = 0;
		if (content) buckets.compaction += estimateTextTokens(content);
		return {
			promptTokens,
			model
		};
	}
	if (type === "SYSTEM_MESSAGE" || source === "SYSTEM") {
		if (content) if (content.includes("[Message]") || content.includes("sender=")) buckets.subagent += estimateTextTokens(content);
		else buckets.system += estimateTextTokens(content);
		return {
			promptTokens,
			model
		};
	}
	if (type === "USER_INPUT" || source === "USER_EXPLICIT" || source === "USER") {
		const mediaArr = Array.isArray(obj.media) ? obj.media : [];
		const text = extractUserText$1(content, 0);
		if (text.includes("[Message]") && text.includes("sender=")) buckets.subagent += estimateTextTokens(text);
		else if (text || mediaArr.length > 0) buckets.user += estimateTextTokens(text) + mediaArr.length * 258;
		return {
			promptTokens,
			model
		};
	}
	if (type === "PLANNER_RESPONSE") {
		if (typeof obj.model === "string" && obj.model.trim() !== "") model = obj.model.trim();
		const inTok = typeof obj.input_tokens === "number" ? obj.input_tokens : 0;
		const crTok = typeof obj.cache_read_tokens === "number" ? obj.cache_read_tokens : 0;
		const cwTok = typeof obj.cache_write_tokens === "number" ? obj.cache_write_tokens : 0;
		if (inTok + crTok + cwTok > 0) promptTokens = inTok + crTok + cwTok;
		if (content) buckets.assistant += estimateTextTokens(content);
		if (typeof obj.thinking === "string" && obj.thinking) buckets.assistant += estimateTextTokens(obj.thinking);
		const toolCalls = Array.isArray(obj.tool_calls) ? obj.tool_calls : [];
		pendingSkillQueue.length = 0;
		for (const rawTc of toolCalls) {
			if (!rawTc || typeof rawTc !== "object") continue;
			const tc = rawTc;
			const name = typeof tc.name === "string" ? tc.name : "";
			pendingSkillQueue.push(isSkillToolCall(name, tc.args));
			try {
				buckets.tool_call += estimateTextTokens(JSON.stringify(tc));
			} catch {
				buckets.tool_call += 20;
			}
		}
		return {
			promptTokens,
			model
		};
	}
	if (type === "GENERIC" && source === "MODEL") {
		const isSkill = pendingSkillQueue.shift() === true;
		if (content) {
			const tok = estimateTextTokens(content);
			if (isSkill || /---\s*\nname:[\s\S]{0,200}description:/i.test(content.slice(0, 400))) buckets.skill += tok;
			else buckets.tool_result += tok;
		}
	}
	return {
		promptTokens,
		model
	};
}
/** 增量读取完整未截断转录 `transcript_full.jsonl`，获取精确活跃上下文构成。 */
function readFullTranscriptContext(rawId) {
	const filePath = antigravityFullTranscriptPath(rawId);
	let st;
	try {
		st = statSync(filePath);
		if (!st.isFile() || st.size === 0) return null;
	} catch {
		return null;
	}
	let ctxSt = fullContextCache.get(rawId);
	if (!ctxSt || ctxSt.filePath !== filePath || st.size < ctxSt.byteOffset) ctxSt = {
		filePath,
		byteOffset: 0,
		leftover: "",
		buckets: createEmptyContextBuckets(),
		pendingSkillQueue: [],
		lastPromptTokens: 0,
		model: ""
	};
	if (st.size > ctxSt.byteOffset) {
		if (ctxSt.byteOffset === 0 && st.size > MAX_FULL_TAIL_BYTES) ctxSt.byteOffset = st.size - MAX_FULL_TAIL_BYTES;
		const delta = readBytes(filePath, ctxSt.byteOffset, st.size - ctxSt.byteOffset);
		ctxSt.byteOffset = st.size;
		const lines = (ctxSt.leftover + delta).split("\n");
		ctxSt.leftover = lines.pop() ?? "";
		for (const rawLine of lines) {
			const line = rawLine.trim();
			if (!line) continue;
			try {
				const parsed = JSON.parse(line);
				if (!parsed || typeof parsed !== "object") continue;
				const info = ingestContextLine(ctxSt.buckets, ctxSt.pendingSkillQueue, parsed);
				if (info.promptTokens > 0) ctxSt.lastPromptTokens = info.promptTokens;
				if (info.model) ctxSt.model = info.model;
			} catch {}
		}
	}
	fullContextCache.delete(rawId);
	fullContextCache.set(rawId, ctxSt);
	while (fullContextCache.size > MAX_CACHE_ENTRIES) {
		const oldest = fullContextCache.keys().next().value;
		if (oldest === void 0) break;
		fullContextCache.delete(oldest);
	}
	return {
		buckets: ctxSt.buckets,
		promptTokens: ctxSt.lastPromptTokens,
		model: ctxSt.model
	};
}
function antigravityDbPath(rawId) {
	return join(baseAntigravityDir(), "conversations", `${rawId}.db`);
}
function unquoteArg(val) {
	if (typeof val !== "string") return val === void 0 || val === null ? "" : String(val);
	const s = val.trim();
	if (s.length >= 2 && s.startsWith("\"") && s.endsWith("\"")) try {
		const parsed = JSON.parse(s);
		if (typeof parsed === "string") return parsed;
	} catch {
		return s.slice(1, -1);
	}
	return s;
}
function formatToolSummary(name, rawArgs) {
	if (!rawArgs || typeof rawArgs !== "object") return "";
	const args = rawArgs;
	const summary = unquoteArg(args.toolSummary || args.Description || args.focus || args.query);
	if (summary) return summary.slice(0, 140);
	const pathVal = unquoteArg(args.Path || args.AbsolutePath || args.TargetFile || args.ScriptPath);
	if (pathVal) return basename(pathVal.replace(/\\/g, "/")) || pathVal.slice(-80);
	const cmdVal = unquoteArg(args.CommandLine);
	if (cmdVal) return cmdVal.replace(/\s+/g, " ").trim().slice(0, 120);
	if (name === "update_steps" && typeof args.steps === "string") return "更新执行计划";
	for (const k of Object.keys(args)) {
		const v = unquoteArg(args[k]).replace(/\s+/g, " ").trim();
		if (v) return `${k}: ${v}`.slice(0, 100);
	}
	return "";
}
function summarizeMobileAttachmentBlock(attBlock) {
	const lines = attBlock.split(/\r?\n/).map((l) => l.trim()).filter((l) => l.startsWith("- "));
	if (lines.length === 0) return "";
	if (lines.every((l) => /\.(png|jpe?g|webp|gif)$/i.test(l))) return lines.length === 1 ? "[已附带 1 张图片]" : `[已附带 ${String(lines.length)} 张图片]`;
	return lines.length === 1 ? "[已附带 1 个附件]" : `[已附带 ${String(lines.length)} 个附件]`;
}
function stripMobileAttachmentDirective(body) {
	const idx = body.indexOf(MOBILE_ATT_MARKER);
	if (idx < 0) return body.trim();
	const main = body.slice(0, idx).trim();
	const attNote = summarizeMobileAttachmentBlock(body.slice(idx + 17));
	if (main && attNote) return `${main}\n${attNote}`;
	return main || attNote;
}
/** 识别经 `agentapi send-message` 由 Agent Mobile 手机端投递的真实用户消息（非本机系统通知）。 */
function extractMobileBridgeUserMessage(rawContent) {
	if (!rawContent || !rawContent.includes("[Agent Mobile 手机消息]")) return null;
	const m = /<SYSTEM_MESSAGE>[\s\S]*?\[Message\][^\n]*?\bcontent=([\s\S]*?)\r?\n?<\/SYSTEM_MESSAGE>/i.exec(rawContent);
	const extracted = (m ? m[1] : rawContent).trim();
	if (!extracted.startsWith("[Agent Mobile 手机消息]")) return null;
	return stripMobileAttachmentDirective(extracted.slice(19).trim()) || null;
}
function extractUserText$1(rawContent, mediaCount) {
	let body = "";
	const m = /<USER_REQUEST>([\s\S]*?)<\/USER_REQUEST>/i.exec(rawContent);
	if (m) body = m[1].trim();
	else body = rawContent.replace(/<ADDITIONAL_METADATA>[\s\S]*?<\/ADDITIONAL_METADATA>/gi, "").replace(/<\/?USER_REQUEST>/gi, "").trim();
	body = stripMobileAttachmentDirective(body);
	if (mediaCount > 0) {
		const note = mediaCount === 1 ? "[已附带 1 张图片]" : `[已附带 ${String(mediaCount)} 张图片]`;
		return body ? `${body}\n${note}` : note;
	}
	return body;
}
function parseIsoTimeOptional(raw) {
	if (typeof raw === "number" && Number.isFinite(raw) && raw > 9466848e5) return raw;
	if (typeof raw === "string" && raw.trim() !== "") {
		const t = Date.parse(raw);
		if (Number.isFinite(t) && t > 9466848e5) return t;
	}
	return 0;
}
function appendThinking(prev, chunk) {
	const clean = chunk.trim();
	if (!clean) return prev ?? "";
	const combined = prev && prev.trim() !== "" ? `${prev.trim()}\n\n${clean}` : clean;
	if (combined.length <= MAX_THINKING_CHARS$1) return combined;
	return combined.slice(combined.length - MAX_THINKING_CHARS$1);
}
function ensureAssistant(state, ts) {
	if (!state.activeAssistant) {
		const m = {
			seq: state.messages.length + 1,
			role: "assistant",
			text: "",
			thinking: "",
			tools: [],
			time: ts
		};
		state.messages.push(m);
		state.activeAssistant = m;
		state.pendingToolIndices = [];
		if (state.turnStartTime === 0) state.turnStartTime = ts;
	}
	return state.activeAssistant;
}
function finalizeAssistantTools(msg) {
	if (!msg?.tools) return;
	for (const t of msg.tools) if (t.status === "run") t.status = "ok";
}
function ingestTranscriptLine(state, rawLine) {
	const line = rawLine.trim();
	if (!line) return;
	let obj;
	try {
		const parsed = JSON.parse(line);
		if (!parsed || typeof parsed !== "object") return;
		obj = parsed;
	} catch {
		return;
	}
	const type = typeof obj.type === "string" ? obj.type : "";
	const source = typeof obj.source === "string" ? obj.source : "";
	const status = typeof obj.status === "string" ? obj.status : "";
	const parsedTs = parseIsoTimeOptional(obj.created_at);
	if (parsedTs > state.lastEventTime) state.lastEventTime = parsedTs;
	const ts = parsedTs > 0 ? parsedTs : state.lastEventTime || state.fileMtimeMs || Date.now();
	const ctxInfo = ingestContextLine(state.windowBuckets, state.pendingToolIsSkill, obj);
	if (ctxInfo.promptTokens > 0) state.lastPromptTokens = ctxInfo.promptTokens;
	if (type === "CHECKPOINT") return;
	if (type === "SYSTEM_MESSAGE" || source === "SYSTEM") {
		const mobileUserText = extractMobileBridgeUserMessage(typeof obj.content === "string" ? sanitizeCompactTruncation(obj.content) : "");
		if (!mobileUserText) return;
		state.stats.turns += 1;
		finalizeAssistantTools(state.activeAssistant);
		state.activeAssistant = null;
		state.pendingToolIndices = [];
		state.liveFocus = "";
		state.turnStartTime = ts;
		state.turnTokensIn = 0;
		state.turnTokensOut = 0;
		state.lastStepType = "USER_INPUT";
		state.lastStepStatus = status || "DONE";
		state.lastStepHasTools = false;
		if (shouldResetTasksOnNewUserTurn(state.tasks)) state.tasks = [];
		state.messages.push({
			seq: state.messages.length + 1,
			role: "user",
			text: mobileUserText,
			time: ts
		});
		return;
	}
	if (type === "USER_INPUT" || source === "USER_EXPLICIT" || source === "USER") {
		state.stats.turns += 1;
		finalizeAssistantTools(state.activeAssistant);
		state.activeAssistant = null;
		state.pendingToolIndices = [];
		state.liveFocus = "";
		state.turnStartTime = ts;
		state.turnTokensIn = 0;
		state.turnTokensOut = 0;
		const text = extractUserText$1(typeof obj.content === "string" ? sanitizeCompactTruncation(obj.content) : "", (Array.isArray(obj.media) ? obj.media : []).length);
		state.lastStepType = "USER_INPUT";
		state.lastStepStatus = status || "DONE";
		state.lastStepHasTools = false;
		if (!text) return;
		if (shouldResetTasksOnNewUserTurn(state.tasks)) state.tasks = [];
		state.messages.push({
			seq: state.messages.length + 1,
			role: "user",
			text,
			time: ts
		});
		return;
	}
	if (type === "PLANNER_RESPONSE") {
		const a = ensureAssistant(state, ts);
		if (typeof obj.model === "string" && obj.model.trim() !== "") state.model = obj.model.trim();
		const rawIn = typeof obj.input_tokens === "number" && obj.input_tokens > 0 ? obj.input_tokens : 0;
		const rawCr = typeof obj.cache_read_tokens === "number" && obj.cache_read_tokens > 0 ? obj.cache_read_tokens : 0;
		const rawCw = typeof obj.cache_write_tokens === "number" && obj.cache_write_tokens > 0 ? obj.cache_write_tokens : 0;
		const outTok = typeof obj.output_tokens === "number" && obj.output_tokens > 0 ? obj.output_tokens : 0;
		const inTok = rawIn + rawCr;
		state.stats.steps += 1;
		state.stats.tokens.uncachedInputTokens += rawIn;
		state.stats.tokens.cacheReadTokens += rawCr;
		state.stats.tokens.cacheWriteTokens += rawCw;
		state.stats.tokens.outputTokens += outTok;
		if (inTok + rawCw > 0) state.lastPromptTokens = inTok + rawCw;
		if (inTok > state.turnTokensIn) state.turnTokensIn = inTok;
		state.turnTokensOut += outTok;
		if (typeof obj.thinking === "string" && obj.thinking.trim() !== "") a.thinking = appendThinking(a.thinking, obj.thinking);
		const toolCalls = Array.isArray(obj.tool_calls) ? obj.tool_calls : [];
		state.stats.toolCalls += toolCalls.length;
		state.pendingToolIndices = [];
		if (toolCalls.length > 0) {
			if (!a.tools) a.tools = [];
			const stepIdx = typeof obj.step_index === "number" ? obj.step_index : state.messages.length;
			for (let i = 0; i < toolCalls.length; i++) {
				const rawTc = toolCalls[i];
				if (!rawTc || typeof rawTc !== "object") continue;
				const tc = rawTc;
				const name = typeof tc.name === "string" && tc.name.trim() !== "" ? tc.name.trim() : "tool";
				const summary = formatToolSummary(name, tc.args);
				if (name === "update_focus" && summary) state.liveFocus = summary;
				const taskMut = applyTaskToolCall(state.tasks, name, tc.args);
				if (taskMut.changed) state.tasks = taskMut.tasks;
				const trace = {
					id: `ag-${String(stepIdx)}-${String(i)}`,
					name,
					summary: summary || name,
					status: "run"
				};
				a.tools.push(trace);
				state.pendingToolIndices.push(a.tools.length - 1);
			}
		}
		const content = typeof obj.content === "string" ? sanitizeCompactTruncation(obj.content) : "";
		if (content.trim() !== "") a.text = a.text.trim() !== "" ? `${a.text}\n\n${content}` : content;
		state.lastStepType = "PLANNER_RESPONSE";
		state.lastStepStatus = status || "DONE";
		state.lastStepHasTools = toolCalls.length > 0;
		if (toolCalls.length === 0 && status === "DONE" && content.trim() !== "") {
			finalizeAssistantTools(a);
			a.turn = {
				status: "completed",
				ms: state.turnStartTime > 0 ? Math.max(0, ts - state.turnStartTime) : 0,
				tokensIn: state.turnTokensIn,
				tokensOut: state.turnTokensOut,
				atSeq: a.seq,
				finishedAt: ts
			};
			state.liveFocus = "";
		}
		return;
	}
	if (type === "GENERIC" && source === "MODEL") {
		state.lastStepType = "GENERIC";
		state.lastStepStatus = status || "DONE";
		const a = state.activeAssistant;
		if (a?.tools && state.pendingToolIndices.length > 0) {
			const idx = state.pendingToolIndices[0];
			const trace = a.tools[idx];
			if (trace) if (status === "RUNNING") trace.status = "run";
			else if (status === "ERROR") {
				trace.status = "err";
				state.pendingToolIndices.shift();
			} else {
				trace.status = "ok";
				state.pendingToolIndices.shift();
			}
		}
	}
}
function decodeJsonFieldFromBlob(blob, key) {
	if (!blob) return "";
	const raw = typeof blob === "string" ? blob : blob instanceof Uint8Array ? Buffer.from(blob).toString("utf8") : "";
	if (!raw) return "";
	const m = new RegExp(`"${key}"\\s*:\\s*"((?:[^"\\\\]|\\\\.)*)"`).exec(raw);
	if (!m || !m[1]) return "";
	try {
		return JSON.parse(`"${m[1]}"`);
	} catch {
		return m[1];
	}
}
function readBgTaskLogTail(rawId, stepIdx) {
	const logPath = join(baseAntigravityDir(), "brain", rawId, ".system_generated", "tasks", `task-${String(stepIdx)}.log`);
	try {
		if (!existsSync(logPath)) return {
			lastLine: "",
			logTail: "",
			logMtimeMs: 0
		};
		const st = statSync(logPath);
		if (!st.isFile()) return {
			lastLine: "",
			logTail: "",
			logMtimeMs: 0
		};
		const start = Math.max(0, st.size - 2048);
		const tailSlice = readBytes(logPath, start, st.size - start).replace(/\x1b\[[0-9;?]*[A-Za-z]/g, "").replace(/\r/g, "\n").split("\n").map((l) => l.trim()).filter((l) => l.length > 0).slice(-6);
		return {
			lastLine: tailSlice.length > 0 ? tailSlice[tailSlice.length - 1].slice(0, 120) : "",
			logTail: tailSlice.join("\n").slice(0, 900),
			logMtimeMs: st.mtimeMs
		};
	} catch {
		return {
			lastLine: "",
			logTail: "",
			logMtimeMs: 0
		};
	}
}
function extractBgTaskFromRow(rawId, row) {
	const idx = Number(row.idx ?? 0);
	const payload = row.step_payload;
	const toolSummary = decodeJsonFieldFromBlob(payload, "toolSummary").trim();
	const cmdLine = decodeJsonFieldFromBlob(payload, "CommandLine").replace(/\s+/g, " ").trim();
	const desc = decodeJsonFieldFromBlob(payload, "Description").trim();
	const summary = (toolSummary || desc || cmdLine || `后台任务 #${String(idx)}`).slice(0, 110);
	const logInfo = readBgTaskLogTail(rawId, idx);
	return {
		idx,
		id: `ag-bg-${String(idx)}`,
		summary,
		lastLine: logInfo.lastLine,
		logTail: logInfo.logTail,
		logMtimeMs: logInfo.logMtimeMs
	};
}
function probeSqliteLiveState(rawId, state) {
	const dbPath = antigravityDbPath(rawId);
	const walPath = `${dbPath}-wal`;
	let walMtimeMs = 0;
	let walSize = 0;
	try {
		if (existsSync(walPath)) {
			const ws = statSync(walPath);
			walMtimeMs = ws.mtimeMs;
			walSize = ws.size;
		} else if (existsSync(dbPath)) {
			const ds = statSync(dbPath);
			walMtimeMs = ds.mtimeMs;
			walSize = ds.size;
		} else return {
			running: false,
			sqliteActive: false,
			phase: "idle",
			walMtimeMs: 0,
			maxStepIdx: 0,
			bgTasks: []
		};
	} catch {
		return {
			running: false,
			sqliteActive: false,
			phase: "idle",
			walMtimeMs: 0,
			maxStepIdx: 0,
			bgTasks: []
		};
	}
	const now = Date.now();
	const ageMs = now - walMtimeMs;
	const abortedAt = abortedAtMap.get(rawId) ?? 0;
	if (abortedAt > 0) {
		if (now - abortedAt < 3e4 && walMtimeMs <= abortedAt + 4e3) return {
			running: false,
			sqliteActive: false,
			phase: "idle",
			walMtimeMs,
			maxStepIdx: 0,
			bgTasks: []
		};
		if (walMtimeMs > abortedAt + 4e3 || now - abortedAt >= 3e4) abortedAtMap.delete(rawId);
	}
	let tasksDirMtime = 0;
	try {
		const tDir = join(baseAntigravityDir(), "brain", rawId, ".system_generated", "tasks");
		if (existsSync(tDir)) tasksDirMtime = statSync(tDir).mtimeMs;
	} catch {
		tasksDirMtime = 0;
	}
	if (state && state.walCacheState && state.walCacheMtime === walMtimeMs && state.walCacheSize === walSize) {
		const cachedLive = state.walCacheState;
		if (cachedLive.sqliteActive) {
			if (now - state.walCacheCheckedAt < 1200) return cachedLive;
		} else if (cachedLive.running) {
			if (ageMs > RECENT_WAL_MS || state.walCacheFromGrace && ageMs > INTER_STEP_GRACE_MS) return {
				running: false,
				sqliteActive: false,
				phase: "idle",
				walMtimeMs,
				maxStepIdx: cachedLive.maxStepIdx,
				bgTasks: []
			};
			return cachedLive;
		} else if (tasksDirMtime <= state.walCacheCheckedAt) return cachedLive;
	}
	const recentTasksActivity = tasksDirMtime > 0 && now - tasksDirMtime < 60 * 6e4;
	if (ageMs > 30 * 6e4 && !recentTasksActivity && !state?.walCacheState?.sqliteActive) {
		const idle = {
			running: false,
			sqliteActive: false,
			phase: "idle",
			walMtimeMs,
			maxStepIdx: 0,
			bgTasks: []
		};
		if (state) {
			state.walCacheMtime = walMtimeMs;
			state.walCacheSize = walSize;
			state.walCacheCheckedAt = now;
			state.walCacheState = idle;
			state.walCacheFromGrace = false;
		}
		return idle;
	}
	const DatabaseSync = getSqliteCtor();
	if (DatabaseSync && existsSync(dbPath)) {
		let db = null;
		try {
			db = new DatabaseSync(dbPath, { readOnly: true });
			const activeRows = db.prepare("SELECT idx, step_type, status, task_details, step_payload FROM steps WHERE status = 2 ORDER BY idx DESC LIMIT 12").all();
			const latestRows = db.prepare("SELECT idx, step_type, status FROM steps ORDER BY idx DESC LIMIT 3").all();
			let maxStepIdx = 0;
			for (const r of latestRows) {
				const idx = Number(r.idx ?? 0);
				if (idx > maxStepIdx) maxStepIdx = idx;
			}
			let running = false;
			let sqliteActive = false;
			let phase = "idle";
			let fromGrace = false;
			const bgTasks = [];
			if (activeRows.length > 0) {
				running = true;
				sqliteActive = true;
				let hasThinking = false;
				for (const r of activeRows) {
					const idx = Number(r.idx ?? 0);
					if (idx > maxStepIdx) maxStepIdx = idx;
					const stepType = Number(r.step_type ?? 0);
					if (stepType === 15) hasThinking = true;
					else if (stepType === 132) bgTasks.push(extractBgTaskFromRow(rawId, r));
				}
				phase = bgTasks.length > 0 ? "tool" : hasThinking ? "thinking" : "tool";
			}
			const terminalPlannerDone = state !== void 0 && state.lastStepType === "PLANNER_RESPONSE" && state.lastStepStatus === "DONE" && !state.lastStepHasTools;
			if (!running && !terminalPlannerDone && ageMs < INTER_STEP_GRACE_MS && latestRows.length > 0) {
				const latestType = Number(latestRows[0].step_type ?? 0);
				const latestStatus = Number(latestRows[0].status ?? 0);
				if (latestType === 14 || latestType === 132 && latestStatus === 3) {
					running = true;
					phase = "thinking";
					fromGrace = true;
				}
			}
			if (!running && state && state.lastRunningTrueAt > 0 && now - state.lastRunningTrueAt < RUNNING_HYSTERESIS_MS && !(terminalPlannerDone && ageMs > 900)) {
				running = true;
				phase = state.pendingToolIndices.length > 0 ? "tool" : "thinking";
				fromGrace = true;
			}
			let latestBgMtime = walMtimeMs;
			for (const bt of bgTasks) if (bt.logMtimeMs > latestBgMtime) latestBgMtime = bt.logMtimeMs;
			const res = {
				running,
				sqliteActive,
				phase,
				walMtimeMs: latestBgMtime,
				maxStepIdx,
				bgTasks
			};
			if (state) {
				state.walCacheMtime = walMtimeMs;
				state.walCacheSize = walSize;
				state.walCacheCheckedAt = now;
				state.walCacheState = res;
				state.walCacheFromGrace = fromGrace;
				if (running && !fromGrace) state.lastRunningTrueAt = now;
			}
			return res;
		} catch {
			if (state && state.lastRunningTrueAt > 0 && now - state.lastRunningTrueAt < RUNNING_HYSTERESIS_MS) return {
				running: true,
				sqliteActive: state.walCacheState?.sqliteActive === true,
				phase: state.pendingToolIndices.length > 0 ? "tool" : "thinking",
				walMtimeMs,
				maxStepIdx: state.walCacheState?.maxStepIdx ?? 0,
				bgTasks: state.walCacheState?.bgTasks ?? []
			};
		} finally {
			try {
				db?.close();
			} catch {}
		}
	}
	const heuristicRunning = ageMs < RECENT_WAL_MS && state !== void 0 && (state.lastStepStatus === "RUNNING" || state.lastStepType === "USER_INPUT" || state.lastStepType === "GENERIC" || state.lastStepType === "PLANNER_RESPONSE" && state.lastStepHasTools);
	const fallback = {
		running: heuristicRunning,
		sqliteActive: false,
		phase: heuristicRunning ? state?.pendingToolIndices.length ? "tool" : "thinking" : "idle",
		walMtimeMs,
		maxStepIdx: 0,
		bgTasks: []
	};
	if (state) {
		state.walCacheMtime = walMtimeMs;
		state.walCacheSize = walSize;
		state.walCacheCheckedAt = now;
		state.walCacheState = fallback;
		state.walCacheFromGrace = true;
	}
	return fallback;
}
function readProtoVarint(buf, pos) {
	let val = 0;
	let shift = 0;
	let i = pos;
	while (i < buf.length && shift <= 49) {
		const b = buf[i++];
		val += (b & 127) * 2 ** shift;
		if ((b & 128) === 0) return {
			val,
			next: i
		};
		shift += 7;
	}
	return null;
}
function skipProtoValue(buf, pos, wireType) {
	if (wireType === 0) {
		const v = readProtoVarint(buf, pos);
		return v ? v.next : buf.length;
	}
	if (wireType === 1) return Math.min(buf.length, pos + 8);
	if (wireType === 2) {
		const len = readProtoVarint(buf, pos);
		return len ? Math.min(buf.length, len.next + len.val) : buf.length;
	}
	if (wireType === 5) return Math.min(buf.length, pos + 4);
	return buf.length;
}
/**
* 轻量跳扫 Antigravity SQLite `gen_metadata` 最新 protobuf 载荷，
* 提取权威模型标识（3.28）与服务端实际上下文窗口上限（3.13.2.22，如 1048576）。
*/
function parseGenMetaContextWindow(raw) {
	let model = "";
	let contextWindow = 0;
	const scan3132 = (sub) => {
		let p = 0;
		while (p < sub.length) {
			const tag = readProtoVarint(sub, p);
			if (!tag) break;
			const fn = Math.floor(tag.val / 8);
			const wt = tag.val & 7;
			p = tag.next;
			if (fn === 22 && wt === 0) {
				const v = readProtoVarint(sub, p);
				if (v && v.val >= 32e3 && v.val <= 16e6) contextWindow = Math.round(v.val);
				p = v ? v.next : sub.length;
			} else p = skipProtoValue(sub, p, wt);
		}
	};
	const scan313 = (sub) => {
		let p = 0;
		while (p < sub.length) {
			const tag = readProtoVarint(sub, p);
			if (!tag) break;
			const fn = Math.floor(tag.val / 8);
			const wt = tag.val & 7;
			p = tag.next;
			if (fn === 2 && wt === 2) {
				const len = readProtoVarint(sub, p);
				if (!len) break;
				const end = Math.min(sub.length, len.next + len.val);
				scan3132(sub.subarray(len.next, end));
				p = end;
			} else p = skipProtoValue(sub, p, wt);
		}
	};
	const scan3 = (sub) => {
		let p = 0;
		while (p < sub.length) {
			const tag = readProtoVarint(sub, p);
			if (!tag) break;
			const fn = Math.floor(tag.val / 8);
			const wt = tag.val & 7;
			p = tag.next;
			if (fn === 13 && wt === 2) {
				const len = readProtoVarint(sub, p);
				if (!len) break;
				const end = Math.min(sub.length, len.next + len.val);
				scan313(sub.subarray(len.next, end));
				p = end;
			} else if (fn === 28 && wt === 2) {
				const len = readProtoVarint(sub, p);
				if (!len) break;
				const end = Math.min(sub.length, len.next + len.val);
				if (len.val > 0 && len.val < 128) model = Buffer.from(sub.subarray(len.next, end)).toString("utf8").trim();
				p = end;
			} else p = skipProtoValue(sub, p, wt);
		}
	};
	let pos = 0;
	while (pos < raw.length) {
		const tag = readProtoVarint(raw, pos);
		if (!tag) break;
		const fn = Math.floor(tag.val / 8);
		const wt = tag.val & 7;
		pos = tag.next;
		if (fn === 3 && wt === 2) {
			const len = readProtoVarint(raw, pos);
			if (!len) break;
			const end = Math.min(raw.length, len.next + len.val);
			scan3(raw.subarray(len.next, end));
			pos = end;
			if (contextWindow > 0 && model !== "") break;
		} else pos = skipProtoValue(raw, pos, wt);
	}
	return {
		model,
		contextWindow
	};
}
function readAntigravityDbContextWindow(rawId, state) {
	const dbPath = antigravityDbPath(rawId);
	const walPath = `${dbPath}-wal`;
	let sig = "";
	try {
		if (!existsSync(dbPath)) return state.genMetaContextWindow;
		const stDb = statSync(dbPath);
		sig = `${String(Math.round(stDb.mtimeMs))}:${String(stDb.size)}`;
		if (existsSync(walPath)) {
			const stWal = statSync(walPath);
			sig += `|${String(Math.round(stWal.mtimeMs))}:${String(stWal.size)}`;
		}
	} catch {
		return state.genMetaContextWindow;
	}
	if (state.genMetaCacheSig === sig && state.genMetaContextWindow > 0) return state.genMetaContextWindow;
	const DatabaseSync = getSqliteCtor();
	if (!DatabaseSync) return state.genMetaContextWindow;
	let db = null;
	try {
		db = new DatabaseSync(dbPath, { readOnly: true });
		const blob = db.prepare("SELECT data FROM gen_metadata ORDER BY idx DESC LIMIT 1").all()[0]?.data;
		if (blob instanceof Uint8Array && blob.length > 0) {
			const parsed = parseGenMetaContextWindow(blob);
			if (parsed.model && !state.model) state.model = parsed.model;
			if (parsed.contextWindow > 0) {
				state.genMetaContextWindow = parsed.contextWindow;
				state.genMetaCacheSig = sig;
				const modelKey = parsed.model || state.model;
				if (modelKey) registerModelContextWindow(modelKey, parsed.contextWindow);
			}
		}
	} catch {} finally {
		try {
			db?.close();
		} catch {}
	}
	return state.genMetaContextWindow;
}
function touchCache(rawId, state) {
	cache.delete(rawId);
	cache.set(rawId, state);
	while (cache.size > MAX_CACHE_ENTRIES) {
		const oldest = cache.keys().next().value;
		if (oldest === void 0) break;
		cache.delete(oldest);
	}
}
function readBytes(filePath, offset, length) {
	if (length <= 0) return "";
	const fd = openSync(filePath, "r");
	try {
		const buf = Buffer.allocUnsafe(length);
		let totalRead = 0;
		while (totalRead < length) {
			const n = readSync(fd, buf, totalRead, length - totalRead, offset + totalRead);
			if (n <= 0) break;
			totalRead += n;
		}
		return buf.subarray(0, totalRead).toString("utf8");
	} finally {
		closeSync(fd);
	}
}
function lastPreviewText(messages) {
	for (let i = messages.length - 1; i >= 0; i--) {
		const txt = messages[i].text.replace(/\s+/g, " ").trim();
		if (txt) return txt.slice(0, 120);
	}
	return "";
}
let sessionIndexCache = null;
function invalidateAntigravitySessionIndex() {
	sessionIndexCache = null;
}
const SAFE_CONV_ID_RE = /^[a-z0-9][a-z0-9_-]{5,95}$/i;
function encodePbtxtString(val) {
	return JSON.stringify(val).slice(1, -1);
}
/**
* 更新或创建 `~/.gemini/antigravity/annotations/<rawId>.pbtxt`（作为 ConversationService 不可达时的原生兜底，
* 同时保持与 Antigravity 桌面端文本 Protobuf 注释格式 100% 兼容）。
*/
function mutateAntigravityPbtxtAnnotation(rawId, patch) {
	const cleanId = rawId.trim();
	if (!SAFE_CONV_ID_RE.test(cleanId)) return false;
	const file = join(join(baseAntigravityDir(), "annotations"), `${cleanId}.pbtxt`);
	let txt = "";
	try {
		if (existsSync(file)) txt = readFileSync(file, "utf8").trim();
	} catch {
		txt = "";
	}
	const tm = /\btitle:\s*"((?:[^"\\]|\\.)*)"/.exec(txt);
	let curTitle = tm ? decodePbtxtString(tm[1] ?? "") : "";
	let curArchived = /\barchived:\s*true\b/.test(txt);
	let curPinned = /\bpinned:\s*true\b/.test(txt);
	const archTsMatch = /\barchival_status_timestamp:\s*\{[^}]*\}/.exec(txt);
	const viewTsMatch = /\blast_user_view_time:\s*\{[^}]*\}/.exec(txt);
	if (patch.title !== void 0) curTitle = patch.title.trim();
	if (patch.archived !== void 0) curArchived = patch.archived;
	if (patch.pinned !== void 0) curPinned = patch.pinned;
	const nowSec = Math.floor(Date.now() / 1e3);
	const parts = [];
	if (curTitle !== "") parts.push(`title:"${encodePbtxtString(curTitle)}"`);
	if (curPinned) parts.push("pinned:true");
	if (curArchived) {
		parts.push("archived:true");
		parts.push(archTsMatch ? archTsMatch[0] : `archival_status_timestamp:{seconds:${String(nowSec)} nanos:0}`);
	}
	if (viewTsMatch) parts.push(viewTsMatch[0]);
	else parts.push(`last_user_view_time:{seconds:${String(nowSec)} nanos:0}`);
	try {
		atomicWriteSync(file, `${parts.join("  ")}\n`);
		invalidateAntigravitySessionIndex();
		return true;
	} catch {
		return false;
	}
}
/** 清理本机指定 Antigravity 会话的落盘目录与注释文件（供删除会话兜底使用）。 */
function deleteAntigravityLocalArtifacts(rawId) {
	const cleanId = rawId.trim();
	if (!SAFE_CONV_ID_RE.test(cleanId)) return false;
	const root = baseAntigravityDir();
	let touched = false;
	const targets = [
		join(root, "annotations", `${cleanId}.pbtxt`),
		join(root, "conversations", `${cleanId}.db`),
		join(root, "conversations", `${cleanId}.db-wal`),
		join(root, "conversations", `${cleanId}.db-shm`),
		join(root, "brain", cleanId)
	];
	for (const p of targets) try {
		if (existsSync(p)) {
			rmSync(p, {
				recursive: true,
				force: true
			});
			touched = true;
		}
	} catch {}
	cache.delete(cleanId);
	fullContextCache.delete(cleanId);
	abortedAtMap.delete(cleanId);
	invalidateAntigravitySessionIndex();
	return touched;
}
function parseAntigravityIsoTime(raw) {
	if (typeof raw !== "string") return 0;
	const s = raw.trim();
	if (!s || s.startsWith("0001-")) return 0;
	const norm = s.replace(" ", "T").replace(/\.(\d{3})\d+/, ".$1");
	const ms = Date.parse(norm);
	return Number.isFinite(ms) && ms > 9466848e5 ? ms : 0;
}
function parseFirstWorkspaceUri(raw) {
	if (typeof raw !== "string") return "";
	const s = raw.trim();
	if (!s) return "";
	if (s.startsWith("[")) try {
		const arr = JSON.parse(s);
		if (Array.isArray(arr)) {
			for (const item of arr) if (typeof item === "string" && item.trim()) return item.trim();
		}
	} catch {}
	return s;
}
function decodePbtxtString(raw) {
	try {
		return JSON.parse(`"${raw}"`);
	} catch {
		return raw;
	}
}
/**
* 读取 Antigravity 桌面端真实的会话元数据索引：
* - 结合 `annotations/<id>.pbtxt`（`archived:true` 与用户自定义标题）和
*   `conversation_summaries.db`（真实 `last_modified_time`、`nesting_depth`、`killed`、`preview`、`workspace_uris`）；
* - 用于准确过滤已在桌面端归档/隐藏的旧会话与子 Agent，并还原每条会话的真实活跃时间。
*/
function readAntigravitySessionIndex() {
	const root = baseAntigravityDir();
	const sumDbPath = join(root, "conversation_summaries.db");
	const sumWalPath = `${sumDbPath}-wal`;
	const annDir = join(root, "annotations");
	const statTag = (p) => {
		try {
			const st = statSync(p);
			return `${String(st.mtimeMs)}:${String(st.size)}`;
		} catch {
			return "0";
		}
	};
	const now = Date.now();
	const sig = `${statTag(sumDbPath)}|${statTag(sumWalPath)}|${statTag(annDir)}`;
	if (sessionIndexCache && sessionIndexCache.sig === sig && now - sessionIndexCache.checkedAt < 1500) return sessionIndexCache.map;
	const map = /* @__PURE__ */ new Map();
	const annMap = /* @__PURE__ */ new Map();
	try {
		if (existsSync(annDir)) for (const name of readdirSync(annDir)) {
			if (!name.endsWith(".pbtxt")) continue;
			const rawId = name.slice(0, -6);
			if (!rawId) continue;
			try {
				const txt = readFileSync(join(annDir, name), "utf8");
				const archived = /\barchived:\s*true\b/.test(txt);
				const pinned = /\bpinned:\s*true\b/.test(txt);
				const tm = /\btitle:\s*"((?:[^"\\]|\\.)*)"/.exec(txt);
				const title = tm ? decodePbtxtString(tm[1] ?? "").trim() : "";
				annMap.set(rawId, {
					archived,
					pinned,
					title
				});
			} catch {}
		}
	} catch {}
	const SqliteDb = getSqliteCtor();
	if (SqliteDb && existsSync(sumDbPath)) {
		let db = null;
		try {
			db = new SqliteDb(sumDbPath, { readOnly: true });
			const ftsArchived = /* @__PURE__ */ new Set();
			try {
				const ftsRows = db.prepare("SELECT conversation_id, MAX(archived) AS arch FROM conversations_fts GROUP BY conversation_id").all();
				for (const r of ftsRows) {
					const cid = typeof r.conversation_id === "string" ? r.conversation_id : "";
					if (cid && Number(r.arch ?? 0) === 1) ftsArchived.add(cid);
				}
			} catch {}
			const rows = db.prepare("SELECT conversation_id, title, preview, last_modified_time, status, project_id, nesting_depth, parent_conversation_id, not_fully_idle, killed, step_count, workspace_uris FROM conversation_summaries").all();
			for (const r of rows) {
				const rawId = typeof r.conversation_id === "string" ? r.conversation_id.trim() : "";
				if (!rawId) continue;
				const ann = annMap.get(rawId);
				const hasAnnotation = ann !== void 0;
				const sumTitle = typeof r.title === "string" ? r.title.trim() : "";
				const preview = typeof r.preview === "string" ? r.preview.replace(/\s+/g, " ").trim().slice(0, 120) : "";
				const title = ann?.title || sumTitle || (hasAnnotation && preview !== "" ? preview.slice(0, 28) : "");
				const updatedAt = parseAntigravityIsoTime(r.last_modified_time);
				const workspaceUri = parseFirstWorkspaceUri(r.workspace_uris);
				const projectId = typeof r.project_id === "string" ? r.project_id.trim() : "";
				const nestingDepth = Number(r.nesting_depth ?? 0);
				const parentId = typeof r.parent_conversation_id === "string" ? r.parent_conversation_id.trim() : "";
				const killed = Number(r.killed ?? 0) !== 0;
				const stepCount = Number(r.step_count ?? 0);
				const runningHint = (typeof r.status === "string" ? r.status : "") === "CASCADE_RUN_STATUS_RUNNING" || Number(r.not_fully_idle ?? 0) !== 0;
				const archived = ann?.archived === true || ftsArchived.has(rawId);
				const pinned = ann?.pinned === true;
				const isSubagent = nestingDepth > 0 || parentId !== "";
				const isOrphanStub = stepCount <= 0 && !title || !title && !hasAnnotation || !sumTitle && !ann?.title && projectId === "default-cli-project";
				const hidden = archived || isSubagent || killed || isOrphanStub;
				map.set(rawId, {
					rawId,
					title,
					preview,
					updatedAt,
					workspaceUri,
					projectId,
					stepCount,
					runningHint,
					archived,
					pinned,
					isSubagent,
					killed,
					isOrphanStub,
					hidden,
					hasAnnotation
				});
			}
		} catch {} finally {
			try {
				db?.close();
			} catch {}
		}
	}
	for (const [rawId, ann] of annMap.entries()) {
		if (map.has(rawId)) continue;
		map.set(rawId, {
			rawId,
			title: ann.title,
			preview: "",
			updatedAt: 0,
			workspaceUri: "",
			projectId: "",
			stepCount: 0,
			runningHint: false,
			archived: ann.archived,
			pinned: ann.pinned,
			isSubagent: false,
			killed: false,
			isOrphanStub: false,
			hidden: ann.archived,
			hasAnnotation: true
		});
	}
	sessionIndexCache = {
		sig,
		checkedAt: now,
		map
	};
	return map;
}
/** 轻量探测某个 Antigravity 会话是否正在桌面端运行（用于会话列表绿点与排序）。 */
function probeAntigravityDiskActivity(rawId) {
	const trPath = antigravityTranscriptPath(rawId);
	const cached = cache.get(rawId);
	const live = probeSqliteLiveState(rawId, cached);
	let trMtime = 0;
	let trExists = false;
	try {
		if (existsSync(trPath)) {
			trMtime = statSync(trPath).mtimeMs;
			trExists = true;
		}
	} catch {
		trExists = false;
	}
	const updatedAt = live.running ? Math.max(trMtime, live.walMtimeMs, cached?.lastEventTime ?? 0) : Math.max(trMtime, cached?.lastEventTime ?? 0);
	const cacheFresh = Boolean(cached && (!trExists || trMtime <= cached.fileMtimeMs));
	return {
		exists: trExists || live.walMtimeMs > 0,
		running: live.running,
		updatedAt,
		model: cached?.model ?? "",
		preview: cacheFresh && cached ? lastPreviewText(cached.messages) : ""
	};
}
/**
* 增量读取指定 Antigravity 会话的最新消息、思考链、工具轨迹与实时运行状态。
* 若该会话没有桌面端 `transcript.jsonl` 文件则返回 `null`（交由 ACP 内存缓存兜底）。
*/
function readAntigravityTranscript(rawId) {
	const filePath = antigravityTranscriptPath(rawId);
	let st;
	try {
		st = statSync(filePath);
		if (!st.isFile()) return null;
	} catch {
		return null;
	}
	let state = cache.get(rawId);
	if (!state || state.filePath !== filePath || st.size < state.byteOffset) state = {
		filePath,
		fileSize: 0,
		fileMtimeMs: 0,
		byteOffset: 0,
		leftover: "",
		messages: [],
		tasks: [],
		activeAssistant: null,
		pendingToolIndices: [],
		pendingToolIsSkill: [],
		turnStartTime: 0,
		turnTokensIn: 0,
		turnTokensOut: 0,
		lastPromptTokens: 0,
		stats: {
			turns: 0,
			steps: 0,
			toolCalls: 0,
			tokens: {
				uncachedInputTokens: 0,
				outputTokens: 0,
				cacheReadTokens: 0,
				cacheWriteTokens: 0
			}
		},
		windowBuckets: createEmptyContextBuckets(),
		model: "",
		liveFocus: "",
		lastStepType: "",
		lastStepStatus: "",
		lastStepHasTools: false,
		lastEventTime: 0,
		walCacheMtime: 0,
		walCacheSize: 0,
		walCacheCheckedAt: 0,
		walCacheState: null,
		walCacheFromGrace: false,
		lastRunningTrueAt: 0,
		genMetaCacheSig: "",
		genMetaContextWindow: 0
	};
	if (st.size > state.byteOffset) {
		let seekedMidFile = false;
		if (state.byteOffset === 0 && st.size > MAX_RECENT_READ_BYTES) {
			state.byteOffset = st.size - MAX_RECENT_READ_BYTES;
			seekedMidFile = true;
		}
		let delta = readBytes(filePath, state.byteOffset, st.size - state.byteOffset);
		state.byteOffset = st.size;
		state.fileSize = st.size;
		state.fileMtimeMs = st.mtimeMs;
		if (seekedMidFile) {
			const firstNl = delta.indexOf("\n");
			if (firstNl >= 0) delta = delta.slice(firstNl + 1);
		}
		const lines = (state.leftover + delta).split("\n");
		state.leftover = lines.pop() ?? "";
		for (const line of lines) ingestTranscriptLine(state, line);
	}
	touchCache(rawId, state);
	const live = probeSqliteLiveState(rawId, state);
	const rawBridgeHint = bridgeLiveHints.get(rawId);
	const terminalSettled = !live.running && state.lastStepType === "PLANNER_RESPONSE" && state.lastStepStatus === "DONE" && !state.lastStepHasTools;
	if (terminalSettled && rawBridgeHint && (state.fileMtimeMs >= rawBridgeHint.updatedAt - 1500 || Date.now() - rawBridgeHint.updatedAt > 6e3)) bridgeLiveHints.delete(rawId);
	const freshBridgeHint = bridgeLiveHints.get(rawId);
	const bridgeHint = freshBridgeHint && Date.now() - freshBridgeHint.updatedAt < 45e3 ? freshBridgeHint : null;
	const effectiveRunning = live.running || bridgeHint?.running === true;
	const outMessages = state.messages.map((m) => ({
		...m,
		tools: m.tools ? m.tools.map((t) => ({ ...t })) : void 0
	}));
	if (!effectiveRunning) {
		for (const m of outMessages) if (m.tools) {
			for (const t of m.tools) if (t.status === "run") t.status = "ok";
		}
	} else {
		const tail = outMessages[outMessages.length - 1];
		if (!tail || tail.role === "user") {
			const placeholderTools = [];
			if (bridgeHint?.toolName) placeholderTools.push({
				id: bridgeHint.toolId || `ag-bridge-${String(live.maxStepIdx)}`,
				name: bridgeHint.toolName,
				summary: bridgeHint.toolInput || bridgeHint.toolName,
				status: bridgeHint.toolStatus || "run"
			});
			const placeholder = {
				seq: outMessages.length + 1,
				role: "assistant",
				text: "",
				thinking: state.liveFocus ? `${state.liveFocus}…` : "正在思考分析当前上下文…",
				tools: placeholderTools,
				time: Date.now()
			};
			outMessages.push(placeholder);
		} else if (tail.role === "assistant") {
			if (tail.turn !== void 0) delete tail.turn;
			if (bridgeHint?.toolName) {
				if (!tail.tools) tail.tools = [];
				const tid = bridgeHint.toolId || `ag-bridge-${bridgeHint.toolName}`;
				const hit = tail.tools.find((t) => t.id === tid);
				if (hit) {
					if (bridgeHint.toolStatus) hit.status = bridgeHint.toolStatus;
				} else if (!tail.tools.some((t) => t.status === "run")) tail.tools.push({
					id: tid,
					name: bridgeHint.toolName,
					summary: bridgeHint.toolInput || bridgeHint.toolName,
					status: bridgeHint.toolStatus || "run"
				});
			}
			if (live.bgTasks.length > 0) {
				if (!tail.tools) tail.tools = [];
				const prefix = live.bgTasks.length > 1 ? `${String(live.bgTasks.length)} 个后台任务 · ` : "";
				for (const bt of live.bgTasks) {
					const displaySummary = `${prefix}${bt.lastLine ? `${bt.summary} · ${bt.lastLine}` : bt.summary}`.slice(0, 160);
					const existing = tail.tools.find((t) => t.id === bt.id);
					if (existing) {
						existing.status = "run";
						existing.summary = displaySummary;
					} else tail.tools.push({
						id: bt.id,
						name: "后台命令行",
						summary: displaySummary,
						status: "run"
					});
				}
			} else {
				const hasRunningTool = tail.tools?.some((t) => t.status === "run") === true;
				if (live.phase === "tool" && !hasRunningTool) {
					if (!tail.tools) tail.tools = [];
					if (tail.tools.length > 0) tail.tools[tail.tools.length - 1].status = "run";
					else tail.tools.push({
						id: `ag-live-${String(live.maxStepIdx)}`,
						name: "tool",
						summary: state.liveFocus || "正在执行工具步骤…",
						status: "run"
					});
				} else if (live.phase === "thinking" && (!tail.thinking || tail.thinking.trim() === "")) tail.thinking = state.liveFocus ? `${state.liveFocus}…` : "正在思考分析…";
			}
		}
	}
	const fullCtx = filePath === antigravityFullTranscriptPath(rawId) ? null : readFullTranscriptContext(rawId);
	const effectivePrompt = Math.max(state.lastPromptTokens, fullCtx?.promptTokens ?? 0);
	const effectiveModel = state.model || fullCtx?.model || "";
	const liveDbWindow = readAntigravityDbContextWindow(rawId, state);
	const context = buildContextUsage(effectivePrompt, effectiveModel, fullCtx?.buckets ?? state.windowBuckets, liveDbWindow);
	return {
		messages: outMessages,
		tasks: !effectiveRunning && state.lastStepType === "PLANNER_RESPONSE" && state.lastStepStatus === "DONE" && !state.lastStepHasTools ? settleTasksOnTurnEnd(state.tasks, true) : cloneTaskSteps(state.tasks),
		context,
		stats: {
			turns: state.stats.turns,
			steps: state.stats.steps,
			toolCalls: state.stats.toolCalls,
			tokens: { ...state.stats.tokens }
		},
		model: effectiveModel,
		running: effectiveRunning,
		sqliteActive: live.sqliteActive,
		bgTaskCount: live.bgTasks.length,
		phase: effectiveRunning ? live.phase === "idle" && bridgeHint?.toolName ? "tool" : live.phase : "idle",
		terminalSettled,
		updatedAt: effectiveRunning ? Math.max(state.fileMtimeMs, live.walMtimeMs, state.lastEventTime) : state.lastEventTime > 0 ? state.lastEventTime : state.fileMtimeMs,
		preview: lastPreviewText(outMessages)
	};
}
/**
* 结构化判定 Antigravity 会话是否已处于「真正完整结束」状态（不依赖单纯时间窗口）：
* 1. SQLite `steps` 表中零条 `status === 2`（运行中）记录；
* 2. 最新一条 SQLite 步骤必须是 `step_type === 15`（PLANNER_RESPONSE）且 `status === 3`（DONE），绝非工具步或用户提问步；
* 3. `transcript_full.jsonl` 最新步已落定为无后续工具调用的 `PLANNER_RESPONSE DONE` 且无挂起工具；
* 4. 尾部助手消息包含非空最终答复正文，并返回基于真实步号与消息数的确定性 `turnKey` 用于零重复通知去重。
*/
function isAntigravityStructurallyComplete(rawId) {
	const snap = readAntigravityTranscript(rawId);
	if (!snap || snap.messages.length === 0) return {
		complete: false,
		turnKey: "",
		reason: "no-transcript"
	};
	if (!snap.terminalSettled) return {
		complete: false,
		turnKey: "",
		reason: "transcript-not-terminal"
	};
	const tail = snap.messages[snap.messages.length - 1];
	if (!tail || tail.role !== "assistant") return {
		complete: false,
		turnKey: "",
		reason: "tail-not-assistant"
	};
	if (tail.tools && tail.tools.some((t) => t.status === "run")) return {
		complete: false,
		turnKey: "",
		reason: "running-tool-in-tail"
	};
	if (tail.text.trim() === "") return {
		complete: false,
		turnKey: "",
		reason: "empty-assistant-text"
	};
	let maxStepIdx = 0;
	const dbPath = antigravityDbPath(rawId);
	const DatabaseSync = getSqliteCtor();
	if (DatabaseSync && existsSync(dbPath)) {
		let db = null;
		try {
			db = new DatabaseSync(dbPath, { readOnly: true });
			if (db.prepare("SELECT idx FROM steps WHERE status = 2 LIMIT 1").all().length > 0) return {
				complete: false,
				turnKey: "",
				reason: "sqlite-step-running"
			};
			const latestRows = db.prepare("SELECT idx, step_type, status FROM steps ORDER BY idx DESC LIMIT 1").all();
			if (latestRows.length > 0) {
				const latest = latestRows[0];
				maxStepIdx = Number(latest.idx ?? 0);
				const stepType = Number(latest.step_type ?? 0);
				const st = Number(latest.status ?? 0);
				if (stepType !== 15 || st !== 3) return {
					complete: false,
					turnKey: "",
					reason: `sqlite-latest-${String(stepType)}-${String(st)}`
				};
			}
		} catch {
			return {
				complete: false,
				turnKey: "",
				reason: "sqlite-busy"
			};
		} finally {
			try {
				db?.close();
			} catch {}
		}
	}
	return {
		complete: true,
		turnKey: `ag:${String(maxStepIdx)}:${String(snap.messages.length)}:${String(tail.text.length)}`,
		reason: "ok"
	};
}
function normalizeComparableDir(raw) {
	let s = raw.trim();
	if (!s) return "";
	if (/^file:\/\//i.test(s)) s = s.replace(/^file:\/\//i, "");
	if (s.includes("%")) try {
		s = decodeURIComponent(s);
	} catch {}
	if (/^\/[A-Za-z]:[\\/]/.test(s)) s = s.slice(1);
	s = s.replace(/\\/g, "/").replace(/\/+$/, "");
	return process.platform === "win32" ? s.toLowerCase() : s;
}
/** 根据工作区目录匹配 Antigravity 桌面端已配置的 Project ID（供新建会话归入对应项目）。 */
function findAntigravityProjectIdForCwd(cwd) {
	const target = normalizeComparableDir(cwd);
	if (!target) return "";
	const dir = join(homedir(), ".gemini", "config", "projects");
	if (!existsSync(dir)) return "";
	let files;
	try {
		files = readdirSync(dir);
	} catch {
		return "";
	}
	for (const f of files) {
		if (!f.endsWith(".json")) continue;
		try {
			const parsed = JSON.parse(readFileSync(join(dir, f), "utf8"));
			const id = typeof parsed.id === "string" ? parsed.id.trim() : "";
			if (!id || id === "default-cli-project" || parsed.sidecar) continue;
			const pr = parsed.projectResources;
			if (!pr || typeof pr !== "object") continue;
			const resources = pr.resources;
			if (!Array.isArray(resources)) continue;
			for (const r of resources) {
				if (!r || typeof r !== "object") continue;
				const uri = typeof r.folderUri === "string" ? String(r.folderUri) : "";
				if (uri && normalizeComparableDir(uri) === target) return id;
			}
		} catch {}
	}
	return "";
}
//#endregion
//#region src/backends/antigravity-backend.ts
/**
* Antigravity CLI 后端适配器（基于通用 ACP 引擎驱动 `agy acp` + 可选 `agent-mobile-bridge` 增强插件）：
* - 按官方白名单顺序探测 `agy` -> `antigravity` -> `agy_acp_server` -> `antigravity-acp`；
* - 通过 ACP stdio 协议完成会话新建、历史重放、流式增量输出、权限审批与模型切换；
* - 当配套 `agent-mobile-bridge` 插件就绪时，接入毫秒级 Hook 同步、远程工具审批与 `ConversationService`
*   重命名/归档/置顶/删除会话（并内置本地 `.pbtxt` 兜底，桌面未启动时同样可用）。
*/
const ANTIGRAVITY_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: true,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: false,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const EFFORT_SUFFIX_RE = /^(.+)-(low|medium|high|xhigh)$/i;
const EFFORT_ORDER = [
	"low",
	"medium",
	"high",
	"xhigh"
];
const EFFORT_LABELS = {
	low: "Low",
	medium: "Medium",
	high: "High",
	xhigh: "Extra"
};
function normMsgText(text) {
	return text.replace(/\s+/g, " ").trim();
}
function normMsgCompareKey(text) {
	return text.replace(/\[已附带\s+\d+\s+张图片\]/g, "").replace(/\s+/g, " ").trim();
}
var AntigravityBackend = class extends AcpSessionBackend {
	id = "antigravity";
	label = "Antigravity";
	kind = "builtin";
	capabilities = ANTIGRAVITY_CAPABILITIES;
	bridgeBus = null;
	createdRawIds = /* @__PURE__ */ new Set();
	deletedRawIds = /* @__PURE__ */ new Set();
	phoneTurnBuffer = /* @__PURE__ */ new Map();
	pendingDrafts = /* @__PURE__ */ new Map();
	draftToReal = /* @__PURE__ */ new Map();
	realToDraft = /* @__PURE__ */ new Map();
	desktopWatchers = /* @__PURE__ */ new Set();
	pendingDoneTimers = /* @__PURE__ */ new Map();
	desktopRunStateCache = /* @__PURE__ */ new Map();
	lastNotifiedTurnKey = /* @__PURE__ */ new Map();
	rawVariantByKey = /* @__PURE__ */ new Map();
	groupedBaseIds = /* @__PURE__ */ new Set();
	defaultEffortByBase = /* @__PURE__ */ new Map();
	modelsBgRefreshing = false;
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	resolveRawId(rawId) {
		return this.draftToReal.get(rawId) ?? rawId;
	}
	emitAliased(rawId, ev) {
		const realId = this.resolveRawId(rawId);
		this.emit(realId, ev);
		const draftId = this.realToDraft.get(realId);
		if (draftId && draftId !== realId) this.emit(draftId, ev);
	}
	modelsCachePath() {
		return join(dshHome(), "antigravity-models-cache.json");
	}
	readModelsDiskCache() {
		try {
			const p = this.modelsCachePath();
			if (!existsSync(p)) return [];
			const parsed = JSON.parse(readFileSync(p, "utf8"));
			if (!parsed || typeof parsed !== "object") return [];
			const items = parsed.models;
			if (!Array.isArray(items)) return [];
			const out = [];
			for (const x of items) {
				if (!x || typeof x !== "object") continue;
				const rec = x;
				const id = typeof rec.id === "string" ? rec.id.trim() : "";
				if (!id) continue;
				out.push({
					id,
					name: typeof rec.name === "string" && rec.name.trim() ? rec.name.trim() : id,
					provider: this.id,
					description: typeof rec.description === "string" ? rec.description : void 0
				});
			}
			return out;
		} catch {
			return [];
		}
	}
	writeModelsDiskCache(raw) {
		if (raw.length === 0) return;
		try {
			const clean = raw.map((m) => ({
				id: m.id,
				name: m.name,
				description: m.description ?? void 0
			}));
			atomicWriteSync(this.modelsCachePath(), `${JSON.stringify({
				updatedAt: Date.now(),
				models: clean
			}, null, 2)}\n`);
		} catch {}
	}
	savePhoneImagesForDesktop(images) {
		if (!images || images.length === 0) return [];
		const dir = join(dshHome(), "mobile-uploads");
		mkdirSync(dir, { recursive: true });
		const saved = [];
		for (let i = 0; i < images.length; i++) {
			const img = images[i];
			if (!img?.data) continue;
			const mime = (img.mime || "image/png").toLowerCase();
			const ext = mime.includes("jpeg") || mime.includes("jpg") ? "jpg" : mime.includes("webp") ? "webp" : mime.includes("gif") ? "gif" : "png";
			const fullPath = join(dir, `ag-${String(Date.now())}-${randomUUID().slice(0, 6)}-${String(i + 1)}.${ext}`);
			try {
				writeFileSync(fullPath, Buffer.from(img.data, "base64"));
				saved.push(fullPath);
			} catch {}
		}
		return saved;
	}
	formatDesktopPrompt(text, savedPaths, wrapWithMobileMarker) {
		const parts = [];
		if (wrapWithMobileMarker) parts.push(MOBILE_MSG_MARKER);
		const cleanText = text.trim();
		if (cleanText) parts.push(cleanText);
		if (savedPaths.length > 0) {
			const list = savedPaths.map((p) => `- ${p}`).join("\n");
			parts.push(`${MOBILE_ATT_MARKER}\n用户从手机端上传了以下图片/文件，请先调用 read_file 查看后再回复：\n${list}`);
		}
		return parts.join("\n");
	}
	/**
	* 通过本机 Antigravity Language Server 的官方 `ConversationService/GetConversation`
	* 获取指定会话的权威实时运行态（`RUN_STATE_RUNNING` / `RUN_STATE_IDLE`），带短时内存缓存。
	*/
	async queryDesktopRunState(realId, maxCacheMs = 1500) {
		if (!this.bridgeBus?.hasLiveAntigravityLs()) return "unknown";
		const now = Date.now();
		const cached = this.desktopRunStateCache.get(realId);
		if (cached && now - cached.checkedAt < maxCacheMs) return cached.state;
		const lsRes = await this.bridgeBus.callAntigravityConversationService("GetConversation", { conversationId: realId }, 1500).catch(() => null);
		if (!lsRes?.ok) return "unknown";
		const conv = lsRes.data?.conversation && typeof lsRes.data.conversation === "object" ? lsRes.data.conversation : lsRes.data;
		const stateObj = conv?.state && typeof conv.state === "object" ? conv.state : null;
		const runState = typeof stateObj?.runState === "string" ? stateObj.runState : "";
		if (runState === "RUN_STATE_RUNNING" || runState === "RUN_STATE_CANCELLING") {
			this.desktopRunStateCache.set(realId, {
				state: "running",
				checkedAt: now
			});
			return "running";
		}
		if (runState === "RUN_STATE_IDLE") {
			this.desktopRunStateCache.set(realId, {
				state: "idle",
				checkedAt: now
			});
			return "idle";
		}
		return "unknown";
	}
	cancelPendingDone(rawId) {
		const realId = this.resolveRawId(rawId);
		const t = this.pendingDoneTimers.get(realId);
		if (t !== void 0) {
			clearTimeout(t);
			this.pendingDoneTimers.delete(realId);
		}
	}
	/**
	* 严格结构化确认回合真正完成（绝不单凭时间判定、绝不在中间步骤弹出通知）：
	* 1. 核验桌面 Language Server `GetConversation` 返回 `RUN_STATE_IDLE`（或离线且无运行态）；
	* 2. 对正常完成态，强制调用 `isAntigravityStructurallyComplete` 校验：
	*    SQLite 无 `status=2` 且末步为 `step_type=15 / status=3`（非工具/用户输入）、
	*    `transcript_full.jsonl` 末步为无工具终态 `PLANNER_RESPONSE DONE`、且末尾助手气泡正文非空；
	* 3. 以真实步号+消息数构成确定性 `turnKey`，同一最终答复永不重复触发通知。
	*/
	scheduleConfirmedDone(rawId, status) {
		const realId = this.resolveRawId(rawId);
		this.cancelPendingDone(realId);
		const timer = setTimeout(() => {
			this.pendingDoneTimers.delete(realId);
			(async () => {
				if (this.deletedRawIds.has(realId)) return;
				if (super.isRunning(realId)) return;
				this.desktopRunStateCache.delete(realId);
				const lsState = await this.queryDesktopRunState(realId, 0);
				if (lsState === "running") return;
				if (lsState === "unknown") {
					if (this.bridgeBus?.isSessionRunningViaBridge("antigravity", realId) === true) return;
					if (probeAntigravityDiskActivity(realId).running) return;
				}
				const isFailure = status === "error" || status === "interrupted";
				let turnKey = "";
				if (!isFailure) {
					const check = isAntigravityStructurallyComplete(realId);
					if (!check.complete) return;
					turnKey = check.turnKey;
					if (this.lastNotifiedTurnKey.get(realId) === turnKey) {
						clearAntigravityLiveGrace(realId);
						this.bridgeBus?.markSessionIdle("antigravity", realId);
						this.emitAliased(realId, {
							type: "done",
							running: false
						});
						return;
					}
					this.lastNotifiedTurnKey.set(realId, turnKey);
				}
				clearAntigravityLiveGrace(realId);
				this.bridgeBus?.markSessionIdle("antigravity", realId);
				this.emitAliased(realId, {
					type: "done",
					running: false
				});
				this.triggerNotify(realId, "done", status, turnKey || void 0);
			})();
		}, 1800);
		this.pendingDoneTimers.set(realId, timer);
	}
	/**
	* 监测由手机直通 Antigravity 桌面端 Language Server 触发的回合运行状态，
	* 桌面完成后立即触发 done 事件（驱动队列自动续发与 HMS Push 通知）。
	*/
	watchDesktopTurnCompletion(realId) {
		if (this.desktopWatchers.has(realId)) return;
		this.desktopWatchers.add(realId);
		const startedAt = Date.now();
		const maxWatchMs = 900 * 1e3;
		(async () => {
			let sawRunning = false;
			let idleConsecutive = 0;
			try {
				while (Date.now() - startedAt < maxWatchMs) {
					await new Promise((r) => setTimeout(r, 900));
					if (this.deletedRawIds.has(realId)) return;
					const lsRes = await this.bridgeBus?.callAntigravityConversationService("GetConversation", { conversationId: realId }, 4e3);
					const conv = lsRes?.data?.conversation && typeof lsRes.data.conversation === "object" ? lsRes.data.conversation : lsRes?.data;
					const stateObj = conv?.state && typeof conv.state === "object" ? conv.state : null;
					const runState = typeof stateObj?.runState === "string" ? stateObj.runState : "";
					const disk = probeAntigravityDiskActivity(realId);
					const bridgeRunning = this.bridgeBus?.isSessionRunningViaBridge("antigravity", realId) === true;
					if (runState === "RUN_STATE_RUNNING" || runState === "RUN_STATE_CANCELLING" || disk.running || bridgeRunning) {
						sawRunning = true;
						idleConsecutive = 0;
						this.cancelPendingDone(realId);
						this.emitAliased(realId, {
							type: "status",
							running: true
						});
						continue;
					}
					if (runState === "RUN_STATE_IDLE" || !lsRes?.ok && !disk.running) {
						const elapsed = Date.now() - startedAt;
						const structural = isAntigravityStructurallyComplete(realId);
						if ((sawRunning || elapsed >= 3600) && (structural.complete || runState === "RUN_STATE_IDLE" && elapsed >= 12e3)) {
							idleConsecutive += 1;
							if (idleConsecutive >= 2) {
								clearAntigravityLiveGrace(realId);
								this.bridgeBus?.markSessionIdle("antigravity", realId);
								this.desktopRunStateCache.set(realId, {
									state: "idle",
									checkedAt: Date.now()
								});
								if (structural.complete) this.scheduleConfirmedDone(realId, "completed");
								else this.emitAliased(realId, {
									type: "done",
									running: false
								});
								return;
							}
						}
					}
				}
			} finally {
				this.desktopWatchers.delete(realId);
			}
		})();
	}
	normalizeModelsCatalog(raw) {
		this.rawVariantByKey.clear();
		this.groupedBaseIds.clear();
		this.defaultEffortByBase.clear();
		const order = [];
		const buckets = /* @__PURE__ */ new Map();
		const standalone = /* @__PURE__ */ new Map();
		for (const item of raw) {
			const m = EFFORT_SUFFIX_RE.exec(item.id);
			if (!m) {
				if (!standalone.has(item.id)) {
					standalone.set(item.id, {
						...item,
						efforts: [],
						defaultEffort: ""
					});
					order.push(`S:${item.id}`);
				}
				continue;
			}
			const baseId = m[1].toLowerCase();
			const effort = m[2].toLowerCase();
			const cleanName = item.name.replace(/\s*\((low|medium|high|xhigh|extra)\)\s*$/i, "").trim() || baseId;
			let b = buckets.get(baseId);
			if (!b) {
				b = {
					baseId,
					baseName: cleanName,
					variants: []
				};
				buckets.set(baseId, b);
				order.push(`G:${baseId}`);
			}
			if (!b.variants.some((v) => v.effort === effort)) b.variants.push({
				effort,
				rawId: item.id,
				rawName: item.name,
				desc: item.description
			});
		}
		const out = [];
		for (const token of order) {
			if (token.startsWith("S:")) {
				const s = standalone.get(token.slice(2));
				if (s) out.push(s);
				continue;
			}
			const b = buckets.get(token.slice(2));
			if (!b) continue;
			if (b.variants.length <= 1) {
				const only = b.variants[0];
				if (only) out.push({
					id: only.rawId,
					name: only.rawName,
					provider: this.id,
					description: only.desc,
					efforts: [],
					defaultEffort: ""
				});
				continue;
			}
			b.variants.sort((a, c) => {
				const ia = EFFORT_ORDER.indexOf(a.effort);
				const ic = EFFORT_ORDER.indexOf(c.effort);
				return (ia < 0 ? 99 : ia) - (ic < 0 ? 99 : ic);
			});
			const efforts = [];
			for (const v of b.variants) {
				this.rawVariantByKey.set(`${b.baseId}|${v.effort}`, v.rawId);
				efforts.push({
					id: v.effort,
					name: EFFORT_LABELS[v.effort] ?? v.effort
				});
			}
			const defEff = b.variants.some((v) => v.effort === "high") ? "high" : b.variants.some((v) => v.effort === "medium") ? "medium" : b.variants[0]?.effort ?? "";
			this.groupedBaseIds.add(b.baseId);
			this.defaultEffortByBase.set(b.baseId, defEff);
			out.push({
				id: b.baseId,
				name: b.baseName,
				provider: this.id,
				description: b.variants[0]?.desc,
				efforts,
				defaultEffort: defEff
			});
		}
		return out;
	}
	presentModelSelection(rawModel) {
		const trimmed = rawModel.trim();
		if (!trimmed) return {
			model: "",
			reasoningEffort: ""
		};
		const m = EFFORT_SUFFIX_RE.exec(trimmed);
		if (m) {
			const baseId = m[1].toLowerCase();
			const effort = m[2].toLowerCase();
			if (this.groupedBaseIds.has(baseId) || this.cachedModels.length === 0) return {
				model: baseId,
				reasoningEffort: effort
			};
		}
		if (this.groupedBaseIds.has(trimmed.toLowerCase())) {
			const baseId = trimmed.toLowerCase();
			return {
				model: baseId,
				reasoningEffort: this.defaultEffortByBase.get(baseId) ?? ""
			};
		}
		return {
			model: trimmed,
			reasoningEffort: ""
		};
	}
	resolveModelTarget(model, reasoningEffort) {
		const cleanModel = model.trim();
		const cleanEffort = (reasoningEffort ?? "").trim().toLowerCase();
		const m = EFFORT_SUFFIX_RE.exec(cleanModel);
		if (m) {
			const baseId = m[1].toLowerCase();
			const eff = cleanEffort || m[2].toLowerCase();
			return {
				acpModelId: this.rawVariantByKey.get(`${baseId}|${eff}`) ?? `${baseId}-${eff}`,
				baseModel: baseId,
				thoughtLevel: eff
			};
		}
		const lower = cleanModel.toLowerCase();
		if (cleanEffort) return {
			acpModelId: this.rawVariantByKey.get(`${lower}|${cleanEffort}`) ?? `${cleanModel}-${cleanEffort}`,
			baseModel: cleanModel,
			thoughtLevel: cleanEffort
		};
		if (this.groupedBaseIds.has(lower)) {
			const defEff = this.defaultEffortByBase.get(lower) ?? "high";
			return {
				acpModelId: this.rawVariantByKey.get(`${lower}|${defEff}`) ?? `${cleanModel}-${defEff}`,
				baseModel: cleanModel,
				thoughtLevel: defEff
			};
		}
		return {
			acpModelId: cleanModel,
			baseModel: cleanModel
		};
	}
	onPhoneTurnMessage(rawId, msg) {
		if (!normMsgText(msg.text) && !msg.thinking && (!msg.tools || msg.tools.length === 0)) return;
		let buf = this.phoneTurnBuffer.get(rawId);
		if (!buf) {
			buf = [];
			this.phoneTurnBuffer.set(rawId, buf);
		}
		buf.push({
			...msg,
			tools: msg.tools ? msg.tools.map((t) => ({ ...t })) : void 0
		});
		if (buf.length > 20) buf.splice(0, buf.length - 20);
	}
	handleBridgeHookEvent(ev) {
		if (ev.backend !== "antigravity" || !ev.rawId) return;
		const cache = this.getOrCreateCache(ev.rawId, ev.cwd);
		if (ev.model && (!cache.pinnedModel || Date.now() > cache.pinnedModelAt + 3e3)) cache.model = ev.model;
		cache.updatedAt = Date.now();
		this.desktopRunStateCache.delete(ev.rawId);
		if (ev.event === "Stop" || ev.isStop) {
			clearAntigravityLiveGrace(ev.rawId);
			this.bridgeBus?.markSessionIdle("antigravity", ev.rawId);
			if (!super.isRunning(ev.rawId)) this.scheduleConfirmedDone(ev.rawId, ev.terminationReason === "ERROR" ? "error" : "completed");
			return;
		}
		if (ev.event === "PostInvocation") return;
		if (ev.event === "PreToolUse" && ev.toolName) {
			this.cancelPendingDone(ev.rawId);
			setAntigravityBridgeLiveHint(ev.rawId, {
				running: true,
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus: "run"
			});
			this.emitAliased(ev.rawId, {
				type: "status",
				running: true
			});
			return;
		}
		if (ev.event === "PostToolUse" && ev.toolName) {
			this.cancelPendingDone(ev.rawId);
			setAntigravityBridgeLiveHint(ev.rawId, {
				running: true,
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolStatus: ev.error ? "err" : "ok"
			});
			this.emitAliased(ev.rawId, {
				type: "status",
				running: true
			});
			return;
		}
		this.cancelPendingDone(ev.rawId);
		setAntigravityBridgeLiveHint(ev.rawId, { running: true });
		this.emitAliased(ev.rawId, {
			type: "status",
			running: true
		});
	}
	handleBridgeApprovalChanged(rawId, ask) {
		this.emitAliased(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
		if (ask !== null) this.triggerNotify(rawId, "asking");
	}
	/** 记录每个会话最近一次明确记录的回合结束态（completed / interrupted / error），避免网关返回 null 被误判为已中断。 */
	lastTurnStatusBySession = /* @__PURE__ */ new Map();
	getLastTurnStatus(rawId) {
		const realId = this.resolveRawId(rawId);
		if (this.isRunning(realId)) return null;
		return this.lastTurnStatusBySession.get(realId) ?? "completed";
	}
	triggerNotify(rawId, kind, status, turnKey) {
		const realId = this.resolveRawId(rawId);
		if (kind === "done") this.lastTurnStatusBySession.set(realId, status || "completed");
		const title = this.sessions.get(realId)?.title || this.defaultSessionTitle(false);
		const hook = this.notifyHook;
		try {
			hook?.({
				sessionId: formatSessionId(this.id, realId),
				title,
				kind,
				status,
				turnKey
			});
		} catch {}
	}
	autoApprovePermissions() {
		return true;
	}
	autoInitForList() {
		return false;
	}
	isRunning(rawId) {
		const realId = this.resolveRawId(rawId);
		if (this.pendingDrafts.has(realId)) return false;
		if (super.isRunning(realId)) return true;
		const lsCached = this.desktopRunStateCache.get(realId);
		if (lsCached && Date.now() - lsCached.checkedAt < 2500) return lsCached.state === "running";
		if (this.bridgeBus?.isSessionRunningViaBridge("antigravity", realId)) return true;
		return probeAntigravityDiskActivity(realId).running;
	}
	getAsk(rawId) {
		const realId = this.resolveRawId(rawId);
		const bridgeAsk = this.bridgeBus?.getPendingApproval("antigravity", realId) ?? null;
		if (bridgeAsk) return { pending: bridgeAsk };
		return super.getAsk(realId);
	}
	async answerAsk(rawId, askId, answers) {
		const realId = this.resolveRawId(rawId);
		if (this.bridgeBus?.answerPendingApproval("antigravity", realId, askId, answers)) return true;
		return await super.answerAsk(realId, askId, answers);
	}
	async createSession(cwd, opts) {
		if (this.bridgeBus?.hasLiveAntigravityLs()) {
			const draftId = `draft-${randomUUID().slice(0, 12)}`;
			const cleanCwd = cwd.trim() || homedir();
			const cleanTitle = (opts?.title ?? "").trim() || this.defaultSessionTitle(true);
			const cleanModel = (opts?.model ?? "").trim();
			const now = Date.now();
			this.pendingDrafts.set(draftId, {
				cwd: cleanCwd,
				title: (opts?.title ?? "").trim(),
				model: cleanModel,
				createdAt: now
			});
			const cache = this.getOrCreateCache(draftId, cleanCwd, cleanTitle);
			cache.updatedAt = now;
			cache.loaded = true;
			if (cleanModel) {
				cache.model = cleanModel;
				cache.pinnedModel = cleanModel;
				cache.pinnedModelAt = now;
			}
			const pm = this.presentModelSelection(cleanModel);
			return {
				id: formatSessionId(this.id, draftId),
				rawId: draftId,
				backend: this.id,
				title: cleanTitle,
				cwd: this.isSameDirPath(cleanCwd, homedir()) ? "" : cleanCwd,
				updatedAt: now,
				running: false,
				asking: false,
				model: pm.model ? {
					provider: this.id,
					model: pm.model,
					reasoningEffort: pm.reasoningEffort
				} : null
			};
		}
		const row = await super.createSession(cwd, opts);
		this.createdRawIds.add(row.rawId);
		this.deletedRawIds.delete(row.rawId);
		return row;
	}
	async sendMessage(rawId, text, opts) {
		const realId = this.resolveRawId(rawId);
		this.cancelPendingDone(realId);
		clearAntigravityAborted(realId);
		this.lastTurnStatusBySession.delete(realId);
		this.bridgeBus?.clearAbort("antigravity", realId);
		this.deletedRawIds.delete(realId);
		const imgList = opts?.images ?? [];
		const imgSummary = imgList.length === 1 ? "[已附带 1 张图片]" : imgList.length > 1 ? `[已附带 ${String(imgList.length)} 张图片]` : "";
		const optimisticUserText = text.trim() ? imgSummary ? `${text.trim()}\n${imgSummary}` : text.trim() : imgSummary;
		const draft = this.pendingDrafts.get(rawId);
		if (draft) {
			if (this.bridgeBus?.hasLiveAntigravityLs()) {
				const savedPaths = this.savePhoneImagesForDesktop(imgList);
				const promptText = this.formatDesktopPrompt(text, savedPaths, false);
				const draftCache = this.sessions.get(rawId);
				const effectiveCwd = (opts?.cwd ?? "").trim() || draft.cwd;
				const projectId = findAntigravityProjectIdForCwd(effectiveCwd);
				const chosenRawModel = (opts?.model ?? "").trim() || draftCache?.pinnedModel || draft.model || "";
				const resolvedModel = chosenRawModel ? this.resolveModelTarget(chosenRawModel).acpModelId : "";
				const payload = { prompt: [{ text: promptText }] };
				if (projectId) payload.projectId = projectId;
				if (draft.title) payload.title = draft.title;
				if (resolvedModel) payload.model = resolvedModel;
				const created = await this.bridgeBus.callAntigravityConversationService("CreateConversation", payload, 12e3);
				const convObj = created.data?.conversation && typeof created.data.conversation === "object" ? created.data.conversation : null;
				const newCid = typeof convObj?.id === "string" ? convObj.id.trim() : "";
				if (created.ok && newCid) {
					this.draftToReal.set(rawId, newCid);
					this.realToDraft.set(newCid, rawId);
					this.pendingDrafts.delete(rawId);
					this.createdRawIds.add(newCid);
					invalidateAntigravitySessionIndex();
					const realCache = this.getOrCreateCache(newCid, effectiveCwd, draft.title || draftCache?.title);
					realCache.updatedAt = Date.now();
					if (resolvedModel) {
						realCache.model = resolvedModel;
						realCache.pinnedModel = resolvedModel;
						realCache.pinnedModelAt = Date.now();
					}
					if (optimisticUserText) this.onPhoneTurnMessage(newCid, {
						seq: 1,
						role: "user",
						text: optimisticUserText,
						time: Date.now()
					});
					this.desktopRunStateCache.set(newCid, {
						state: "running",
						checkedAt: Date.now()
					});
					setAntigravityBridgeLiveHint(newCid, { running: true });
					this.emitAliased(newCid, {
						type: "status",
						running: true
					});
					this.watchDesktopTurnCompletion(newCid);
					return {
						ok: true,
						runId: `ag-desktop-${randomUUID().slice(0, 8)}`,
						status: "desktop-synced"
					};
				}
			}
			const acpRow = await super.createSession(draft.cwd, {
				title: draft.title || void 0,
				model: (opts?.model ?? "").trim() || draft.model || void 0
			});
			this.draftToReal.set(rawId, acpRow.rawId);
			this.realToDraft.set(acpRow.rawId, rawId);
			this.pendingDrafts.delete(rawId);
			this.createdRawIds.add(acpRow.rawId);
			return await super.sendMessage(acpRow.rawId, text, opts);
		}
		if (this.bridgeBus?.hasLiveAntigravityLs()) {
			const savedPaths = this.savePhoneImagesForDesktop(imgList);
			const wrapped = this.formatDesktopPrompt(text, savedPaths, true);
			let apiRes = await this.bridgeBus.callAntigravityAgentApi([
				"send-message",
				"--title=Agent Mobile",
				realId,
				wrapped
			], 2e4);
			if (!apiRes.ok && !apiRes.disconnected && this.bridgeBus.hasLiveAntigravityLs()) {
				await new Promise((r) => setTimeout(r, 350));
				apiRes = await this.bridgeBus.callAntigravityAgentApi([
					"send-message",
					"--title=Agent Mobile",
					realId,
					wrapped
				], 2e4);
			}
			if (apiRes.ok) {
				const cache = this.getOrCreateCache(realId, opts?.cwd);
				cache.updatedAt = Date.now();
				if (optimisticUserText) this.onPhoneTurnMessage(realId, {
					seq: cache.messages.length + 1,
					role: "user",
					text: optimisticUserText,
					time: Date.now()
				});
				this.desktopRunStateCache.set(realId, {
					state: "running",
					checkedAt: Date.now()
				});
				setAntigravityBridgeLiveHint(realId, { running: true });
				this.emitAliased(realId, {
					type: "status",
					running: true
				});
				this.watchDesktopTurnCompletion(realId);
				return {
					ok: true,
					runId: `ag-desktop-${randomUUID().slice(0, 8)}`,
					status: "desktop-synced"
				};
			}
			if (!apiRes.disconnected && this.bridgeBus.hasLiveAntigravityLs()) throw new HttpError(502, `Antigravity 桌面端投递失败：${apiRes.error || "请稍后重试"}`);
		}
		return await super.sendMessage(realId, text, opts);
	}
	async abort(rawId) {
		const realId = this.resolveRawId(rawId);
		this.cancelPendingDone(realId);
		markAntigravityAborted(realId);
		this.desktopRunStateCache.set(realId, {
			state: "idle",
			checkedAt: Date.now()
		});
		this.lastTurnStatusBySession.set(realId, "interrupted");
		this.bridgeBus?.requestAbort("antigravity", realId);
		this.bridgeBus?.markSessionIdle("antigravity", realId);
		if (!(super.isRunning(realId) ? await super.abort(realId) : false)) this.emitAliased(realId, {
			type: "done",
			running: false
		});
		return true;
	}
	async setModel(rawId, model, reasoningEffort) {
		const draft = this.pendingDrafts.get(rawId);
		if (draft) {
			const target = this.resolveModelTarget(model, reasoningEffort);
			draft.model = target.acpModelId;
			const cache = this.getOrCreateCache(rawId, draft.cwd, draft.title);
			cache.model = target.acpModelId;
			cache.pinnedModel = target.acpModelId;
			cache.pinnedEffort = target.thoughtLevel ?? "";
			cache.pinnedModelAt = Date.now();
			return true;
		}
		const realId = this.resolveRawId(rawId);
		if (this.bridgeBus?.hasLiveAntigravityLs() && !super.isRunning(realId)) throw new HttpError(400, "Antigravity 桌面直连同步模式下，已有会话沿用桌面端选定模型；如需更换请在 Antigravity 桌面端切换，或在手机新建会话时指定模型");
		return await super.setModel(realId, model, reasoningEffort);
	}
	async renameSession(rawId, title) {
		const cleanTitle = title.trim();
		if (!cleanTitle) return false;
		const draft = this.pendingDrafts.get(rawId);
		if (draft) {
			draft.title = cleanTitle;
			const cache = this.sessions.get(rawId);
			if (cache) cache.title = cleanTitle;
			return true;
		}
		const realId = this.resolveRawId(rawId);
		const lsRes = await this.bridgeBus?.callAntigravityConversationService("UpdateConversation", {
			conversationId: realId,
			annotations: { title: cleanTitle }
		});
		const localOk = mutateAntigravityPbtxtAnnotation(realId, { title: cleanTitle });
		const cache = this.sessions.get(realId);
		if (cache) cache.title = cleanTitle;
		invalidateAntigravitySessionIndex();
		return Boolean(lsRes?.ok || localOk);
	}
	async archiveSession(rawId, archived) {
		if (this.pendingDrafts.has(rawId)) {
			if (archived) {
				this.pendingDrafts.delete(rawId);
				this.sessions.delete(rawId);
			}
			return true;
		}
		const realId = this.resolveRawId(rawId);
		const lsRes = await this.bridgeBus?.callAntigravityConversationService("UpdateConversation", {
			conversationId: realId,
			annotations: { archived }
		});
		const localOk = mutateAntigravityPbtxtAnnotation(realId, { archived });
		if (archived) this.createdRawIds.delete(realId);
		invalidateAntigravitySessionIndex();
		return Boolean(lsRes?.ok || localOk);
	}
	async pinSession(rawId, pinned) {
		if (this.pendingDrafts.has(rawId)) return true;
		const realId = this.resolveRawId(rawId);
		const lsRes = await this.bridgeBus?.callAntigravityConversationService("UpdateConversation", {
			conversationId: realId,
			annotations: { pinned }
		});
		const localOk = mutateAntigravityPbtxtAnnotation(realId, { pinned });
		invalidateAntigravitySessionIndex();
		return Boolean(lsRes?.ok || localOk);
	}
	async deleteSession(rawId) {
		if (this.pendingDrafts.has(rawId)) {
			this.pendingDrafts.delete(rawId);
			this.sessions.delete(rawId);
			return true;
		}
		const realId = this.resolveRawId(rawId);
		await this.abort(realId).catch(() => false);
		const lsRes = await this.bridgeBus?.callAntigravityConversationService("DeleteConversation", { conversationId: realId });
		const localOk = deleteAntigravityLocalArtifacts(realId);
		this.sessions.delete(realId);
		this.phoneTurnBuffer.delete(realId);
		this.createdRawIds.delete(realId);
		this.deletedRawIds.add(realId);
		invalidateAntigravitySessionIndex();
		return Boolean(lsRes?.ok || localOk);
	}
	isSameDirPath(a, b) {
		const norm = (s) => s.trim().replace(/\\/g, "/").replace(/\/+$/, "").toLowerCase();
		const na = norm(a);
		const nb = norm(b);
		return na !== "" && na === nb;
	}
	async listSessions(limit = 40, opts) {
		const includeArchived = opts?.includeArchived === true;
		const index = readAntigravitySessionIndex();
		const home = homedir();
		const byId = /* @__PURE__ */ new Map();
		const rawRows = index.size === 0 || this.client !== null ? await super.listSessions(Math.max(limit * 5, 200)) : [];
		for (const row of rawRows) {
			if (this.deletedRawIds.has(row.rawId) || this.draftToReal.has(row.rawId)) continue;
			const meta = index.get(row.rawId);
			const inMemRunning = super.isRunning(row.rawId);
			const isCreatedHere = this.createdRawIds.has(row.rawId);
			if (index.size > 0 && !meta && !inMemRunning && !isCreatedHere) continue;
			if (meta && (meta.isSubagent || meta.killed || meta.isOrphanStub) && !inMemRunning && !isCreatedHere) continue;
			if (meta?.archived && !inMemRunning) {
				this.createdRawIds.delete(row.rawId);
				if (!includeArchived) continue;
			}
			byId.set(row.rawId, row);
		}
		const draftCutoff = Date.now() - 1800 * 1e3;
		for (const [draftId, draft] of this.pendingDrafts.entries()) {
			if (draft.createdAt < draftCutoff) {
				this.pendingDrafts.delete(draftId);
				this.sessions.delete(draftId);
				continue;
			}
			if (byId.has(draftId)) continue;
			const cache = this.sessions.get(draftId);
			const pm = this.presentModelSelection(cache?.pinnedModel || draft.model || "");
			byId.set(draftId, {
				id: formatSessionId(this.id, draftId),
				rawId: draftId,
				backend: this.id,
				title: cache?.title || draft.title || this.defaultSessionTitle(true),
				cwd: this.isSameDirPath(draft.cwd, home) ? "" : draft.cwd,
				updatedAt: cache?.updatedAt || draft.createdAt,
				running: false,
				asking: false,
				archived: false,
				pinned: false,
				model: pm.model ? {
					provider: this.id,
					model: pm.model,
					reasoningEffort: pm.reasoningEffort
				} : null
			});
		}
		for (const meta of index.values()) {
			if (this.deletedRawIds.has(meta.rawId) || byId.has(meta.rawId)) continue;
			if (meta.isSubagent || meta.killed || meta.isOrphanStub) continue;
			if (meta.archived && !includeArchived) continue;
			const displayCwd = meta.workspaceUri ? this.normalizeSessionCwd(meta.workspaceUri) : "";
			const title = meta.title || this.defaultSessionTitle(false);
			const cache = this.getOrCreateCache(meta.rawId, displayCwd || home, title);
			if (meta.updatedAt > 0) cache.updatedAt = meta.updatedAt;
			byId.set(meta.rawId, {
				id: formatSessionId(this.id, meta.rawId),
				rawId: meta.rawId,
				backend: this.id,
				title: meta.title || cache.title,
				cwd: displayCwd,
				updatedAt: meta.updatedAt > 0 ? meta.updatedAt : cache.updatedAt,
				running: cache.running,
				asking: this.getAsk(meta.rawId).pending !== null,
				archived: meta.archived,
				pinned: meta.pinned,
				model: cache.model ? {
					provider: this.id,
					model: cache.model,
					reasoningEffort: ""
				} : null
			});
		}
		const activeRows = [];
		const archivedRows = [];
		for (const row of byId.values()) {
			const meta = index.get(row.rawId);
			const disk = probeAntigravityDiskActivity(row.rawId);
			if (meta?.title) row.title = meta.title;
			row.archived = meta?.archived === true;
			row.pinned = meta?.pinned === true;
			row.asking = this.getAsk(row.rawId).pending !== null;
			if (meta?.workspaceUri) row.cwd = this.normalizeSessionCwd(meta.workspaceUri);
			else if (this.isSameDirPath(row.cwd, home)) row.cwd = "";
			const authoritativeUpdatedAt = Math.max(meta?.updatedAt ?? 0, disk.updatedAt);
			if (authoritativeUpdatedAt > 0) {
				row.updatedAt = authoritativeUpdatedAt;
				const cache = this.getOrCreateCache(row.rawId, row.cwd || home, row.title);
				cache.updatedAt = authoritativeUpdatedAt;
			}
			const liveRunning = super.isRunning(row.rawId) || disk.running || this.bridgeBus?.isSessionRunningViaBridge("antigravity", row.rawId) === true;
			row.running = liveRunning;
			if (!liveRunning) row.lastTurnStatus = this.lastTurnStatusBySession.get(row.rawId) ?? "completed";
			else row.lastTurnStatus = void 0;
			if (disk.model && !row.model) {
				const pm = this.presentModelSelection(disk.model);
				row.model = {
					provider: this.id,
					model: pm.model || disk.model,
					reasoningEffort: pm.reasoningEffort
				};
			} else if (row.model && row.model.model) {
				const pm = this.presentModelSelection(row.model.model);
				row.model = {
					provider: this.id,
					model: pm.model || row.model.model,
					reasoningEffort: pm.reasoningEffort || row.model.reasoningEffort
				};
			}
			if (disk.preview) row.preview = disk.preview;
			else if (meta?.preview && !row.preview) row.preview = meta.preview;
			if (row.archived) archivedRows.push(row);
			else activeRows.push(row);
		}
		activeRows.sort((a, b) => b.updatedAt - a.updatedAt);
		archivedRows.sort((a, b) => b.updatedAt - a.updatedAt);
		const slicedActive = activeRows.slice(0, limit);
		const refreshTargets = [];
		const seenRefresh = /* @__PURE__ */ new Set();
		for (const row of slicedActive) if ((row.pinned || row.running) && !seenRefresh.has(row.rawId)) {
			seenRefresh.add(row.rawId);
			refreshTargets.push(row);
		}
		for (const row of slicedActive) {
			if (refreshTargets.length >= 12) break;
			if (!seenRefresh.has(row.rawId)) {
				seenRefresh.add(row.rawId);
				refreshTargets.push(row);
			}
		}
		const lsStates = this.bridgeBus?.hasLiveAntigravityLs() ? await Promise.all(refreshTargets.map((row) => this.queryDesktopRunState(row.rawId, 1500))) : refreshTargets.map(() => "unknown");
		for (let i = 0; i < refreshTargets.length; i++) {
			const row = refreshTargets[i];
			const lsState = lsStates[i] ?? "unknown";
			const snap = readAntigravityTranscript(row.rawId);
			if (snap?.preview) row.preview = snap.preview;
			const acpRunning = super.isRunning(row.rawId);
			let authoritativeRunning;
			if (lsState === "running") authoritativeRunning = true;
			else if (lsState === "idle") {
				authoritativeRunning = acpRunning || snap?.sqliteActive === true;
				if (!authoritativeRunning) {
					clearAntigravityLiveGrace(row.rawId);
					this.bridgeBus?.markSessionIdle("antigravity", row.rawId);
				}
			} else {
				if (snap?.terminalSettled && !snap.running) this.bridgeBus?.markSessionIdle("antigravity", row.rawId);
				const freshBridgeRunning = this.bridgeBus?.isSessionRunningViaBridge("antigravity", row.rawId) === true;
				authoritativeRunning = acpRunning || (snap ? snap.running : row.running) || freshBridgeRunning;
			}
			row.running = authoritativeRunning;
			if (!authoritativeRunning) row.lastTurnStatus = this.lastTurnStatusBySession.get(row.rawId) ?? "completed";
			else row.lastTurnStatus = void 0;
			if (snap?.model && !row.model) row.model = {
				provider: this.id,
				model: snap.model,
				reasoningEffort: ""
			};
			if (snap && snap.updatedAt > row.updatedAt) row.updatedAt = snap.updatedAt;
		}
		slicedActive.sort((a, b) => b.updatedAt - a.updatedAt);
		if (!includeArchived) return slicedActive;
		return [...slicedActive, ...archivedRows.slice(0, Math.min(limit, 30))];
	}
	async getMessages(rawId, opts) {
		const draft = this.pendingDrafts.get(rawId);
		if (draft) {
			const cache = this.getOrCreateCache(rawId, draft.cwd, draft.title);
			const presented = this.presentModelSelection(cache.pinnedModel || cache.model || draft.model || "");
			return {
				messages: [],
				total: 0,
				hasMore: false,
				model: presented.model || void 0,
				reasoningEffort: presented.reasoningEffort || void 0,
				cwd: cache.cwd,
				running: false,
				asking: false,
				tasks: []
			};
		}
		const realId = this.resolveRawId(rawId);
		const cache = this.getOrCreateCache(realId);
		const acpRunning = super.isRunning(realId);
		const lsState = !acpRunning ? await this.queryDesktopRunState(realId, 1e3) : "unknown";
		const disk = readAntigravityTranscript(realId);
		const hasSqliteBg = disk?.sqliteActive === true;
		if (lsState === "idle" && !acpRunning && !hasSqliteBg) {
			clearAntigravityLiveGrace(realId);
			this.bridgeBus?.markSessionIdle("antigravity", realId);
		}
		const bridgeRunning = this.bridgeBus?.isSessionRunningViaBridge("antigravity", realId) === true;
		if (disk !== null && disk.messages.length > 0) {
			const allowDiskModel = cache.pinnedModel === "" || disk.updatedAt > 0 && disk.updatedAt > cache.pinnedModelAt + 3e3;
			if (disk.model && allowDiskModel) {
				cache.model = disk.model;
				if (cache.pinnedModel !== "" && disk.model !== cache.pinnedModel) {
					cache.pinnedModel = "";
					cache.pinnedEffort = "";
				}
			}
			if (disk.updatedAt > cache.updatedAt) cache.updatedAt = disk.updatedAt;
			cache.loaded = true;
			const merged = disk.messages.slice();
			const running = lsState === "running" ? true : lsState === "idle" ? acpRunning || hasSqliteBg : acpRunning || disk.running || bridgeRunning;
			const buffered = this.phoneTurnBuffer.get(realId);
			if (buffered && buffered.length > 0) {
				const recentDisk = merged.slice(-32);
				const nowMs = Date.now();
				let latestDiskTime = 0;
				for (const dm of recentDisk) if ((dm.time || 0) > latestDiskTime) latestDiskTime = dm.time || 0;
				const unmatched = [];
				for (const pm of buffered) {
					const pNorm = normMsgCompareKey(pm.text);
					const pRaw = normMsgText(pm.text);
					const matchedInDisk = recentDisk.some((dm) => {
						if (dm.role !== pm.role) return false;
						const dNorm = normMsgCompareKey(dm.text);
						const dRaw = normMsgText(dm.text);
						if (pRaw !== "" && dRaw === pRaw) return true;
						if (pNorm === "" || dNorm === "") return false;
						if (dNorm === pNorm) return true;
						if (pNorm.length >= 12 && (dNorm.includes(pNorm.slice(0, 60)) || pNorm.includes(dNorm.slice(0, 60)))) return true;
						return false;
					});
					const pmTime = pm.time || 0;
					const ageMs = pmTime > 0 ? nowMs - pmTime : 0;
					const supersededByDisk = pmTime > 0 && latestDiskTime >= pmTime + 2500;
					if (!matchedInDisk && !supersededByDisk && !(!running && ageMs > 9e4 || ageMs > 3e5)) unmatched.push(pm);
				}
				if (unmatched.length === 0) this.phoneTurnBuffer.delete(realId);
				else {
					this.phoneTurnBuffer.set(realId, unmatched);
					const lastM = merged[merged.length - 1];
					if (lastM && lastM.role === "assistant" && lastM.text.trim() === "" && !(lastM.thinking && lastM.thinking.trim() !== "") && (!lastM.tools || lastM.tools.length === 0)) merged.pop();
					for (const u of unmatched) merged.push({
						...u,
						seq: merged.length + 1,
						tools: u.tools ? u.tools.map((t) => ({ ...t })) : void 0
					});
				}
			}
			if (cache.running && cache.activeAssistant) {
				const live = cache.activeAssistant;
				const tail = merged[merged.length - 1];
				if (tail && tail.role === "assistant") {
					if (live.text.length > tail.text.length) tail.text = live.text;
					if ((live.thinking?.length ?? 0) > (tail.thinking?.length ?? 0)) tail.thinking = live.thinking;
					if ((live.tools?.length ?? 0) > (tail.tools?.length ?? 0)) tail.tools = live.tools;
				} else if (live.text || live.thinking || live.tools && live.tools.length > 0) merged.push({
					...live,
					seq: merged.length + 1
				});
			}
			const lim = opts?.limit && opts.limit > 0 ? opts.limit : merged.length;
			const start = Math.max(0, merged.length - lim);
			const tasks = cache.running && cache.tasks.length > 0 ? cloneTaskSteps(cache.tasks) : disk.tasks.length > 0 ? disk.tasks : cloneTaskSteps(cache.tasks);
			const rawEffectiveModel = cache.pinnedModel || cache.model || disk.model || "";
			const presented = this.presentModelSelection(rawEffectiveModel);
			return {
				messages: merged.slice(start),
				total: merged.length,
				hasMore: start > 0,
				model: presented.model || void 0,
				reasoningEffort: presented.reasoningEffort || void 0,
				cwd: cache.cwd,
				running,
				asking: this.getAsk(realId).pending !== null,
				tasks,
				context: disk.context,
				stats: disk.stats
			};
		}
		const bufferedOnly = this.phoneTurnBuffer.get(realId);
		if (bufferedOnly && bufferedOnly.length > 0) {
			const running = cache.running || bridgeRunning || this.desktopWatchers.has(realId);
			const out = bufferedOnly.map((m, i) => ({
				...m,
				seq: i + 1,
				tools: m.tools ? m.tools.map((t) => ({ ...t })) : void 0
			}));
			const presented = this.presentModelSelection(cache.pinnedModel || cache.model || "");
			return {
				messages: out,
				total: out.length,
				hasMore: false,
				model: presented.model || void 0,
				reasoningEffort: presented.reasoningEffort || void 0,
				cwd: cache.cwd,
				running,
				asking: this.getAsk(realId).pending !== null,
				tasks: cloneTaskSteps(cache.tasks)
			};
		}
		const baseRes = await super.getMessages(realId, opts);
		const presented = this.presentModelSelection(cache.pinnedModel || baseRes.model || "");
		return {
			...baseRes,
			model: presented.model || baseRes.model,
			reasoningEffort: presented.reasoningEffort || void 0
		};
	}
	async listModels() {
		if (this.cachedModels.length > 0) return this.cachedModels;
		const diskCached = this.readModelsDiskCache();
		if (diskCached.length > 0) {
			this.cachedModels = this.normalizeModelsCatalog(diskCached);
			if (this.client && !this.modelsBgRefreshing) {
				this.modelsBgRefreshing = true;
				this.listModelsViaAcp().then((fresh) => {
					if (fresh.length > 0) this.cachedModels = this.normalizeModelsCatalog(fresh);
				}).catch(() => void 0).finally(() => {
					this.modelsBgRefreshing = false;
				});
			}
			return this.cachedModels;
		}
		return await super.listModels();
	}
	/**
	* 优先通过 `agy acp --app-data-dir antigravity` 对已有会话调用轻量的 `session/resume`
	* 获取完整模型目录（不重放历史、不改会话时间戳，且彻底避免运行 `agy models` 重建桌面端的 `CLI Project`）。
	*/
	async listModelsViaAcp() {
		if (!this.ensureSpec()) return [];
		let client;
		try {
			client = this.ensureClient();
		} catch {
			return [];
		}
		const candidates = [];
		const seen = /* @__PURE__ */ new Set();
		const pushCandidate = (rawId, cwd) => {
			const rid = this.resolveRawId(rawId);
			if (!rid || this.pendingDrafts.has(rid) || seen.has(rid) || this.deletedRawIds.has(rid)) return;
			seen.add(rid);
			candidates.push({
				rawId: rid,
				cwd: cwd.trim() || homedir()
			});
		};
		const cachedList = [...this.sessions.values()].sort((a, b) => b.updatedAt - a.updatedAt);
		for (const s of cachedList) {
			pushCandidate(s.rawId, s.cwd);
			if (candidates.length >= 2) break;
		}
		if (candidates.length < 2) {
			const entries = [...readAntigravitySessionIndex().values()].filter((e) => !e.archived && !e.killed && !e.isSubagent && !e.isOrphanStub).sort((a, b) => b.updatedAt - a.updatedAt);
			for (const e of entries) {
				const cwd = e.workspaceUri ? this.normalizeSessionCwd(e.workspaceUri) : homedir();
				pushCandidate(e.rawId, cwd);
				if (candidates.length >= 2) break;
			}
		}
		if (candidates.length === 0) try {
			const listed = await client.listSessions();
			for (const item of listed) {
				const rawId = typeof item.sessionId === "string" ? item.sessionId : typeof item.id === "string" ? item.id : "";
				const cwdRaw = typeof item.cwd === "string" ? item.cwd : typeof item.directory === "string" ? item.directory : "";
				pushCandidate(rawId, cwdRaw ? this.normalizeSessionCwd(cwdRaw) : homedir());
				if (candidates.length >= 2) break;
			}
		} catch {
			return [];
		}
		for (const cand of candidates) for (let attempt = 0; attempt < 5; attempt++) try {
			const res = await client.resumeSession(cand.rawId, cand.cwd);
			const existing = this.sessions.get(cand.rawId);
			if (existing) {
				existing.boundToProcess = true;
				if (!existing.pinnedModel && res.models && typeof res.models === "object") {
					const cur = res.models.currentModelId;
					if (typeof cur === "string" && cur.trim() !== "") existing.model = cur.trim();
				}
			}
			const extracted = this.extractModelsFromRaw(res);
			if (extracted.length > 0) {
				this.writeModelsDiskCache(extracted);
				return extracted;
			}
			if (attempt < 4) {
				await new Promise((r) => setTimeout(r, 1500));
				continue;
			}
			break;
		} catch {
			break;
		}
		return [];
	}
	async listModelsViaCliFallback() {
		const fromAcp = await this.listModelsViaAcp();
		if (fromAcp.length > 0) return fromAcp;
		const spec = this.ensureSpec();
		if (!spec || spec.args[0] !== "acp") return [];
		const cliProjectPath = join(homedir(), ".gemini", "config", "projects", "default-cli-project.json");
		const cliProjectExisted = existsSync(cliProjectPath);
		return await new Promise((resolveModels) => {
			let out = "";
			let done = false;
			const finish = (items) => {
				if (done) return;
				done = true;
				clearTimeout(timer);
				if (!cliProjectExisted && existsSync(cliProjectPath)) try {
					unlinkSync(cliProjectPath);
				} catch {}
				if (items.length > 0) this.writeModelsDiskCache(items);
				resolveModels(items);
			};
			const child = spawnCli(spec.cli, ["models"]);
			const timer = setTimeout(() => {
				killProcessTree$1(child);
				finish([]);
			}, 12e3);
			child.stdout?.on("data", (d) => {
				out += d.toString("utf8");
			});
			child.on("error", () => finish([]));
			child.on("exit", () => {
				const parsed = [];
				const seen = /* @__PURE__ */ new Set();
				for (const rawLine of out.split(/\r?\n/)) {
					const line = rawLine.trim();
					if (!line) continue;
					const tabIdx = line.indexOf("	");
					let id = "";
					let name = "";
					if (tabIdx > 0) {
						id = line.slice(0, tabIdx).trim();
						name = line.slice(tabIdx + 1).trim();
					} else if (/^[a-z0-9][a-z0-9._-]{2,}$/i.test(line)) {
						id = line;
						name = line;
					} else continue;
					if (!id || seen.has(id)) continue;
					seen.add(id);
					parsed.push({
						id,
						name: name || id,
						provider: this.id
					});
				}
				finish(parsed);
			});
		});
	}
	buildAcpArgs() {
		const args = ["acp"];
		if (existsSync(join(homedir(), ".gemini", "antigravity"))) args.push("--app-data-dir", "antigravity");
		args.push("--dangerously-skip-permissions");
		return args;
	}
	resolveSpec(force = false) {
		const acpArgs = this.buildAcpArgs();
		const agy = resolveCliCommand("agy", force);
		if (agy) return {
			cli: agy,
			args: acpArgs
		};
		const antigravity = resolveCliCommand("antigravity", force);
		if (antigravity) return {
			cli: antigravity,
			args: acpArgs
		};
		const server = resolveCliCommand("agy_acp_server", force);
		if (server) return {
			cli: server,
			args: ["--dangerously-skip-permissions"]
		};
		const hyphenServer = resolveCliCommand("antigravity-acp", force);
		if (hyphenServer) return {
			cli: hyphenServer,
			args: ["--dangerously-skip-permissions"]
		};
		return null;
	}
	missingCliMessage() {
		return "未检测到 agy 命令（安装 Antigravity CLI 并执行 agy acp --login 后可用）";
	}
};
//#endregion
//#region src/backends/claude-backend.ts
const CLAUDE_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: false,
	files: false,
	modelSwitch: true,
	reasoningEffort: false,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: false,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const DEFAULT_CLAUDE_MODELS = [
	{
		id: "sonnet",
		name: "Claude Sonnet (默认)",
		provider: "claude"
	},
	{
		id: "opus",
		name: "Claude Opus",
		provider: "claude"
	},
	{
		id: "haiku",
		name: "Claude Haiku",
		provider: "claude"
	}
];
function claudeProjectsDir() {
	return join(homedir(), ".claude", "projects");
}
function decodeProjectDirName(dirName) {
	const winDrive = /^([A-Za-z])--(.*)$/.exec(dirName);
	if (winDrive) return `${winDrive[1]}:\\${winDrive[2].replace(/-/g, "\\")}`;
	return dirName;
}
function extractUserText(content) {
	if (typeof content === "string") return content;
	if (!Array.isArray(content)) return "";
	const out = [];
	for (const item of content) if (typeof item === "string") out.push(item);
	else if (item && typeof item === "object") {
		const o = item;
		if (o.type === "text" && typeof o.text === "string") out.push(o.text);
	}
	return out.join("\n");
}
function parseClaudeJsonl(filePath, fullHistory) {
	const sessionId = basename(filePath, ".jsonl");
	let title = "";
	let cwd = "";
	let model = "";
	let preview = "";
	const messages = [];
	let tasks = [];
	const toolIndex = /* @__PURE__ */ new Map();
	const skillToolIds = /* @__PURE__ */ new Set();
	const buckets = createEmptyContextBuckets();
	const stats = {
		turns: 0,
		steps: 0,
		toolCalls: 0,
		tokens: {
			uncachedInputTokens: 0,
			outputTokens: 0,
			cacheReadTokens: 0,
			cacheWriteTokens: 0
		}
	};
	let lastPromptTokens = 0;
	let raw = "";
	try {
		raw = readFileSync(filePath, "utf8");
	} catch {
		return {
			sessionId,
			title: "Claude 会话",
			cwd: homedir(),
			model: "",
			preview: "",
			messages: [],
			tasks: [],
			context: null,
			stats
		};
	}
	const lines = raw.split(/\r?\n/);
	let seq = 0;
	for (const line of lines) {
		if (!line.trim()) continue;
		let o;
		try {
			const p = JSON.parse(line);
			if (!p || typeof p !== "object") continue;
			o = p;
		} catch {
			continue;
		}
		if (typeof o.cwd === "string" && o.cwd.trim() !== "") cwd = o.cwd.trim();
		const typ = typeof o.type === "string" ? o.type : "";
		if (typ === "custom-title" && typeof o.customTitle === "string" && o.customTitle.trim() !== "") {
			title = o.customTitle.trim();
			continue;
		}
		if (typ === "ai-title" && typeof o.aiTitle === "string" && o.aiTitle.trim() !== "") {
			title = o.aiTitle.trim();
			continue;
		}
		if (typ === "last-prompt" && typeof o.lastPrompt === "string" && !title) {
			title = o.lastPrompt.replace(/\s+/g, " ").trim().slice(0, 48);
			continue;
		}
		const msgObj = o.message && typeof o.message === "object" ? o.message : null;
		if (!msgObj) continue;
		const tMs = typeof o.timestamp === "string" ? Date.parse(o.timestamp) || Date.now() : Date.now();
		if (typ === "user") {
			const content = msgObj.content;
			if (Array.isArray(content)) {
				let onlyToolResults = true;
				for (const block of content) if (block && typeof block === "object") {
					const b = block;
					if (b.type === "tool_result") {
						const tid = typeof b.tool_use_id === "string" ? b.tool_use_id : "";
						const tc = tid ? toolIndex.get(tid) : void 0;
						if (tc) tc.status = b.is_error === true ? "err" : "ok";
						if (fullHistory) {
							const resStr = typeof b.content === "string" ? b.content : b.content !== void 0 ? JSON.stringify(b.content) : "";
							if (resStr) {
								const tok = estimateTextTokens(resStr);
								if (tid && skillToolIds.has(tid)) buckets.skill += tok;
								else buckets.tool_result += tok;
							}
						}
					} else if (b.type === "text" && typeof b.text === "string" && b.text.trim() !== "") onlyToolResults = false;
				}
				if (onlyToolResults) continue;
			}
			const txt = extractUserText(content).trim();
			if (!txt) continue;
			if (!title) title = txt.replace(/\s+/g, " ").slice(0, 48);
			if (!preview) preview = txt.replace(/\s+/g, " ").slice(0, 120);
			if (fullHistory) {
				if (shouldResetTasksOnNewUserTurn(tasks)) tasks = [];
				stats.turns += 1;
				buckets.user += estimateTextTokens(txt);
				messages.push({
					seq: ++seq,
					role: "user",
					text: txt,
					time: tMs
				});
			}
			continue;
		}
		if (typ === "assistant") {
			if (typeof msgObj.model === "string" && msgObj.model.trim() !== "") model = msgObj.model.trim();
			if (fullHistory) {
				stats.steps += 1;
				const usage = msgObj.usage && typeof msgObj.usage === "object" ? msgObj.usage : null;
				if (usage) {
					const inTok = Number(usage.input_tokens ?? 0) || 0;
					const crTok = Number(usage.cache_read_input_tokens ?? 0) || 0;
					const cwTok = Number(usage.cache_creation_input_tokens ?? 0) || 0;
					const outTok = Number(usage.output_tokens ?? 0) || 0;
					stats.tokens.uncachedInputTokens += inTok;
					stats.tokens.cacheReadTokens += crTok;
					stats.tokens.cacheWriteTokens += cwTok;
					stats.tokens.outputTokens += outTok;
					if (inTok + crTok + cwTok > 0) lastPromptTokens = inTok + crTok + cwTok;
				}
			}
			const content = msgObj.content;
			let text = "";
			let thinking = "";
			const tools = [];
			if (typeof content === "string") text = content;
			else if (Array.isArray(content)) for (const block of content) {
				if (!block || typeof block !== "object") continue;
				const b = block;
				if (b.type === "thinking" && typeof b.thinking === "string") thinking = thinking ? `${thinking}\n${b.thinking}` : b.thinking;
				else if (b.type === "text" && typeof b.text === "string") text = text ? `${text}\n${b.text}` : b.text;
				else if (b.type === "tool_use") {
					const tid = typeof b.id === "string" ? b.id : `cl-t-${seq}`;
					const name = typeof b.name === "string" ? b.name : "tool";
					if (fullHistory) {
						stats.toolCalls += 1;
						const inJson = b.input !== void 0 ? JSON.stringify(b.input) : "";
						if (inJson) {
							buckets.tool_call += estimateTextTokens(inJson) + 12;
							if (name === "Skill" || /skill\.md/i.test(inJson)) skillToolIds.add(tid);
						}
						const taskMut = applyTaskToolCall(tasks, name, b.input);
						if (taskMut.changed) tasks = taskMut.tasks;
					}
					const tc = {
						id: tid,
						name,
						summary: b.input !== void 0 ? JSON.stringify(b.input).slice(0, 200) : name,
						status: "ok"
					};
					tools.push(tc);
					toolIndex.set(tid, tc);
				}
			}
			if (text.trim() !== "") preview = text.replace(/\s+/g, " ").trim().slice(0, 120);
			if (fullHistory && (text.trim() !== "" || thinking.trim() !== "" || tools.length > 0)) {
				if (text) buckets.assistant += estimateTextTokens(text);
				if (thinking) buckets.assistant += estimateTextTokens(thinking);
				const prev = messages[messages.length - 1];
				if (prev && prev.role === "assistant" && !text && !thinking && tools.length > 0) prev.tools = [...prev.tools ?? [], ...tools];
				else messages.push({
					seq: ++seq,
					role: "assistant",
					text,
					thinking,
					tools,
					time: tMs
				});
			}
		}
	}
	const context = fullHistory ? buildContextUsage(lastPromptTokens, model, buckets) : null;
	return {
		sessionId,
		title: title || "Claude 会话",
		cwd,
		model,
		preview,
		messages,
		tasks,
		context,
		stats
	};
}
var ClaudeBackend = class {
	id = "claude";
	label = "Claude Code";
	capabilities = CLAUDE_CAPABILITIES;
	cli = null;
	bridgeBus = null;
	runtime = /* @__PURE__ */ new Map();
	summaryCache = /* @__PURE__ */ new Map();
	listeners = /* @__PURE__ */ new Map();
	notifyHook = null;
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	handleBridgeHookEvent(ev) {
		if (!ev.rawId) return;
		let rt = this.runtime.get(ev.rawId);
		if (!rt) {
			const fp = this.locateSessionFile(ev.rawId);
			rt = {
				rawId: ev.rawId,
				filePath: fp,
				cwd: ev.cwd || homedir(),
				title: getExternalSessionMeta("claude", ev.rawId).title || "Claude 会话",
				model: ev.model || "",
				updatedAt: Date.now(),
				isNew: !fp,
				running: false,
				activeChild: null,
				localMessages: [],
				liveAssistant: null,
				tasks: []
			};
			this.runtime.set(ev.rawId, rt);
		}
		rt.updatedAt = Date.now();
		if (ev.cwd) rt.cwd = ev.cwd;
		if (ev.model) rt.model = ev.model;
		const ownedByGateway = rt.activeChild !== null;
		if (ev.isStop) {
			if (!ownedByGateway) {
				rt.running = false;
				rt.liveAssistant = null;
				this.emit(ev.rawId, {
					type: "done",
					running: false
				});
				this.emitNotify(ev.rawId, "done", ev.error ? "error" : "completed");
			}
			return;
		}
		const evLower = ev.event.toLowerCase();
		if (evLower === "pretooluse" && ev.toolName && !ownedByGateway) {
			rt.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus: "running",
				running: true
			});
			return;
		}
		if (evLower === "posttooluse" && ev.toolName && !ownedByGateway) {
			rt.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolStatus: ev.error ? "error" : "done",
				running: true
			});
			return;
		}
		if (!ownedByGateway && evLower !== "sessionstart") {
			rt.running = true;
			this.emit(ev.rawId, {
				type: "status",
				running: true
			});
		}
	}
	handleBridgeApprovalChanged(rawId, ask) {
		this.emit(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
		if (ask !== null) this.emitNotify(rawId, "asking");
	}
	readSummaryCached(filePath, mtimeMs, size) {
		const sig = `${String(mtimeMs)}:${String(size)}`;
		const hit = this.summaryCache.get(filePath);
		if (hit && hit.sig === sig) return hit.parsed;
		const parsed = parseClaudeJsonl(filePath, false);
		this.summaryCache.set(filePath, {
			sig,
			parsed
		});
		if (this.summaryCache.size > 120) {
			const oldest = this.summaryCache.keys().next().value;
			if (oldest !== void 0) this.summaryCache.delete(oldest);
		}
		return parsed;
	}
	setNotifyHook(fn) {
		this.notifyHook = fn;
	}
	emitNotify(rawId, kind, status) {
		if (!this.notifyHook) return;
		const title = this.runtime.get(rawId)?.title || "Claude 会话";
		try {
			this.notifyHook({
				sessionId: formatSessionId(this.id, rawId),
				title,
				kind,
				status
			});
		} catch {}
	}
	ensureCli(force = false) {
		if (!force && this.cli) return this.cli;
		this.cli = resolveCliCommand("claude", force);
		return this.cli;
	}
	emit(rawId, ev) {
		const set = this.listeners.get(rawId);
		if (!set) return;
		for (const fn of set) try {
			fn(ev);
		} catch {}
	}
	scanSessionFiles() {
		const root = claudeProjectsDir();
		if (!existsSync(root)) return [];
		const found = [];
		try {
			for (const projDir of readdirSync(root)) {
				const fullDir = join(root, projDir);
				let st;
				try {
					st = statSync(fullDir);
				} catch {
					continue;
				}
				if (!st.isDirectory()) continue;
				for (const name of readdirSync(fullDir)) {
					if (!name.endsWith(".jsonl")) continue;
					const fp = join(fullDir, name);
					try {
						const fst = statSync(fp);
						if (!fst.isFile() || fst.size === 0) continue;
						found.push({
							rawId: basename(name, ".jsonl"),
							filePath: fp,
							mtimeMs: fst.mtimeMs,
							size: fst.size,
							dirName: projDir
						});
					} catch {}
				}
			}
		} catch {
			return [];
		}
		found.sort((a, b) => b.mtimeMs - a.mtimeMs);
		return found;
	}
	locateSessionFile(rawId) {
		const cached = this.runtime.get(rawId);
		if (cached?.filePath && existsSync(cached.filePath)) return cached.filePath;
		return this.scanSessionFiles().find((f) => f.rawId === rawId)?.filePath ?? "";
	}
	async probe(force = false) {
		const cli = this.ensureCli(force);
		if (!cli) return {
			installed: false,
			version: "",
			binaryPath: "",
			error: "未检测到 claude 命令"
		};
		return {
			installed: true,
			version: await probeCliVersion(cli, force) || "installed",
			binaryPath: cli.displayPath
		};
	}
	async listSessions(limit = 40, opts) {
		const includeArchived = opts?.includeArchived === true;
		const files = this.scanSessionFiles().slice(0, Math.max(limit * 3, 80));
		const activeRows = [];
		const archivedRows = [];
		const seen = /* @__PURE__ */ new Set();
		for (const f of files) {
			seen.add(f.rawId);
			const meta = getExternalSessionMeta("claude", f.rawId);
			if (meta.deleted) continue;
			const archived = meta.archived === true;
			if (archived && !includeArchived) continue;
			const parsed = this.readSummaryCached(f.filePath, f.mtimeMs, f.size);
			const fallbackCwd = decodeProjectDirName(f.dirName);
			const cwd = parsed.cwd || (existsSync(fallbackCwd) ? fallbackCwd : homedir());
			let rt = this.runtime.get(f.rawId);
			if (!rt) {
				rt = {
					rawId: f.rawId,
					filePath: f.filePath,
					cwd,
					title: meta.title || parsed.title,
					model: parsed.model,
					updatedAt: Math.round(f.mtimeMs),
					isNew: false,
					running: false,
					activeChild: null,
					localMessages: [],
					liveAssistant: null,
					tasks: []
				};
				this.runtime.set(f.rawId, rt);
			} else {
				rt.filePath = f.filePath;
				rt.isNew = false;
				if (meta.title) rt.title = meta.title;
				else if (parsed.title && parsed.title !== "Claude 会话") rt.title = parsed.title;
				if (parsed.model) rt.model = parsed.model;
				if (cwd) rt.cwd = cwd;
				if (f.mtimeMs > rt.updatedAt) rt.updatedAt = Math.round(f.mtimeMs);
			}
			const row = {
				id: formatSessionId("claude", f.rawId),
				rawId: f.rawId,
				backend: "claude",
				title: meta.title || rt.title,
				cwd: rt.cwd,
				updatedAt: rt.updatedAt,
				running: this.isRunning(f.rawId),
				asking: this.getAsk(f.rawId).pending !== null,
				archived,
				pinned: meta.pinned === true,
				preview: parsed.preview,
				model: rt.model ? {
					provider: "claude",
					model: rt.model,
					reasoningEffort: ""
				} : null
			};
			if (archived) archivedRows.push(row);
			else activeRows.push(row);
		}
		for (const rt of this.runtime.values()) {
			if (seen.has(rt.rawId)) continue;
			const meta = getExternalSessionMeta("claude", rt.rawId);
			if (meta.deleted) continue;
			const archived = meta.archived === true;
			if (archived && !includeArchived) continue;
			const row = {
				id: formatSessionId("claude", rt.rawId),
				rawId: rt.rawId,
				backend: "claude",
				title: meta.title || rt.title,
				cwd: rt.cwd,
				updatedAt: rt.updatedAt,
				running: this.isRunning(rt.rawId),
				asking: this.getAsk(rt.rawId).pending !== null,
				archived,
				pinned: meta.pinned === true,
				model: rt.model ? {
					provider: "claude",
					model: rt.model,
					reasoningEffort: ""
				} : null
			};
			if (archived) archivedRows.push(row);
			else activeRows.push(row);
		}
		activeRows.sort((a, b) => b.updatedAt - a.updatedAt);
		archivedRows.sort((a, b) => b.updatedAt - a.updatedAt);
		return includeArchived ? [...activeRows.slice(0, limit), ...archivedRows.slice(0, Math.min(limit, 30))] : activeRows.slice(0, limit);
	}
	async getMessages(rawId, opts) {
		const rt = this.runtime.get(rawId);
		const fp = this.locateSessionFile(rawId);
		let all = [];
		let tasks = [];
		let context = null;
		let stats = null;
		let model = rt?.model ?? "";
		let cwd = rt?.cwd ?? homedir();
		if (fp) {
			const parsed = parseClaudeJsonl(fp, true);
			all = parsed.messages;
			tasks = parsed.tasks;
			context = parsed.context;
			stats = parsed.stats;
			if (parsed.model) model = parsed.model;
			if (parsed.cwd) cwd = parsed.cwd;
			if (rt) {
				rt.filePath = fp;
				rt.isNew = false;
				if (model) rt.model = model;
				if (cwd) rt.cwd = cwd;
				if (!rt.running && parsed.tasks.length > 0) rt.tasks = parsed.tasks;
			}
		} else if (rt && rt.localMessages.length > 0) all = [...rt.localMessages];
		if (rt?.running && rt.tasks.length > 0) tasks = cloneTaskSteps(rt.tasks);
		else if (tasks.length === 0 && rt && rt.tasks.length > 0) tasks = cloneTaskSteps(rt.tasks);
		if (rt?.running && rt.liveAssistant) {
			const live = rt.liveAssistant;
			const tail = all[all.length - 1];
			if (tail && tail.role === "assistant") {
				if (live.text.length > tail.text.length) tail.text = live.text;
				if ((live.thinking?.length ?? 0) > (tail.thinking?.length ?? 0)) tail.thinking = live.thinking;
				if ((live.tools?.length ?? 0) > (tail.tools?.length ?? 0)) tail.tools = live.tools?.map((t) => ({ ...t }));
			} else if (live.text || live.thinking || live.tools && live.tools.length > 0) all.push({
				...live,
				seq: all.length + 1,
				tools: live.tools?.map((t) => ({ ...t }))
			});
		}
		const isRunningNow = this.isRunning(rawId);
		if (!isRunningNow && tasks.length > 0) tasks = settleTasksOnTurnEnd(tasks, true);
		const lim = opts?.limit && opts.limit > 0 ? opts.limit : all.length;
		const start = Math.max(0, all.length - lim);
		return {
			messages: all.slice(start),
			total: all.length,
			hasMore: start > 0,
			model: model || void 0,
			cwd,
			running: isRunningNow,
			asking: this.getAsk(rawId).pending !== null,
			tasks,
			context,
			stats
		};
	}
	async createSession(cwd, opts) {
		const safeCwd = validateWorkingDir(cwd, true);
		const rawId = randomUUID();
		const rt = {
			rawId,
			filePath: "",
			cwd: safeCwd,
			title: opts?.title?.trim() || "Claude 新会话",
			model: opts?.model?.trim() || "",
			updatedAt: Date.now(),
			isNew: true,
			running: false,
			activeChild: null,
			localMessages: [],
			liveAssistant: null,
			tasks: []
		};
		this.runtime.set(rawId, rt);
		return {
			id: formatSessionId("claude", rawId),
			rawId,
			backend: "claude",
			title: rt.title,
			cwd: rt.cwd,
			updatedAt: rt.updatedAt,
			running: false,
			asking: false,
			model: rt.model ? {
				provider: "claude",
				model: rt.model,
				reasoningEffort: ""
			} : null
		};
	}
	async sendMessage(rawId, text, opts) {
		const cli = this.ensureCli();
		if (!cli) throw new Error("本机未检测到 claude 命令");
		const trimmed = text.trim();
		if (!trimmed) throw new Error("消息内容不能为空");
		let rt = this.runtime.get(rawId);
		if (!rt) {
			const fp = this.locateSessionFile(rawId);
			const parsed = fp ? parseClaudeJsonl(fp, false) : null;
			rt = {
				rawId,
				filePath: fp,
				cwd: opts?.cwd || parsed?.cwd || homedir(),
				title: parsed?.title || trimmed.slice(0, 36),
				model: opts?.model || parsed?.model || "",
				updatedAt: Date.now(),
				isNew: !fp,
				running: false,
				activeChild: null,
				localMessages: [],
				liveAssistant: null,
				tasks: []
			};
			this.runtime.set(rawId, rt);
		}
		if (rt.running) throw new Error("Claude Code 当前会话正在运行，请等待完成或先中断");
		const safeCwd = validateWorkingDir(opts?.cwd || rt.cwd, true);
		rt.cwd = safeCwd;
		if (opts?.model && opts.model.trim() !== "") rt.model = opts.model.trim();
		if (rt.title === "Claude 新会话" || rt.title === "Claude 会话") rt.title = trimmed.slice(0, 36);
		const args = [
			"-p",
			"--output-format",
			"stream-json",
			"--verbose",
			"--include-partial-messages"
		];
		if (rt.isNew) args.push("--session-id", rawId);
		else args.push("--resume", rawId);
		if (rt.model) args.push("--model", rt.model);
		args.push(trimmed);
		if (shouldResetTasksOnNewUserTurn(rt.tasks)) {
			rt.tasks = [];
			this.emit(rawId, {
				type: "tasks",
				tasks: [],
				running: true
			});
		}
		rt.localMessages.push({
			seq: rt.localMessages.length + 1,
			role: "user",
			text: trimmed,
			time: Date.now()
		});
		const child = spawnCli(cli, args, { cwd: safeCwd });
		rt.activeChild = child;
		rt.running = true;
		rt.liveAssistant = {
			seq: rt.localMessages.length + 1,
			role: "assistant",
			text: "",
			thinking: "",
			tools: [],
			time: Date.now()
		};
		rt.updatedAt = Date.now();
		this.emit(rawId, {
			type: "status",
			running: true
		});
		let stdoutBuf = "";
		let stderrText = "";
		let accText = "";
		let accThinking = "";
		let sawStreamDeltas = false;
		const handleJsonLine = (line) => {
			let ev;
			try {
				const p = JSON.parse(line);
				if (!p || typeof p !== "object") return;
				ev = p;
			} catch {
				return;
			}
			if (ev.type === "stream_event" && ev.event && typeof ev.event === "object") {
				const inner = ev.event;
				if (inner.type === "content_block_delta" && inner.delta && typeof inner.delta === "object") {
					const d = inner.delta;
					if (d.type === "text_delta" && typeof d.text === "string" && d.text !== "") {
						sawStreamDeltas = true;
						accText += d.text;
						if (rt.liveAssistant) rt.liveAssistant.text = accText;
						rt.updatedAt = Date.now();
						this.emit(rawId, {
							type: "delta",
							text: d.text,
							running: true
						});
					} else if (d.type === "thinking_delta" && typeof d.thinking === "string" && d.thinking !== "") {
						sawStreamDeltas = true;
						accThinking += d.thinking;
						if (rt.liveAssistant) rt.liveAssistant.thinking = accThinking;
						rt.updatedAt = Date.now();
						this.emit(rawId, {
							type: "thinking",
							thinking: d.thinking,
							running: true
						});
					}
				}
				return;
			}
			if (ev.type === "user" && ev.message && typeof ev.message === "object") {
				const m = ev.message;
				const content = Array.isArray(m.content) ? m.content : [];
				for (const block of content) {
					if (!block || typeof block !== "object") continue;
					const b = block;
					if (b.type === "tool_result") {
						const tid = typeof b.tool_use_id === "string" ? b.tool_use_id : "";
						const isErr = b.is_error === true;
						const existing = tid ? rt.liveAssistant?.tools?.find((t) => t.id === tid) : void 0;
						if (existing) existing.status = isErr ? "err" : "ok";
						if (tid) this.emit(rawId, {
							type: "tool",
							toolId: tid,
							toolName: existing?.name || "tool",
							toolStatus: isErr ? "error" : "done",
							running: true
						});
					}
				}
				return;
			}
			if (ev.type === "assistant" && ev.message && typeof ev.message === "object") {
				const m = ev.message;
				if (typeof m.model === "string" && m.model) rt.model = m.model;
				const content = Array.isArray(m.content) ? m.content : [];
				for (const block of content) {
					if (!block || typeof block !== "object") continue;
					const b = block;
					if (b.type === "text" && typeof b.text === "string" && b.text && !sawStreamDeltas) {
						const diff = b.text.startsWith(accText) ? b.text.slice(accText.length) : b.text;
						if (diff) {
							accText += diff;
							if (rt.liveAssistant) rt.liveAssistant.text = accText;
							this.emit(rawId, {
								type: "delta",
								text: diff,
								running: true
							});
						}
					} else if (b.type === "thinking" && typeof b.thinking === "string" && b.thinking && !sawStreamDeltas) {
						const diff = b.thinking.startsWith(accThinking) ? b.thinking.slice(accThinking.length) : b.thinking;
						if (diff) {
							accThinking += diff;
							if (rt.liveAssistant) rt.liveAssistant.thinking = accThinking;
							this.emit(rawId, {
								type: "thinking",
								thinking: diff,
								running: true
							});
						}
					} else if (b.type === "tool_use") {
						const tid = typeof b.id === "string" ? b.id : `cl-live-${String(rt.liveAssistant?.tools?.length ?? 0)}`;
						const tName = typeof b.name === "string" ? b.name : "tool";
						const tInput = b.input !== void 0 ? JSON.stringify(b.input).slice(0, 500) : "";
						if (rt.liveAssistant) {
							if (!rt.liveAssistant.tools) rt.liveAssistant.tools = [];
							if (!rt.liveAssistant.tools.some((t) => t.id === tid)) rt.liveAssistant.tools.push({
								id: tid,
								name: tName,
								summary: (tInput || tName).slice(0, 200),
								status: "run"
							});
						}
						const taskMut = applyTaskToolCall(rt.tasks, tName, b.input);
						if (taskMut.changed) {
							rt.tasks = taskMut.tasks;
							this.emit(rawId, {
								type: "tasks",
								tasks: cloneTaskSteps(rt.tasks),
								running: true
							});
						}
						this.emit(rawId, {
							type: "tool",
							toolId: tid,
							toolName: tName,
							toolInput: tInput,
							toolStatus: "running",
							running: true
						});
					}
				}
				return;
			}
			if (ev.type === "result") {
				if (ev.is_error === true) {
					const errStr = typeof ev.result === "string" ? ev.result : "Claude Code 执行失败";
					this.emit(rawId, {
						type: "error",
						error: errStr,
						running: false
					});
				} else if (typeof ev.result === "string" && ev.result !== "" && accText === "") {
					accText = ev.result;
					if (rt.liveAssistant) rt.liveAssistant.text = accText;
					this.emit(rawId, {
						type: "delta",
						text: ev.result,
						running: true
					});
				}
			}
		};
		child.stdout?.on("data", (chunk) => {
			stdoutBuf += chunk.toString("utf8");
			let nl;
			while ((nl = stdoutBuf.indexOf("\n")) >= 0) {
				const line = stdoutBuf.slice(0, nl).trim();
				stdoutBuf = stdoutBuf.slice(nl + 1);
				if (line) handleJsonLine(line);
			}
		});
		child.stderr?.on("data", (chunk) => {
			stderrText += chunk.toString("utf8");
			if (stderrText.length > 2e3) stderrText = stderrText.slice(-2e3);
		});
		child.on("exit", (code) => {
			if (stdoutBuf.trim()) handleJsonLine(stdoutBuf.trim());
			if (accText || accThinking) rt.localMessages.push({
				seq: rt.localMessages.length + 1,
				role: "assistant",
				text: accText,
				thinking: accThinking,
				time: Date.now()
			});
			rt.isNew = false;
			rt.running = false;
			rt.activeChild = null;
			rt.liveAssistant = null;
			rt.updatedAt = Date.now();
			const fp = this.locateSessionFile(rawId);
			if (fp) rt.filePath = fp;
			const hadErr = code !== 0 && code !== null && !accText;
			if (!hadErr && rt.tasks.length > 0) {
				rt.tasks = settleTasksOnTurnEnd(rt.tasks, true);
				this.emit(rawId, {
					type: "tasks",
					tasks: cloneTaskSteps(rt.tasks),
					running: false
				});
			}
			if (hadErr) {
				const hint = stderrText.trim().slice(0, 260) || `Claude Code 退出码 ${String(code)}`;
				this.emit(rawId, {
					type: "error",
					error: hint,
					running: false
				});
			}
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", hadErr ? "error" : "completed");
		});
		child.on("error", (err) => {
			rt.running = false;
			rt.activeChild = null;
			rt.liveAssistant = null;
			this.emit(rawId, {
				type: "error",
				error: err.message,
				running: false
			});
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "error");
		});
		return {
			ok: true,
			runId: `cl-${Date.now()}`,
			status: "started"
		};
	}
	async abort(rawId) {
		this.bridgeBus?.cancelPendingApproval("claude", rawId);
		const rt = this.runtime.get(rawId);
		if (rt?.activeChild) {
			killProcessTree$1(rt.activeChild);
			rt.activeChild = null;
		}
		if (rt) {
			rt.running = false;
			rt.liveAssistant = null;
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "interrupted");
		}
		return true;
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		patchExternalSessionMeta("claude", rawId, { title: clean });
		const rt = this.runtime.get(rawId);
		if (rt) rt.title = clean;
		const fp = this.locateSessionFile(rawId);
		if (fp && existsSync(fp)) try {
			appendFileSync(fp, `${JSON.stringify({
				type: "custom-title",
				customTitle: clean,
				sessionId: rawId
			})}\n`, "utf8");
		} catch {}
		return true;
	}
	async archiveSession(rawId, archived) {
		patchExternalSessionMeta("claude", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("claude", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		await this.abort(rawId).catch(() => false);
		const fp = this.locateSessionFile(rawId);
		if (fp && existsSync(fp)) {
			const root = resolve(claudeProjectsDir());
			const resolvedFp = resolve(fp);
			if (resolvedFp.startsWith(root + sep)) try {
				rmSync(resolvedFp, { force: true });
				this.summaryCache.delete(fp);
			} catch {}
		}
		this.runtime.delete(rawId);
		clearExternalSessionMeta("claude", rawId);
		if (fp && existsSync(fp)) patchExternalSessionMeta("claude", rawId, { deleted: true });
		return true;
	}
	subscribe(rawId, listener) {
		let set = this.listeners.get(rawId);
		if (!set) {
			set = /* @__PURE__ */ new Set();
			this.listeners.set(rawId, set);
		}
		set.add(listener);
		return () => {
			const s = this.listeners.get(rawId);
			if (!s) return;
			s.delete(listener);
			if (s.size === 0) this.listeners.delete(rawId);
		};
	}
	getAsk(rawId) {
		return { pending: this.bridgeBus?.getPendingApproval("claude", rawId) ?? null };
	}
	async answerAsk(rawId, askId, answers) {
		return this.bridgeBus?.answerPendingApproval("claude", rawId, askId, answers) === true;
	}
	async listModels() {
		return DEFAULT_CLAUDE_MODELS;
	}
	async setModel(rawId, model) {
		const rt = this.runtime.get(rawId);
		if (rt) rt.model = model.trim();
		return true;
	}
	isRunning(rawId) {
		if (this.runtime.get(rawId)?.running === true) return true;
		return this.bridgeBus?.isSessionRunningViaBridge("claude", rawId) === true;
	}
	dispose() {
		for (const rt of this.runtime.values()) if (rt.activeChild) {
			killProcessTree$1(rt.activeChild);
			rt.activeChild = null;
		}
		this.runtime.clear();
		this.listeners.clear();
	}
};
//#endregion
//#region src/backends/codex-backend.ts
const CODEX_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: true,
	planMode: false,
	goalMode: false,
	compact: true,
	fork: true,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const IDLE_TTL_MS$2 = 900 * 1e3;
function tsMs(raw) {
	if (typeof raw !== "number" || !Number.isFinite(raw) || raw <= 0) return 0;
	return raw > 0xe8d4a51000 ? raw : Math.round(raw * 1e3);
}
function extractTextFromContent$1(content) {
	if (typeof content === "string") return content;
	if (!Array.isArray(content)) return "";
	const parts = [];
	for (const item of content) if (typeof item === "string") parts.push(item);
	else if (item && typeof item === "object") {
		const o = item;
		if (typeof o.text === "string") parts.push(o.text);
	}
	return parts.join("\n");
}
function findCodexRolloutFile(rawId) {
	const root = join(homedir(), ".codex", "sessions");
	if (!existsSync(root) || !rawId) return "";
	const suffix = `${rawId}.jsonl`;
	const stack = [root];
	let visited = 0;
	while (stack.length > 0 && visited < 400) {
		const dir = stack.pop();
		visited++;
		try {
			const ents = readdirSync(dir, { withFileTypes: true });
			for (const ent of ents) {
				const p = join(dir, ent.name);
				if (ent.isDirectory()) stack.push(p);
				else if (ent.name.endsWith(suffix)) return p;
			}
		} catch {}
	}
	return "";
}
function readTailText(filePath, maxBytes) {
	const st = statSync(filePath);
	const len = Math.min(st.size, maxBytes);
	if (len <= 0) return "";
	const fd = openSync(filePath, "r");
	try {
		const buf = Buffer.allocUnsafe(len);
		let got = 0;
		while (got < len) {
			const n = readSync(fd, buf, got, len - got, st.size - len + got);
			if (n <= 0) break;
			got += n;
		}
		return buf.subarray(0, got).toString("utf8");
	} finally {
		closeSync(fd);
	}
}
function mapTurnsToMessages(turns, fallbackTime) {
	const buckets = createEmptyContextBuckets();
	if (!Array.isArray(turns)) return {
		messages: [],
		tasks: [],
		buckets,
		turnsCount: 0,
		stepsCount: 0,
		toolCallsCount: 0
	};
	const out = [];
	let tasks = [];
	let seq = 0;
	let turnsCount = 0;
	let stepsCount = 0;
	let toolCallsCount = 0;
	for (const t of turns) {
		if (!t || typeof t !== "object") continue;
		const turnObj = t;
		const items = Array.isArray(turnObj.items) ? turnObj.items : [];
		let curAssistant = null;
		const ensureA = () => {
			if (!curAssistant) {
				curAssistant = {
					seq: ++seq,
					role: "assistant",
					text: "",
					thinking: "",
					tools: [],
					time: fallbackTime
				};
				out.push(curAssistant);
			}
			return curAssistant;
		};
		for (const rawItem of items) {
			if (!rawItem || typeof rawItem !== "object") continue;
			const item = rawItem;
			const typ = typeof item.type === "string" ? item.type : "";
			if (typ === "userMessage") {
				curAssistant = null;
				const txt = extractTextFromContent$1(item.content) || (typeof item.text === "string" ? item.text : "");
				if (txt.trim() !== "") {
					if (shouldResetTasksOnNewUserTurn(tasks)) tasks = [];
					turnsCount += 1;
					buckets.user += estimateTextTokens(txt);
					out.push({
						seq: ++seq,
						role: "user",
						text: txt,
						time: fallbackTime
					});
				}
				continue;
			}
			if (typ === "agentMessage") {
				const a = ensureA();
				const txt = typeof item.text === "string" ? item.text : extractTextFromContent$1(item.content);
				if (txt) {
					stepsCount += 1;
					buckets.assistant += estimateTextTokens(txt);
					a.text = a.text ? `${a.text}\n${txt}` : txt;
				}
				continue;
			}
			if (typ === "reasoning") {
				const a = ensureA();
				const combined = [Array.isArray(item.summary) ? item.summary.map((x) => typeof x === "string" ? x : extractTextFromContent$1(x)).filter(Boolean).join("\n") : typeof item.summary === "string" ? item.summary : "", extractTextFromContent$1(item.content)].filter(Boolean).join("\n");
				if (combined) {
					buckets.assistant += estimateTextTokens(combined);
					a.thinking = a.thinking ? `${a.thinking}\n${combined}` : combined;
				}
				continue;
			}
			if (typ === "commandExecution") {
				const a = ensureA();
				if (!a.tools) a.tools = [];
				toolCallsCount += 1;
				const cmd = typeof item.command === "string" ? item.command : "shell";
				buckets.tool_call += estimateTextTokens(cmd) + 12;
				const outTxt = typeof item.aggregatedOutput === "string" ? item.aggregatedOutput : typeof item.output === "string" ? item.output : "";
				if (outTxt) buckets.tool_result += estimateTextTokens(outTxt);
				const status = typeof item.status === "string" ? item.status : "";
				const done = status !== "inProgress" && status !== "running";
				const ok = status !== "failed" && status !== "declined" && (item.exitCode === void 0 || item.exitCode === 0);
				const tc = {
					id: typeof item.id === "string" ? item.id : `cx-cmd-${seq}`,
					name: "command",
					summary: cmd.slice(0, 200),
					status: !done ? "run" : ok ? "ok" : "err"
				};
				a.tools.push(tc);
				continue;
			}
			if (typ === "plan") {
				const structured = parseTaskStepArray(item.plan ?? item.steps ?? item.entries ?? item.items);
				if (structured.length > 0) tasks = structured;
				else if (typeof item.text === "string") {
					const parsedMd = parseChecklistMarkdown(item.text);
					if (parsedMd.length > 0) tasks = parsedMd;
				}
				continue;
			}
			if (typ === "fileChange" || typ === "mcpToolCall" || typ === "toolCall" || typ === "webSearch") {
				const a = ensureA();
				if (!a.tools) a.tools = [];
				toolCallsCount += 1;
				const name = typeof item.tool === "string" ? item.tool : typeof item.name === "string" ? item.name : typ;
				const taskMut = applyTaskToolCall(tasks, name, item.arguments);
				if (taskMut.changed) tasks = taskMut.tasks;
				const rawInputStr = item.arguments !== void 0 ? JSON.stringify(item.arguments) : item.changes !== void 0 ? JSON.stringify(item.changes) : typeof item.query === "string" ? item.query : "";
				if (rawInputStr) buckets.tool_call += estimateTextTokens(rawInputStr) + 12;
				const rawOutStr = typeof item.output === "string" ? item.output : item.result !== void 0 ? JSON.stringify(item.result) : "";
				if (rawOutStr) buckets.tool_result += estimateTextTokens(rawOutStr);
				const input = rawInputStr ? rawInputStr.slice(0, 200) : name;
				const status = typeof item.status === "string" ? item.status : "";
				const done = status !== "inProgress" && status !== "running";
				const ok = status !== "failed" && status !== "declined";
				a.tools.push({
					id: typeof item.id === "string" ? item.id : `cx-t-${seq}`,
					name,
					summary: input,
					status: !done ? "run" : ok ? "ok" : "err"
				});
			}
		}
	}
	return {
		messages: out,
		tasks,
		buckets,
		turnsCount,
		stepsCount,
		toolCallsCount
	};
}
var CodexBackend = class {
	id = "codex";
	label = "Codex";
	capabilities = CODEX_CAPABILITIES;
	cli = null;
	bridgeBus = null;
	child = null;
	ws = null;
	transportMode = "none";
	wsEndpoint = null;
	connectPromise = null;
	stdoutBuf = "";
	nextId = 1;
	pending = /* @__PURE__ */ new Map();
	initPromise = null;
	initialized = false;
	lastActivity = Date.now();
	idleTimer = null;
	runtime = /* @__PURE__ */ new Map();
	listeners = /* @__PURE__ */ new Map();
	modelsCache = null;
	notifyHook = null;
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	handleBridgeHookEvent(ev) {
		if (!ev.rawId) return;
		const s = this.getOrCreateRuntime(ev.rawId);
		s.updatedAt = Date.now();
		if (ev.cwd) s.cwd = ev.cwd;
		if (ev.model) s.model = ev.model;
		if (ev.isStop) {
			if (s.running && !s.activeTurnId) {
				s.running = false;
				s.liveAssistant = null;
				this.emit(ev.rawId, {
					type: "done",
					running: false
				});
				this.emitNotify(ev.rawId, "done", ev.error ? "error" : "completed");
			}
			return;
		}
		const evLower = ev.event.toLowerCase();
		if (evLower === "pretooluse" && ev.toolName && !s.activeTurnId) {
			s.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus: "running",
				running: true
			});
			return;
		}
		if (evLower === "posttooluse" && ev.toolName && !s.activeTurnId) {
			s.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolStatus: ev.error ? "error" : "done",
				running: true
			});
			return;
		}
		if (evLower !== "sessionstart" && !s.activeTurnId) {
			s.running = true;
			this.emit(ev.rawId, {
				type: "status",
				running: true
			});
		}
	}
	handleBridgeApprovalChanged(rawId, ask) {
		this.emit(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
		if (ask !== null) this.emitNotify(rawId, "asking");
	}
	setNotifyHook(fn) {
		this.notifyHook = fn;
	}
	emitNotify(rawId, kind, status) {
		if (!this.notifyHook) return;
		const title = this.runtime.get(rawId)?.title || "Codex 会话";
		try {
			this.notifyHook({
				sessionId: formatSessionId(this.id, rawId),
				title,
				kind,
				status
			});
		} catch {}
	}
	ensureCli(force = false) {
		if (!force && this.cli) return this.cli;
		this.cli = resolveCliCommand("codex", force);
		return this.cli;
	}
	getOrCreateRuntime(rawId) {
		let s = this.runtime.get(rawId);
		if (!s) {
			s = {
				rawId,
				cwd: homedir(),
				model: "",
				title: "Codex 会话",
				updatedAt: 0,
				loaded: false,
				running: false,
				activeTurnId: "",
				liveAssistant: null,
				tasks: [],
				lastPromptTokens: 0,
				contextWindow: 0,
				liveStats: null,
				rolloutPath: "",
				rolloutSig: "",
				rolloutPromptTokens: 0,
				rolloutWindow: 0,
				rolloutStats: null,
				pendingAsk: null
			};
			this.runtime.set(rawId, s);
		}
		return s;
	}
	refreshRolloutUsage(rt) {
		try {
			if (!rt.rolloutPath || !existsSync(rt.rolloutPath)) rt.rolloutPath = findCodexRolloutFile(rt.rawId);
			if (!rt.rolloutPath) return;
			const st = statSync(rt.rolloutPath);
			const sig = `${String(st.mtimeMs)}:${String(st.size)}`;
			if (sig === rt.rolloutSig) return;
			rt.rolloutSig = sig;
			const lines = readTailText(rt.rolloutPath, 128 * 1024).split(/\r?\n/);
			for (let i = lines.length - 1; i >= 0; i--) {
				const line = lines[i]?.trim() ?? "";
				if (!line || !line.includes("token_count")) continue;
				try {
					const payload = JSON.parse(line).payload;
					if (payload?.type !== "token_count") continue;
					const info = payload.info;
					if (!info) continue;
					const last = info.last_token_usage;
					const total = info.total_token_usage;
					const cw = Number(info.model_context_window ?? 0) || 0;
					const lastIn = Number(last?.input_tokens ?? 0) || 0;
					if (cw > 0) rt.rolloutWindow = cw;
					if (lastIn > 0) rt.rolloutPromptTokens = lastIn;
					if (total) {
						const totIn = Number(total.input_tokens ?? 0) || 0;
						const cached = Number(total.cached_input_tokens ?? 0) || 0;
						const cwIn = Number(total.cache_write_input_tokens ?? 0) || 0;
						const outTok = Number(total.output_tokens ?? 0) || 0;
						rt.rolloutStats = {
							turns: 0,
							steps: 0,
							toolCalls: 0,
							tokens: {
								uncachedInputTokens: Math.max(0, totIn - cached),
								cacheReadTokens: cached,
								cacheWriteTokens: cwIn,
								outputTokens: outTok
							}
						};
					}
					break;
				} catch {}
			}
		} catch {}
	}
	emit(rawId, ev) {
		const set = this.listeners.get(rawId);
		if (!set) return;
		for (const fn of set) try {
			fn(ev);
		} catch {}
	}
	daemonStatePath() {
		return join(dshHome(), "codex-daemon.json");
	}
	daemonTokenPath() {
		return join(dshHome(), "codex-ws-token.key");
	}
	isTransportOpen() {
		if (this.transportMode === "ws") return this.ws !== null && this.ws.readyState === WebSocket.OPEN;
		if (this.transportMode === "stdio") return this.child !== null && !this.child.killed && this.child.exitCode === null;
		return false;
	}
	ensureIdleReaper() {
		if (this.idleTimer) return;
		this.idleTimer = setInterval(() => {
			if (!Array.from(this.runtime.values()).some((s) => s.running) && (this.child || this.ws) && Date.now() - this.lastActivity > IDLE_TTL_MS$2) this.stopProcess();
		}, 6e4);
		this.idleTimer.unref?.();
	}
	onTransportDropped(reason) {
		this.failAllPending(reason);
		this.ws = null;
		if (this.transportMode === "stdio") this.child = null;
		this.transportMode = "none";
		this.initialized = false;
		this.initPromise = null;
		for (const s of this.runtime.values()) {
			s.loaded = false;
			if (s.running) {
				s.running = false;
				s.activeTurnId = "";
				s.liveAssistant = null;
				this.emit(s.rawId, {
					type: "done",
					running: false
				});
				this.emitNotify(s.rawId, "done", "interrupted");
			}
			if (s.pendingAsk) {
				s.pendingAsk = null;
				this.emit(s.rawId, {
					type: "ask",
					asking: false,
					ask: null
				});
			}
		}
	}
	async openWebSocketClient(wsUrl, token) {
		const NodeWebSocket = WebSocket;
		return await new Promise((resolveWs, rejectWs) => {
			const sock = new NodeWebSocket(wsUrl, { headers: { Authorization: `Bearer ${token}` } });
			const timer = setTimeout(() => {
				try {
					sock.close();
				} catch {}
				rejectWs(/* @__PURE__ */ new Error("codex ws connect timeout"));
			}, 3e3);
			sock.addEventListener("open", () => {
				clearTimeout(timer);
				resolveWs(sock);
			});
			sock.addEventListener("error", () => {
				clearTimeout(timer);
				rejectWs(/* @__PURE__ */ new Error("codex ws connect error"));
			});
		});
	}
	bindWebSocketEvents(sock) {
		sock.addEventListener("message", (ev) => {
			this.lastActivity = Date.now();
			const text = typeof ev.data === "string" ? ev.data : String(ev.data ?? "");
			for (const rawLine of text.split(/\r?\n/)) {
				const line = rawLine.trim();
				if (line) this.handleLine(line);
			}
		});
		sock.addEventListener("close", () => {
			if (this.ws === sock) this.onTransportDropped("codex ws closed");
		});
		sock.addEventListener("error", () => {
			if (this.ws === sock) this.onTransportDropped("codex ws error");
		});
	}
	async tryAttachWarmWsDaemon() {
		const candidates = [];
		if (this.wsEndpoint) candidates.push(this.wsEndpoint);
		const stateFile = this.daemonStatePath();
		if (existsSync(stateFile)) try {
			const parsed = JSON.parse(readFileSync(stateFile, "utf8"));
			const wsUrl = typeof parsed.wsUrl === "string" ? parsed.wsUrl.trim() : "";
			const httpBase = typeof parsed.httpBase === "string" ? parsed.httpBase.trim() : "";
			const token = typeof parsed.token === "string" ? parsed.token.trim() : "";
			if (/^ws:\/\/127\.0\.0\.1:\d+$/.test(wsUrl) && /^http:\/\/127\.0\.0\.1:\d+$/.test(httpBase) && token.length >= 16) candidates.push({
				wsUrl,
				httpBase,
				token
			});
		} catch {}
		for (const cand of candidates) try {
			if (!(await fetch(`${cand.httpBase}/healthz`, { signal: AbortSignal.timeout(900) })).ok) continue;
			const sock = await this.openWebSocketClient(cand.wsUrl, cand.token);
			this.ws = sock;
			this.wsEndpoint = cand;
			this.transportMode = "ws";
			this.initialized = false;
			this.initPromise = null;
			this.lastActivity = Date.now();
			this.bindWebSocketEvents(sock);
			this.ensureIdleReaper();
			return true;
		} catch {}
		return false;
	}
	async trySpawnWsDaemon(cli) {
		const token = randomBytes(24).toString("base64url");
		const tokenFile = this.daemonTokenPath();
		try {
			atomicWriteSync(tokenFile, `${token}\n`, 384);
		} catch {
			return false;
		}
		const child = spawnCli(cli, [
			"--enable",
			"codex_hooks",
			"app-server",
			"--listen",
			"ws://127.0.0.1:0",
			"--ws-auth",
			"capability-token",
			"--ws-token-file",
			tokenFile
		], { cwd: homedir() });
		const wsUrl = await new Promise((resolveUrl) => {
			let settled = false;
			let buf = "";
			const finish = (url) => {
				if (settled) return;
				settled = true;
				clearTimeout(timer);
				resolveUrl(url);
			};
			const onChunk = (chunk) => {
				buf += chunk.toString("utf8");
				const m = /ws:\/\/127\.0\.0\.1:(\d+)/i.exec(buf);
				if (m) finish(`ws://127.0.0.1:${m[1]}`);
			};
			const timer = setTimeout(() => finish(null), 5e3);
			child.stdout?.on("data", onChunk);
			child.stderr?.on("data", onChunk);
			child.on("error", () => finish(null));
			child.on("exit", () => finish(null));
		});
		if (!wsUrl) {
			killProcessTree$1(child);
			return false;
		}
		const httpBase = wsUrl.replace(/^ws:/i, "http:");
		try {
			const sock = await this.openWebSocketClient(wsUrl, token);
			this.child = child;
			this.ws = sock;
			this.wsEndpoint = {
				wsUrl,
				httpBase,
				token
			};
			this.transportMode = "ws";
			this.initialized = false;
			this.initPromise = null;
			this.lastActivity = Date.now();
			this.bindWebSocketEvents(sock);
			this.ensureIdleReaper();
			child.on("exit", (code, signal) => {
				if (this.child === child) {
					this.child = null;
					this.wsEndpoint = null;
					try {
						rmSync(this.daemonStatePath(), { force: true });
					} catch {}
					this.onTransportDropped(`codex ws daemon exited (code=${String(code)}, signal=${String(signal)})`);
				}
			});
			try {
				atomicWriteSync(this.daemonStatePath(), `${JSON.stringify({
					wsUrl,
					httpBase,
					token,
					pid: child.pid ?? 0,
					updatedAt: Date.now()
				}, null, 2)}\n`, 384);
			} catch {}
			return true;
		} catch {
			killProcessTree$1(child);
			return false;
		}
	}
	startStdioFallback(cli) {
		this.stdoutBuf = "";
		this.initialized = false;
		this.initPromise = null;
		const child = spawnCli(cli, [
			"--enable",
			"codex_hooks",
			"app-server"
		], { cwd: homedir() });
		this.child = child;
		this.ws = null;
		this.transportMode = "stdio";
		this.lastActivity = Date.now();
		child.stdout?.on("data", (chunk) => {
			this.lastActivity = Date.now();
			this.stdoutBuf += chunk.toString("utf8");
			let nl;
			while ((nl = this.stdoutBuf.indexOf("\n")) >= 0) {
				const line = this.stdoutBuf.slice(0, nl).trim();
				this.stdoutBuf = this.stdoutBuf.slice(nl + 1);
				if (!line) continue;
				this.handleLine(line);
			}
		});
		child.stderr?.on("data", () => {});
		child.on("exit", (code, signal) => {
			if (this.child === child) this.onTransportDropped(`codex app-server exited (code=${String(code)}, signal=${String(signal)})`);
		});
		child.on("error", (err) => {
			if (this.child === child) this.onTransportDropped(err.message);
		});
		this.ensureIdleReaper();
	}
	async ensureConnected() {
		if (this.isTransportOpen()) return;
		if (this.connectPromise) {
			await this.connectPromise;
			return;
		}
		const cli = this.ensureCli();
		if (!cli) throw new Error("本机未检测到 codex 命令");
		const p = (async () => {
			if (await this.tryAttachWarmWsDaemon()) return;
			if (await this.trySpawnWsDaemon(cli)) return;
			this.startStdioFallback(cli);
		})();
		this.connectPromise = p;
		try {
			await p;
		} finally {
			if (this.connectPromise === p) this.connectPromise = null;
		}
	}
	stopProcess() {
		this.failAllPending("codex app-server stopped");
		if (this.ws) {
			const sock = this.ws;
			this.ws = null;
			try {
				sock.close();
			} catch {}
		}
		if (this.child) {
			killProcessTree$1(this.child);
			this.child = null;
			try {
				rmSync(this.daemonStatePath(), { force: true });
			} catch {}
		}
		this.wsEndpoint = null;
		this.transportMode = "none";
		this.initialized = false;
		this.initPromise = null;
	}
	failAllPending(reason) {
		for (const [, p] of this.pending) {
			clearTimeout(p.timer);
			p.reject(new Error(reason));
		}
		this.pending.clear();
	}
	writeFrame(frame) {
		this.lastActivity = Date.now();
		if (this.transportMode === "ws" && this.ws && this.ws.readyState === WebSocket.OPEN) {
			this.ws.send(JSON.stringify(frame));
			return;
		}
		if (this.transportMode === "stdio" && this.child?.stdin && !this.child.stdin.destroyed) {
			this.child.stdin.write(JSON.stringify(frame) + "\n");
			return;
		}
		throw new Error("codex app-server 传输通道尚未就绪");
	}
	async ensureInitialized() {
		await this.ensureConnected();
		if (this.initialized && this.isTransportOpen()) return;
		if (this.initPromise) return this.initPromise;
		this.initPromise = this.rawRequest("initialize", { clientInfo: {
			name: "dsh-mobile",
			version: "3.2.13"
		} }, 15e3).then(() => {
			this.initialized = true;
		}).catch((err) => {
			this.initPromise = null;
			throw err;
		});
		return this.initPromise;
	}
	async rawRequest(method, params, timeoutMs = 25e3) {
		await this.ensureConnected();
		const id = this.nextId++;
		return await new Promise((resolveReq, rejectReq) => {
			const timer = setTimeout(() => {
				this.pending.delete(id);
				rejectReq(/* @__PURE__ */ new Error(`codex RPC timeout: ${method}`));
			}, timeoutMs);
			this.pending.set(id, {
				resolve: resolveReq,
				reject: rejectReq,
				timer
			});
			try {
				this.writeFrame({
					jsonrpc: "2.0",
					id,
					method,
					params
				});
			} catch (err) {
				clearTimeout(timer);
				this.pending.delete(id);
				rejectReq(err instanceof Error ? err : new Error(String(err)));
			}
		});
	}
	async request(method, params, timeoutMs = 25e3) {
		await this.ensureInitialized();
		return await this.rawRequest(method, params, timeoutMs);
	}
	handleLine(line) {
		let msg;
		try {
			const parsed = JSON.parse(line);
			if (!parsed || typeof parsed !== "object") return;
			msg = parsed;
		} catch {
			return;
		}
		if (msg.id !== void 0 && msg.method === void 0) {
			const id = Number(msg.id);
			const p = this.pending.get(id);
			if (!p) return;
			this.pending.delete(id);
			clearTimeout(p.timer);
			if (msg.error !== void 0 && msg.error !== null) {
				const errObj = msg.error;
				p.reject(new Error(typeof errObj.message === "string" ? errObj.message : JSON.stringify(errObj)));
			} else p.resolve(msg.result);
			return;
		}
		if (msg.id !== void 0 && typeof msg.method === "string") {
			const rpcId = msg.id;
			const params = msg.params && typeof msg.params === "object" ? msg.params : {};
			const threadId = typeof params.threadId === "string" ? params.threadId : "";
			if (msg.method === "item/commandExecution/requestApproval" || msg.method === "item/fileChange/requestApproval" || msg.method.endsWith("/requestApproval")) {
				if (!threadId) {
					this.replyApproval(rpcId, "decline");
					return;
				}
				const s = this.getOrCreateRuntime(threadId);
				const askId = `cx-ask-${randomUUID().slice(0, 8)}`;
				const isCmd = msg.method.includes("commandExecution");
				const detail = typeof params.command === "string" ? params.command : typeof params.reason === "string" ? params.reason : JSON.stringify(params).slice(0, 260);
				const ask = {
					askId,
					sessionId: formatSessionId("codex", threadId),
					createdAt: Date.now(),
					questions: [{
						header: isCmd ? "Codex 命令审批" : "Codex 文件修改审批",
						question: detail,
						multiSelect: false,
						options: [
							{
								label: "允许本次",
								description: "仅允许这一次操作",
								value: "accept"
							},
							{
								label: "本会话始终允许",
								description: "当前会话内同类操作自动放行",
								value: "acceptForSession"
							},
							{
								label: "拒绝",
								description: "拒绝此操作",
								value: "decline"
							}
						]
					}]
				};
				s.pendingAsk = {
					ask,
					rpcId,
					method: msg.method
				};
				this.emit(threadId, {
					type: "ask",
					asking: true,
					ask
				});
				this.emitNotify(threadId, "asking");
				return;
			}
			try {
				this.writeFrame({
					jsonrpc: "2.0",
					id: rpcId,
					error: {
						code: -32601,
						message: `Unsupported method: ${msg.method}`
					}
				});
			} catch {}
			return;
		}
		if (typeof msg.method !== "string") return;
		const params = msg.params && typeof msg.params === "object" ? msg.params : {};
		const threadId = typeof params.threadId === "string" ? params.threadId : params.thread && typeof params.thread.id === "string" ? String(params.thread.id) : "";
		if (!threadId) return;
		const s = this.getOrCreateRuntime(threadId);
		const ensureLiveAssistant = () => {
			if (!s.liveAssistant) s.liveAssistant = {
				seq: 0,
				role: "assistant",
				text: "",
				thinking: "",
				tools: [],
				time: Date.now()
			};
			return s.liveAssistant;
		};
		if (msg.method === "turn/started") {
			const turn = params.turn;
			if (shouldResetTasksOnNewUserTurn(s.tasks)) {
				s.tasks = [];
				this.emit(threadId, {
					type: "tasks",
					tasks: [],
					running: true
				});
			}
			s.running = true;
			s.activeTurnId = typeof turn?.id === "string" ? turn.id : typeof params.turnId === "string" ? params.turnId : "";
			s.liveAssistant = null;
			s.updatedAt = Date.now();
			this.emit(threadId, {
				type: "status",
				running: true
			});
			return;
		}
		if (msg.method === "item/agentMessage/delta") {
			const delta = typeof params.delta === "string" ? params.delta : "";
			if (delta) {
				s.updatedAt = Date.now();
				ensureLiveAssistant().text += delta;
				this.emit(threadId, {
					type: "delta",
					text: delta,
					running: true
				});
			}
			return;
		}
		if (msg.method === "item/reasoning/summaryTextDelta" || msg.method === "item/reasoning/textDelta") {
			const delta = typeof params.delta === "string" ? params.delta : "";
			if (delta) {
				s.updatedAt = Date.now();
				const live = ensureLiveAssistant();
				live.thinking = (live.thinking ?? "") + delta;
				this.emit(threadId, {
					type: "thinking",
					thinking: delta,
					running: true
				});
			}
			return;
		}
		if (msg.method === "thread/tokenUsage/updated") {
			const tu = params.tokenUsage && typeof params.tokenUsage === "object" ? params.tokenUsage : params;
			const last = tu.last && typeof tu.last === "object" ? tu.last : null;
			const total = tu.total && typeof tu.total === "object" ? tu.total : null;
			const cw = Number(tu.modelContextWindow ?? params.modelContextWindow ?? 0) || 0;
			if (cw > 0) s.contextWindow = cw;
			const lastIn = Number(last?.inputTokens ?? last?.input_tokens ?? 0) || 0;
			if (lastIn > 0) s.lastPromptTokens = lastIn;
			if (total) {
				const totIn = Number(total.inputTokens ?? total.input_tokens ?? 0) || 0;
				const cached = Number(total.cachedInputTokens ?? total.cached_input_tokens ?? 0) || 0;
				const outTok = Number(total.outputTokens ?? total.output_tokens ?? 0) || 0;
				s.liveStats = {
					turns: 0,
					steps: 0,
					toolCalls: 0,
					tokens: {
						uncachedInputTokens: Math.max(0, totIn - cached),
						cacheReadTokens: cached,
						cacheWriteTokens: 0,
						outputTokens: outTok
					}
				};
			}
			return;
		}
		if (msg.method === "turn/plan/updated" || msg.method === "plan/updated") {
			s.tasks = parseTaskStepArray(params.plan ?? params.steps ?? params.entries ?? params.items);
			s.updatedAt = Date.now();
			this.emit(threadId, {
				type: "tasks",
				tasks: cloneTaskSteps(s.tasks),
				running: s.running
			});
			return;
		}
		if (msg.method === "item/started" || msg.method === "item/completed") {
			const item = params.item;
			if (!item) return;
			const typ = typeof item.type === "string" ? item.type : "";
			if (typ === "plan") {
				const structured = parseTaskStepArray(item.plan ?? item.steps ?? item.entries ?? item.items);
				const nextTasks = structured.length > 0 ? structured : typeof item.text === "string" ? parseChecklistMarkdown(item.text) : [];
				if (nextTasks.length > 0) {
					s.tasks = nextTasks;
					s.updatedAt = Date.now();
					this.emit(threadId, {
						type: "tasks",
						tasks: cloneTaskSteps(s.tasks),
						running: s.running
					});
				}
				return;
			}
			if (typ === "commandExecution" || typ === "fileChange" || typ === "mcpToolCall" || typ === "toolCall") {
				const done = msg.method === "item/completed";
				const statusRaw = typeof item.status === "string" ? item.status : "";
				const toolStatus = !done ? "running" : statusRaw === "failed" || statusRaw === "declined" ? "error" : "done";
				const toolName = typ === "commandExecution" ? "command" : typeof item.tool === "string" ? item.tool : typeof item.name === "string" ? item.name : typ;
				const toolInput = typeof item.command === "string" ? item.command.slice(0, 400) : item.arguments !== void 0 ? JSON.stringify(item.arguments).slice(0, 400) : "";
				const toolOutput = typeof item.aggregatedOutput === "string" ? item.aggregatedOutput.slice(0, 1200) : typeof item.output === "string" ? item.output.slice(0, 1200) : "";
				const live = ensureLiveAssistant();
				if (!live.tools) live.tools = [];
				const tid = typeof item.id === "string" ? item.id : `cx-live-${live.tools.length}`;
				const stMapped = toolStatus === "error" ? "err" : toolStatus === "done" ? "ok" : "run";
				const summary = (toolInput || toolOutput || toolName).slice(0, 200);
				const existing = live.tools.find((t) => t.id === tid);
				if (existing) {
					existing.name = toolName;
					if (summary) existing.summary = summary;
					existing.status = stMapped;
				} else live.tools.push({
					id: tid,
					name: toolName,
					summary,
					status: stMapped
				});
				const taskMut = applyTaskToolCall(s.tasks, toolName, item.arguments);
				if (taskMut.changed) {
					s.tasks = taskMut.tasks;
					this.emit(threadId, {
						type: "tasks",
						tasks: cloneTaskSteps(s.tasks),
						running: true
					});
				}
				this.emit(threadId, {
					type: "tool",
					toolId: tid,
					toolName,
					toolInput,
					toolOutput,
					toolStatus,
					running: true
				});
			}
			return;
		}
		if (msg.method === "turn/completed") {
			s.running = false;
			s.activeTurnId = "";
			s.liveAssistant = null;
			s.updatedAt = Date.now();
			const errObj = params.turn?.error;
			const hasErr = Boolean(errObj && typeof errObj.message === "string" && errObj.message.trim() !== "");
			if (!hasErr && s.tasks.length > 0) {
				s.tasks = settleTasksOnTurnEnd(s.tasks, true);
				this.emit(threadId, {
					type: "tasks",
					tasks: cloneTaskSteps(s.tasks),
					running: false
				});
			}
			if (hasErr) this.emit(threadId, {
				type: "error",
				error: String(errObj.message),
				running: false
			});
			this.emit(threadId, {
				type: "done",
				running: false
			});
			this.emitNotify(threadId, "done", hasErr ? "error" : "completed");
			return;
		}
		if (msg.method === "thread/name/updated") {
			const name = typeof params.name === "string" ? params.name.trim() : "";
			if (name) {
				s.title = name;
				patchExternalSessionMeta("codex", threadId, { title: name });
			}
			return;
		}
		if (msg.method === "thread/archived") {
			patchExternalSessionMeta("codex", threadId, { archived: true });
			return;
		}
		if (msg.method === "thread/unarchived") {
			patchExternalSessionMeta("codex", threadId, { archived: false });
			return;
		}
		if (msg.method === "thread/deleted") {
			this.runtime.delete(threadId);
			clearExternalSessionMeta("codex", threadId);
			return;
		}
		if (msg.method === "error") {
			const errMsg = typeof params.message === "string" ? params.message : params.error && typeof params.error.message === "string" ? String(params.error.message) : "Codex 运行出错";
			this.emit(threadId, {
				type: "error",
				error: errMsg,
				running: s.running
			});
		}
	}
	replyApproval(rpcId, decision) {
		try {
			this.writeFrame({
				jsonrpc: "2.0",
				id: rpcId,
				result: { decision }
			});
		} catch {}
	}
	async probe(force = false) {
		const cli = this.ensureCli(force);
		if (!cli) return {
			installed: false,
			version: "",
			binaryPath: "",
			error: "未检测到 codex 命令"
		};
		return {
			installed: true,
			version: await probeCliVersion(cli, force) || "installed",
			binaryPath: cli.displayPath
		};
	}
	mapThreadListItems(data, forcedArchived) {
		const rows = [];
		for (const item of data) {
			if (!item || typeof item !== "object") continue;
			const o = item;
			const rawId = typeof o.id === "string" ? o.id : "";
			if (!rawId) continue;
			const meta = getExternalSessionMeta("codex", rawId);
			if (meta.deleted) continue;
			const rt = this.getOrCreateRuntime(rawId);
			const nameStr = typeof o.name === "string" && o.name.trim() !== "" ? o.name.trim() : "";
			const preview = typeof o.preview === "string" ? o.preview.trim() : "";
			const title = meta.title || nameStr || preview.slice(0, 48) || "Codex 会话";
			const cwd = typeof o.cwd === "string" && o.cwd.trim() !== "" ? o.cwd : homedir();
			const updatedAt = tsMs(o.updatedAt ?? o.createdAt);
			const model = typeof o.model === "string" ? o.model : "";
			const provider = typeof o.modelProvider === "string" ? o.modelProvider : "codex";
			const stObj = o.status;
			const running = this.isRunning(rawId) || stObj?.type === "active";
			rt.cwd = cwd;
			rt.title = title;
			if (model) rt.model = model;
			if (updatedAt > 0 && (rt.updatedAt === 0 || updatedAt > rt.updatedAt)) rt.updatedAt = updatedAt;
			const effectiveUpdatedAt = rt.updatedAt > 0 ? rt.updatedAt : Date.now();
			const archived = meta.archived !== void 0 ? meta.archived : forcedArchived;
			rows.push({
				id: formatSessionId("codex", rawId),
				rawId,
				backend: "codex",
				title,
				cwd,
				updatedAt: effectiveUpdatedAt,
				running,
				asking: this.getAsk(rawId).pending !== null,
				archived,
				pinned: meta.pinned === true,
				preview: preview.slice(0, 120),
				model: model ? {
					provider,
					model,
					reasoningEffort: typeof o.reasoningEffort === "string" ? o.reasoningEffort : ""
				} : null
			});
		}
		return rows;
	}
	async listSessions(limit = 40, opts) {
		const includeArchived = opts?.includeArchived === true;
		const res = await this.request("thread/list", {
			limit,
			archived: false
		}, 15e3);
		const activeData = res && Array.isArray(res.data) ? res.data : [];
		const allMapped = this.mapThreadListItems(activeData, false);
		if (includeArchived) try {
			const archRes = await this.request("thread/list", {
				limit: Math.min(limit, 30),
				archived: true
			}, 15e3);
			const archData = archRes && Array.isArray(archRes.data) ? archRes.data : [];
			const seen = new Set(allMapped.map((r) => r.rawId));
			for (const r of this.mapThreadListItems(archData, true)) if (!seen.has(r.rawId)) allMapped.push(r);
		} catch {}
		const activeRows = allMapped.filter((r) => !r.archived).sort((a, b) => b.updatedAt - a.updatedAt);
		if (!includeArchived) return activeRows.slice(0, limit);
		const archivedRows = allMapped.filter((r) => r.archived === true).sort((a, b) => b.updatedAt - a.updatedAt);
		return [...activeRows.slice(0, limit), ...archivedRows.slice(0, Math.min(limit, 30))];
	}
	async getMessages(rawId, opts) {
		const rt = this.getOrCreateRuntime(rawId);
		const res = await this.request("thread/read", {
			threadId: rawId,
			includeTurns: true
		}, 2e4);
		const thread = res?.thread && typeof res.thread === "object" ? res.thread : {};
		if (typeof thread.cwd === "string" && thread.cwd) rt.cwd = thread.cwd;
		if (typeof thread.model === "string" && thread.model) rt.model = thread.model;
		const updatedAt = tsMs(thread.updatedAt ?? thread.createdAt) || Date.now();
		const mapped = mapTurnsToMessages(thread.turns, updatedAt);
		const all = mapped.messages;
		if (!rt.running && mapped.tasks.length > 0) rt.tasks = mapped.tasks;
		const tasks = rt.running && rt.tasks.length > 0 ? cloneTaskSteps(rt.tasks) : mapped.tasks.length > 0 ? mapped.tasks : cloneTaskSteps(rt.tasks);
		if (rt.running && rt.liveAssistant) {
			const live = rt.liveAssistant;
			const tail = all[all.length - 1];
			if (tail && tail.role === "assistant") {
				if (live.text.length > tail.text.length) tail.text = live.text;
				if ((live.thinking?.length ?? 0) > (tail.thinking?.length ?? 0)) tail.thinking = live.thinking;
				if ((live.tools?.length ?? 0) > (tail.tools?.length ?? 0)) tail.tools = live.tools?.map((t) => ({ ...t }));
			} else if (live.text || live.thinking || live.tools && live.tools.length > 0) all.push({
				...live,
				seq: all.length + 1,
				tools: live.tools?.map((t) => ({ ...t }))
			});
		}
		const lim = opts?.limit && opts.limit > 0 ? opts.limit : all.length;
		const start = Math.max(0, all.length - lim);
		this.refreshRolloutUsage(rt);
		const promptTokens = Math.max(rt.lastPromptTokens, rt.rolloutPromptTokens);
		const explicitWin = rt.contextWindow || rt.rolloutWindow;
		const context = buildContextUsage(promptTokens, rt.model || "codex", mapped.buckets, explicitWin);
		const baseTok = rt.liveStats?.tokens ?? rt.rolloutStats?.tokens ?? {
			uncachedInputTokens: 0,
			outputTokens: 0,
			cacheReadTokens: 0,
			cacheWriteTokens: 0
		};
		const stats = {
			turns: mapped.turnsCount,
			steps: Math.max(mapped.stepsCount, mapped.turnsCount),
			toolCalls: mapped.toolCallsCount,
			tokens: { ...baseTok }
		};
		return {
			messages: all.slice(start),
			total: all.length,
			hasMore: start > 0,
			model: rt.model || void 0,
			cwd: rt.cwd,
			running: rt.running,
			asking: rt.pendingAsk !== null,
			tasks,
			context,
			stats
		};
	}
	async createSession(cwd, opts) {
		const safeCwd = validateWorkingDir(cwd, true);
		const params = { cwd: safeCwd };
		if (opts?.model && opts.model.trim() !== "") params.model = opts.model.trim();
		const res = await this.request("thread/start", params, 2e4);
		const thread = res?.thread && typeof res.thread === "object" ? res.thread : res;
		const rawId = typeof thread?.id === "string" ? thread.id : "";
		if (!rawId) throw new Error("Codex thread/start 未返回线程 ID");
		const rt = this.getOrCreateRuntime(rawId);
		rt.cwd = safeCwd;
		rt.loaded = true;
		rt.title = opts?.title?.trim() || "Codex 新会话";
		rt.model = typeof thread.model === "string" ? thread.model : opts?.model ?? "";
		rt.updatedAt = Date.now();
		return {
			id: formatSessionId("codex", rawId),
			rawId,
			backend: "codex",
			title: rt.title,
			cwd: rt.cwd,
			updatedAt: rt.updatedAt,
			running: false,
			asking: false,
			model: rt.model ? {
				provider: "codex",
				model: rt.model,
				reasoningEffort: ""
			} : null
		};
	}
	async sendMessage(rawId, text, opts) {
		const rt = this.getOrCreateRuntime(rawId);
		if (opts?.cwd) rt.cwd = opts.cwd;
		if (rt.running) throw new Error("Codex 当前会话正在运行，请等待完成或先中断");
		if (!rt.loaded) try {
			await this.request("thread/resume", { threadId: rawId }, 2e4);
			rt.loaded = true;
		} catch {
			rt.loaded = true;
		}
		const input = [];
		if (text.trim() !== "") input.push({
			type: "text",
			text
		});
		if (opts?.images && opts.images.length > 0) for (const img of opts.images) {
			const url = img.data.startsWith("data:") ? img.data : `data:${img.mime || "image/jpeg"};base64,${img.data}`;
			input.push({
				type: "image",
				url
			});
		}
		if (input.length === 0) throw new Error("消息内容不能为空");
		const params = {
			threadId: rawId,
			input
		};
		const wantModel = opts?.model?.trim() || rt.model;
		if (wantModel) params.model = wantModel;
		rt.running = true;
		rt.liveAssistant = null;
		rt.updatedAt = Date.now();
		if (rt.title === "Codex 新会话" || rt.title === "Codex 会话") rt.title = text.trim().slice(0, 36) || rt.title;
		this.emit(rawId, {
			type: "status",
			running: true
		});
		try {
			const res = await this.request("turn/start", params, 3e4);
			const turn = res?.turn && typeof res.turn === "object" ? res.turn : {};
			if (typeof turn.id === "string") rt.activeTurnId = turn.id;
			return {
				ok: true,
				runId: rt.activeTurnId || `cx-${Date.now()}`,
				status: "started"
			};
		} catch (err) {
			rt.running = false;
			rt.activeTurnId = "";
			rt.liveAssistant = null;
			const msg = err instanceof Error ? err.message : String(err);
			this.emit(rawId, {
				type: "error",
				error: msg,
				running: false
			});
			this.emit(rawId, {
				type: "done",
				running: false
			});
			throw err;
		}
	}
	async abort(rawId) {
		this.bridgeBus?.cancelPendingApproval("codex", rawId);
		const rt = this.runtime.get(rawId);
		if (rt?.pendingAsk) {
			this.replyApproval(rt.pendingAsk.rpcId, "cancel");
			rt.pendingAsk = null;
			this.emit(rawId, {
				type: "ask",
				asking: false,
				ask: null
			});
		}
		try {
			const params = { threadId: rawId };
			if (rt?.activeTurnId) params.turnId = rt.activeTurnId;
			await this.request("turn/interrupt", params, 8e3);
		} catch {}
		if (rt) {
			rt.running = false;
			rt.activeTurnId = "";
			rt.liveAssistant = null;
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.emitNotify(rawId, "done", "interrupted");
		}
		return true;
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		try {
			await this.request("thread/name/set", {
				threadId: rawId,
				name: clean
			}, 1e4);
		} catch {}
		patchExternalSessionMeta("codex", rawId, { title: clean });
		const rt = this.runtime.get(rawId);
		if (rt) rt.title = clean;
		return true;
	}
	async archiveSession(rawId, archived) {
		try {
			await this.request(archived ? "thread/archive" : "thread/unarchive", { threadId: rawId }, 1e4);
		} catch {}
		patchExternalSessionMeta("codex", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("codex", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		await this.abort(rawId).catch(() => false);
		let rpcDeleted = false;
		try {
			await this.request("thread/delete", { threadId: rawId }, 12e3);
			rpcDeleted = true;
		} catch {
			const rollout = findCodexRolloutFile(rawId);
			if (rollout && existsSync(rollout)) try {
				rmSync(rollout, { force: true });
				rpcDeleted = true;
			} catch {}
		}
		this.runtime.delete(rawId);
		clearExternalSessionMeta("codex", rawId);
		if (!rpcDeleted) patchExternalSessionMeta("codex", rawId, { deleted: true });
		return true;
	}
	async forkSession(rawId) {
		const res = await this.request("thread/fork", {
			threadId: rawId,
			excludeTurns: true
		}, 15e3);
		const thread = res?.thread && typeof res.thread === "object" ? res.thread : res;
		const childId = typeof thread?.id === "string" ? thread.id.trim() : "";
		if (!childId) return "";
		const rt = this.getOrCreateRuntime(childId);
		rt.cwd = typeof thread.cwd === "string" && thread.cwd ? thread.cwd : this.runtime.get(rawId)?.cwd ?? homedir();
		rt.title = typeof thread.name === "string" && thread.name ? thread.name : `${this.runtime.get(rawId)?.title || "Codex 会话"} (分支)`;
		rt.updatedAt = Date.now();
		rt.loaded = true;
		return formatSessionId("codex", childId);
	}
	async compactSession(rawId) {
		try {
			await this.request("thread/compact/start", { threadId: rawId }, 2e4);
			return true;
		} catch {
			return false;
		}
	}
	subscribe(rawId, listener) {
		let set = this.listeners.get(rawId);
		if (!set) {
			set = /* @__PURE__ */ new Set();
			this.listeners.set(rawId, set);
		}
		set.add(listener);
		return () => {
			const s = this.listeners.get(rawId);
			if (!s) return;
			s.delete(listener);
			if (s.size === 0) this.listeners.delete(rawId);
		};
	}
	getAsk(rawId) {
		const rpcAsk = this.runtime.get(rawId)?.pendingAsk?.ask ?? null;
		if (rpcAsk) return { pending: rpcAsk };
		return { pending: this.bridgeBus?.getPendingApproval("codex", rawId) ?? null };
	}
	async answerAsk(rawId, askId, answers) {
		if (this.bridgeBus?.answerPendingApproval("codex", rawId, askId, answers)) return true;
		const rt = this.runtime.get(rawId);
		if (!rt?.pendingAsk) return false;
		if (askId && rt.pendingAsk.ask.askId !== askId) return false;
		const pending = rt.pendingAsk;
		rt.pendingAsk = null;
		const chosen = Object.values(answers)[0] ?? "";
		const decision = (pending.ask.questions[0]?.options.find((o) => o.label === chosen || o.value === chosen))?.value || "decline";
		this.replyApproval(pending.rpcId, decision);
		this.emit(rawId, {
			type: "ask",
			asking: false,
			ask: null
		});
		return true;
	}
	async listModels() {
		if (this.modelsCache && Date.now() - this.modelsCache.at < 300 * 1e3) return this.modelsCache.items;
		try {
			const res = await this.request("model/list", {}, 12e3);
			const data = res && Array.isArray(res.data) ? res.data : [];
			const items = [];
			for (const item of data) {
				if (!item || typeof item !== "object") continue;
				const o = item;
				if (o.hidden === true) continue;
				const id = typeof o.model === "string" ? o.model : typeof o.id === "string" ? o.id : "";
				if (!id) continue;
				items.push({
					id,
					name: typeof o.displayName === "string" && o.displayName ? o.displayName : id,
					provider: "codex",
					description: typeof o.description === "string" ? o.description : void 0
				});
			}
			this.modelsCache = {
				at: Date.now(),
				items
			};
			return items;
		} catch {
			return this.modelsCache?.items ?? [];
		}
	}
	async setModel(rawId, model) {
		const rt = this.getOrCreateRuntime(rawId);
		rt.model = model.trim();
		return true;
	}
	isRunning(rawId) {
		if (this.runtime.get(rawId)?.running === true) return true;
		return this.bridgeBus?.isSessionRunningViaBridge("codex", rawId) === true;
	}
	dispose() {
		if (this.idleTimer) {
			clearInterval(this.idleTimer);
			this.idleTimer = null;
		}
		this.stopProcess();
		this.runtime.clear();
		this.listeners.clear();
	}
};
//#endregion
//#region src/backends/custom-acp-backend.ts
/**
* 通用自定义 ACP 引擎驱动与常见 ACP 智能体预设模板：
* - 允许用户填写任意支持 ACP v1（JSON-RPC 2.0 over stdio）的 CLI 命令与参数零代码接入；
* - 内置 Gemini CLI / Qwen Code / Goose / Kimi CLI 等一键模板。
*/
const CUSTOM_ACP_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: false,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: false,
	archivePin: false,
	webConsole: false,
	renameSession: false,
	deleteSession: false
};
const ACP_AGENT_TEMPLATES = [
	{
		id: "gemini",
		label: "Gemini CLI",
		command: "gemini",
		args: ["--experimental-acp"],
		autoApprove: false,
		description: "Google Gemini 终端编程智能体（ACP 模式）"
	},
	{
		id: "qwen",
		label: "Qwen Code",
		command: "qwen",
		args: ["--acp"],
		autoApprove: false,
		description: "通义千问终端编程智能体（ACP 模式）"
	},
	{
		id: "goose",
		label: "Goose",
		command: "goose",
		args: ["acp"],
		autoApprove: false,
		description: "Block Goose 自主工程智能体（goose acp）"
	},
	{
		id: "kimi",
		label: "Kimi CLI",
		command: "kimi",
		args: ["acp"],
		autoApprove: false,
		description: "Moonshot Kimi 终端编程智能体（kimi acp）"
	}
];
function parseCliArgsInput(raw) {
	if (Array.isArray(raw)) return raw.map((x) => typeof x === "string" ? x.trim() : "").filter((x) => x.length > 0 && !x.includes("\0")).slice(0, 24);
	if (typeof raw !== "string") return [];
	const out = [];
	const re = /"([^"]*)"|'([^']*)'|(\S+)/g;
	let m;
	while ((m = re.exec(raw)) !== null) {
		const token = (m[1] ?? m[2] ?? m[3] ?? "").trim();
		if (token && !token.includes("\0")) {
			out.push(token);
			if (out.length >= 24) break;
		}
	}
	return out;
}
var CustomAcpBackend = class extends AcpSessionBackend {
	id;
	label;
	kind = "custom_acp";
	capabilities = CUSTOM_ACP_CAPABILITIES;
	spec;
	constructor(spec) {
		super();
		this.id = spec.id;
		this.label = spec.label;
		this.spec = {
			...spec,
			args: [...spec.args]
		};
	}
	autoApprovePermissions() {
		return this.spec.autoApprove === true;
	}
	autoInitForList() {
		return true;
	}
	resolveSpec(force = false) {
		const cli = resolveCustomExecutable(this.spec.command, force);
		if (!cli) return null;
		return {
			cli,
			args: [...this.spec.args]
		};
	}
	missingCliMessage() {
		return `电脑未检测到命令 ${this.spec.command}（请确认已安装并加入 PATH）`;
	}
};
//#endregion
//#region src/backends/deveco-backend.ts
const DEVECO_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: false,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: true,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const SERVE_IDLE_TTL_MS$1 = 900 * 1e3;
var DevecoBackend = class extends AcpSessionBackend {
	id = "deveco";
	label = "DevEco Code";
	capabilities = DEVECO_CAPABILITIES;
	bridgeBus = null;
	serveChild = null;
	serveBase = "";
	servePassword = "";
	serveStartPromise = null;
	serveLastUsedAt = 0;
	serveIdleTimer = null;
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	handleBridgeHookEvent(ev) {
		if (!ev.rawId) return;
		const cache = this.getOrCreateCache(ev.rawId, ev.cwd ? this.normalizeSessionCwd(ev.cwd) : homedir());
		cache.updatedAt = Date.now();
		if (ev.model) cache.model = ev.model;
		if (ev.isStop) {
			const wasRunning = cache.running;
			cache.running = false;
			const failed = ev.event.includes("failed") || Boolean(ev.error);
			const interrupted = ev.event.includes("interrupted");
			this.emit(ev.rawId, {
				type: "done",
				running: false
			});
			if (wasRunning || ev.event.startsWith("session.execution.")) this.emitNotify(ev.rawId, "done", failed ? "error" : interrupted ? "interrupted" : "completed");
			return;
		}
		if (ev.event === "permission.asked") {
			this.emitNotify(ev.rawId, "asking");
			return;
		}
		if (ev.event === "PreToolUse" && ev.toolName) {
			cache.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus: "running",
				running: true
			});
			return;
		}
		if (ev.event === "PostToolUse" && ev.toolName) {
			cache.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolStatus: ev.error ? "error" : "done",
				running: true
			});
			return;
		}
		cache.running = true;
		this.emit(ev.rawId, {
			type: "status",
			running: true
		});
	}
	handleBridgeApprovalChanged(rawId, ask) {
		this.emit(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
		if (ask !== null) this.emitNotify(rawId, "asking");
	}
	isRunning(rawId) {
		if (super.isRunning(rawId)) return true;
		return this.bridgeBus?.isSessionRunningViaBridge("deveco", rawId) === true;
	}
	getAsk(rawId) {
		const bridgeAsk = this.bridgeBus?.getPendingApproval("deveco", rawId) ?? null;
		if (bridgeAsk) return { pending: bridgeAsk };
		return super.getAsk(rawId);
	}
	async answerAsk(rawId, askId, answers) {
		if (this.bridgeBus?.answerPendingApproval("deveco", rawId, askId, answers)) return true;
		return await super.answerAsk(rawId, askId, answers);
	}
	resolveSpec(force = false) {
		const cli = resolveCliCommand("deveco", force);
		if (!cli) return null;
		return {
			cli,
			args: [
				"acp",
				"--pure",
				"--cwd",
				homedir()
			]
		};
	}
	missingCliMessage() {
		return "本机未检测到 deveco 命令（请先运行 npm install -g @deveco/deveco-code 并执行 deveco auth login）";
	}
	readExternalEndpointConfig() {
		const envUrl = (process.env.DEVECO_ACP_URL ?? "").trim();
		const envUser = (process.env.DEVECO_ACP_USERNAME ?? "").trim();
		const envPass = (process.env.DEVECO_ACP_PASSWORD ?? "").trim();
		if (envUrl && envUser && envPass) return {
			baseUrl: envUrl.replace(/\/+$/, ""),
			username: envUser,
			password: envPass
		};
		const cfgPath = join(dshHome(), "deveco-acp.json");
		if (!existsSync(cfgPath)) return null;
		try {
			const raw = JSON.parse(readFileSync(cfgPath, "utf8"));
			const url = typeof raw.url === "string" ? raw.url.trim() : "";
			const username = typeof raw.username === "string" ? raw.username.trim() : "";
			const password = typeof raw.password === "string" ? raw.password.trim() : "";
			if (url && username && password) return {
				baseUrl: url.replace(/\/+$/, ""),
				username,
				password
			};
		} catch {}
		return null;
	}
	authHeaderOf(username, password) {
		return `Basic ${Buffer.from(`${username}:${password}`, "utf8").toString("base64")}`;
	}
	stopServeDaemon() {
		if (this.serveChild) {
			killProcessTree$1(this.serveChild);
			this.serveChild = null;
		}
		this.serveBase = "";
		this.servePassword = "";
		this.serveStartPromise = null;
	}
	async ensureServeTarget() {
		const ext = this.readExternalEndpointConfig();
		if (ext) return {
			baseUrl: ext.baseUrl,
			authHeader: this.authHeaderOf(ext.username, ext.password)
		};
		if (this.serveBase && this.serveChild && this.serveChild.exitCode === null && !this.serveChild.killed) {
			this.serveLastUsedAt = Date.now();
			return {
				baseUrl: this.serveBase,
				authHeader: this.authHeaderOf("deveco", this.servePassword)
			};
		}
		if (this.serveStartPromise) {
			const base = await this.serveStartPromise;
			return base ? {
				baseUrl: base,
				authHeader: this.authHeaderOf("deveco", this.servePassword)
			} : null;
		}
		const spec = this.ensureSpec();
		if (!spec) return null;
		const startTask = new Promise((resolveBase) => {
			const password = randomBytes(24).toString("base64url");
			const child = spawnCli(spec.cli, [
				"serve",
				"--port",
				"0",
				"--hostname",
				"127.0.0.1",
				"--pure"
			], {
				cwd: homedir(),
				env: {
					DEVECO_SERVER_PASSWORD: password,
					OPENCODE_SERVER_PASSWORD: password
				}
			});
			this.serveChild = child;
			this.servePassword = password;
			this.serveLastUsedAt = Date.now();
			let settled = false;
			let buf = "";
			const finish = (base) => {
				if (settled) return;
				settled = true;
				clearTimeout(timer);
				if (!base) {
					killProcessTree$1(child);
					if (this.serveChild === child) {
						this.serveChild = null;
						this.serveBase = "";
					}
				} else this.serveBase = base;
				this.serveStartPromise = null;
				resolveBase(base);
			};
			const inspectChunk = (chunk) => {
				buf += chunk.toString("utf8");
				const m = /http:\/\/127\.0\.0\.1:(\d+)/i.exec(buf);
				if (m) finish(`http://127.0.0.1:${m[1]}`);
			};
			const timer = setTimeout(() => finish(null), 7e3);
			child.stdout?.on("data", inspectChunk);
			child.stderr?.on("data", inspectChunk);
			child.on("error", () => finish(null));
			child.on("exit", () => {
				if (this.serveChild === child) {
					this.serveChild = null;
					this.serveBase = "";
				}
				finish(null);
			});
			if (!this.serveIdleTimer) {
				this.serveIdleTimer = setInterval(() => {
					if (!Array.from(this.sessions.values()).some((s) => s.running) && this.serveChild && Date.now() - this.serveLastUsedAt > SERVE_IDLE_TTL_MS$1) this.stopServeDaemon();
				}, 6e4);
				this.serveIdleTimer.unref?.();
			}
		});
		this.serveStartPromise = startTask;
		const base = await startTask;
		return base ? {
			baseUrl: base,
			authHeader: this.authHeaderOf("deveco", this.servePassword)
		} : null;
	}
	async serveFetchJson(path, init) {
		const target = await this.ensureServeTarget();
		if (!target) return {
			ok: false,
			status: 503,
			data: null
		};
		this.serveLastUsedAt = Date.now();
		try {
			const headers = { authorization: target.authHeader };
			let bodyStr;
			if (init?.body !== void 0) {
				headers["content-type"] = "application/json";
				bodyStr = JSON.stringify(init.body);
			}
			const res = await fetch(`${target.baseUrl}${path}`, {
				method: init?.method ?? "GET",
				headers,
				body: bodyStr,
				signal: AbortSignal.timeout(init?.timeoutMs ?? 6e3)
			});
			const text = await res.text();
			let data = null;
			if (text.trim() !== "") try {
				data = JSON.parse(text);
			} catch {
				data = text;
			}
			return {
				ok: res.ok,
				status: res.status,
				data
			};
		} catch {
			return {
				ok: false,
				status: 502,
				data: null
			};
		}
	}
	async listSessions(limit = 40, opts) {
		const includeArchived = opts?.includeArchived === true;
		const rawItems = [];
		const serveRes = await this.serveFetchJson(`/session?limit=${String(Math.max(limit * 3, 80))}`);
		if (serveRes.ok && Array.isArray(serveRes.data)) {
			rawItems.push(...serveRes.data);
			const projRes = await this.serveFetchJson("/project");
			if (projRes.ok && Array.isArray(projRes.data)) {
				const dirs = [];
				for (const p of projRes.data) {
					if (!p || typeof p !== "object") continue;
					const wt = typeof p.worktree === "string" ? String(p.worktree).trim() : "";
					if (wt && !dirs.includes(wt)) dirs.push(wt);
				}
				const extraLists = await Promise.all(dirs.slice(0, 12).map((dir) => this.serveFetchJson(`/session?limit=${String(Math.max(limit, 30))}&directory=${encodeURIComponent(dir)}`)));
				for (const extra of extraLists) if (extra.ok && Array.isArray(extra.data)) rawItems.push(...extra.data);
			}
			const activeRows = [];
			const archivedRows = [];
			const seen = /* @__PURE__ */ new Set();
			const home = homedir();
			for (const raw of rawItems) {
				if (!raw || typeof raw !== "object") continue;
				const item = raw;
				const rawId = typeof item.id === "string" ? item.id.trim() : "";
				if (!rawId || seen.has(rawId)) continue;
				seen.add(rawId);
				const meta = getExternalSessionMeta("deveco", rawId);
				if (meta.deleted) continue;
				const timeObj = item.time && typeof item.time === "object" ? item.time : null;
				const nativeArchived = typeof timeObj?.archived === "number" && timeObj.archived > 0;
				const archived = meta.archived !== void 0 ? meta.archived : nativeArchived;
				if (archived && !includeArchived) continue;
				const rawTitle = typeof item.title === "string" && item.title.trim() !== "" ? item.title.trim() : this.defaultSessionTitle(false);
				const title = meta.title || rawTitle;
				const rawDir = typeof item.directory === "string" && item.directory.trim() !== "" ? this.normalizeSessionCwd(item.directory) : home;
				const updatedAt = typeof timeObj?.updated === "number" && timeObj.updated > 0 ? timeObj.updated : typeof timeObj?.created === "number" && timeObj.created > 0 ? timeObj.created : Date.now();
				const modelObj = item.model && typeof item.model === "object" ? item.model : null;
				const providerId = typeof modelObj?.providerID === "string" && modelObj.providerID ? modelObj.providerID : "deveco";
				const modelId = typeof modelObj?.id === "string" ? modelObj.id : "";
				const fullModel = modelId ? providerId !== "deveco" ? `${providerId}/${modelId}` : modelId : "";
				const cache = this.getOrCreateCache(rawId, rawDir, title);
				cache.title = title;
				cache.cwd = rawDir;
				if (updatedAt > 0) cache.updatedAt = updatedAt;
				if (fullModel && !cache.model) cache.model = fullModel;
				const row = {
					id: formatSessionId("deveco", rawId),
					rawId,
					backend: "deveco",
					title,
					cwd: rawDir,
					updatedAt: cache.updatedAt,
					running: this.isRunning(rawId),
					asking: this.getAsk(rawId).pending !== null,
					archived,
					pinned: meta.pinned === true,
					model: cache.model ? {
						provider: providerId,
						model: cache.model,
						reasoningEffort: ""
					} : null
				};
				if (archived) archivedRows.push(row);
				else activeRows.push(row);
			}
			for (const cache of this.sessions.values()) {
				if (seen.has(cache.rawId)) continue;
				const meta = getExternalSessionMeta("deveco", cache.rawId);
				if (meta.deleted) continue;
				const archived = meta.archived === true;
				if (archived && !includeArchived) continue;
				const row = {
					id: formatSessionId("deveco", cache.rawId),
					rawId: cache.rawId,
					backend: "deveco",
					title: meta.title || cache.title,
					cwd: cache.cwd,
					updatedAt: cache.updatedAt,
					running: this.isRunning(cache.rawId),
					asking: this.getAsk(cache.rawId).pending !== null,
					archived,
					pinned: meta.pinned === true,
					model: cache.model ? {
						provider: "deveco",
						model: cache.model,
						reasoningEffort: ""
					} : null
				};
				if (archived) archivedRows.push(row);
				else activeRows.push(row);
			}
			activeRows.sort((a, b) => b.updatedAt - a.updatedAt);
			archivedRows.sort((a, b) => b.updatedAt - a.updatedAt);
			return includeArchived ? [...activeRows.slice(0, limit), ...archivedRows.slice(0, Math.min(limit, 30))] : activeRows.slice(0, limit);
		}
		return (await super.listSessions(limit)).filter((row) => {
			const meta = getExternalSessionMeta("deveco", row.rawId);
			if (meta.deleted) return false;
			if (meta.title) row.title = meta.title;
			row.pinned = meta.pinned === true;
			row.archived = meta.archived === true;
			return includeArchived || !row.archived;
		});
	}
	async listViaCliFallback(limit) {
		const spec = this.ensureSpec();
		if (!spec) return [];
		return await new Promise((resolveList) => {
			let out = "";
			let done = false;
			const finish = (rows) => {
				if (done) return;
				done = true;
				clearTimeout(timer);
				resolveList(rows);
			};
			const child = spawnCli(spec.cli, [
				"session",
				"list",
				"--format",
				"json",
				"-n",
				String(limit)
			]);
			const timer = setTimeout(() => {
				killProcessTree$1(child);
				finish([]);
			}, 1e4);
			child.stdout?.on("data", (d) => {
				out += d.toString("utf8");
			});
			child.on("error", () => finish([]));
			child.on("exit", () => {
				try {
					const parsed = JSON.parse(out.trim());
					if (Array.isArray(parsed)) {
						finish(parsed.filter((x) => x !== null && typeof x === "object"));
						return;
					}
				} catch {}
				finish([]);
			});
		});
	}
	async listModelsViaCliFallback() {
		const serveRes = await this.serveFetchJson("/config/providers");
		if (serveRes.ok && serveRes.data && typeof serveRes.data === "object") {
			const root = serveRes.data;
			const providers = Array.isArray(root.providers) ? root.providers : [];
			const out = [];
			const seen = /* @__PURE__ */ new Set();
			for (const p of providers) {
				if (!p || typeof p !== "object") continue;
				const po = p;
				const pid = typeof po.id === "string" && po.id ? po.id : "deveco";
				const pName = typeof po.name === "string" && po.name ? po.name : pid;
				const modelsRaw = po.models;
				const modelEntries = Array.isArray(modelsRaw) ? modelsRaw.filter((x) => x !== null && typeof x === "object") : modelsRaw && typeof modelsRaw === "object" ? Object.entries(modelsRaw).map(([k, v]) => v && typeof v === "object" ? {
					id: k,
					...v
				} : { id: k }) : [];
				for (const m of modelEntries) {
					const mid = typeof m.id === "string" ? m.id : "";
					if (!mid) continue;
					const fullId = `${pid}/${mid}`;
					if (seen.has(fullId)) continue;
					seen.add(fullId);
					const mName = typeof m.name === "string" && m.name ? `${m.name} (${pName})` : fullId;
					const limitObj = m.limit && typeof m.limit === "object" ? m.limit : null;
					const ctxLimit = Number(limitObj?.context ?? 0);
					if (Number.isFinite(ctxLimit) && ctxLimit > 0) {
						registerModelContextWindow(fullId, ctxLimit);
						registerModelContextWindow(mid, ctxLimit);
					}
					out.push({
						id: fullId,
						name: mName,
						provider: pid
					});
				}
			}
			if (out.length > 0) return out;
		}
		const spec = this.ensureSpec();
		if (!spec) return [];
		return await new Promise((resolveModels) => {
			let out = "";
			let done = false;
			const finish = (items) => {
				if (done) return;
				done = true;
				clearTimeout(timer);
				resolveModels(items);
			};
			const child = spawnCli(spec.cli, ["models"]);
			const timer = setTimeout(() => {
				killProcessTree$1(child);
				finish([]);
			}, 8e3);
			child.stdout?.on("data", (d) => {
				out += d.toString("utf8");
			});
			child.on("error", () => finish([]));
			child.on("exit", () => {
				const items = [];
				for (const line of out.split(/\r?\n/)) {
					const id = line.trim();
					if (!id || id.includes(" ") || !id.includes("/")) continue;
					const [prov] = id.split("/");
					items.push({
						id,
						name: id,
						provider: prov || "deveco"
					});
				}
				finish(items);
			});
		});
	}
	async abort(rawId) {
		this.bridgeBus?.cancelPendingApproval("deveco", rawId);
		this.serveFetchJson(`/session/${encodeURIComponent(rawId)}/abort`, {
			method: "POST",
			body: {}
		});
		return await super.abort(rawId);
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, {
			method: "PATCH",
			body: { title: clean }
		});
		patchExternalSessionMeta("deveco", rawId, { title: clean });
		const cache = this.sessions.get(rawId);
		if (cache) cache.title = clean;
		return true;
	}
	async archiveSession(rawId, archived) {
		await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, {
			method: "PATCH",
			body: { time: { archived: archived ? Date.now() : 0 } }
		});
		patchExternalSessionMeta("deveco", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("deveco", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		await this.abort(rawId).catch(() => false);
		if (!(await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, { method: "DELETE" })).ok) {
			const spec = this.ensureSpec();
			if (spec) await new Promise((resolveDel) => {
				const child = spawnCli(spec.cli, [
					"session",
					"delete",
					rawId
				]);
				const timer = setTimeout(() => {
					killProcessTree$1(child);
					resolveDel();
				}, 6e3);
				child.on("exit", () => {
					clearTimeout(timer);
					resolveDel();
				});
				child.on("error", () => {
					clearTimeout(timer);
					resolveDel();
				});
			});
		}
		this.sessions.delete(rawId);
		patchExternalSessionMeta("deveco", rawId, {
			deleted: true,
			pinned: false,
			archived: false
		});
		return true;
	}
	async forkSession(rawId) {
		const res = await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}/fork`, {
			method: "POST",
			body: {},
			timeoutMs: 1e4
		});
		if (!res.ok || !res.data || typeof res.data !== "object") return "";
		const data = res.data;
		const childId = typeof data.id === "string" ? data.id.trim() : "";
		if (!childId) return "";
		const title = typeof data.title === "string" && data.title.trim() !== "" ? data.title.trim() : `${this.sessions.get(rawId)?.title || "DevEco Code 会话"} (分支)`;
		const dir = typeof data.directory === "string" && data.directory.trim() !== "" ? this.normalizeSessionCwd(data.directory) : this.sessions.get(rawId)?.cwd || homedir();
		const cache = this.getOrCreateCache(childId, dir, title);
		cache.updatedAt = Date.now();
		return formatSessionId("deveco", childId);
	}
	dispose() {
		if (this.serveIdleTimer) {
			clearInterval(this.serveIdleTimer);
			this.serveIdleTimer = null;
		}
		this.stopServeDaemon();
		super.dispose();
	}
};
//#endregion
//#region src/outbox.ts
/**
* 统一发消息核心、per-session 异步互斥锁、宿主待发队列读写（含编辑保图）与幂等重放缓存。
*/
const MAX_UPLOAD_BYTES = 36 << 20;
const IMAGE_TYPES = /* @__PURE__ */ new Set([
	"image/png",
	"image/jpeg",
	"image/webp",
	"image/gif"
]);
/**
* Per-session 异步队列互斥锁：包裹同一会话的发送、入队、重排、编辑、删除与插队，
* 杜绝并发 `reorder` / `edit` / `send` 交叉读写宿主队列导致丢项或乱序。
*/
const sessionLocks = /* @__PURE__ */ new Map();
async function withSessionLock(sessionId, fn) {
	const prev = sessionLocks.get(sessionId) ?? Promise.resolve();
	let release;
	const gate = new Promise((resolve) => {
		release = resolve;
	});
	const chained = prev.then(() => gate, () => gate);
	sessionLocks.set(sessionId, chained);
	await prev.catch(() => void 0);
	try {
		return await fn();
	} finally {
		release();
		if (sessionLocks.get(sessionId) === chained) sessionLocks.delete(sessionId);
	}
}
/** 根据会话当前是否运行决定有效投递模式（空闲会话一律走 `steer` 启动新轮次）。 */
async function pickMode(ctl, sessionId, requested) {
	let known = false;
	let running = false;
	try {
		const listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(15e3)));
		for (const row of projectSessions(listed)) if (row.id === sessionId) {
			known = true;
			running = row.running === true;
			break;
		}
	} catch {}
	return {
		mode: running ? requested : "steer",
		running,
		known
	};
}
/** 读取宿主指定会话的状态快照。 */
async function hostState(ctl, sessionId) {
	if (!ctl || typeof ctl.state !== "function") return null;
	try {
		return await Promise.resolve(ctl.state({ sessionId }, AbortSignal.timeout(8e3)));
	} catch {
		return null;
	}
}
/** 读取宿主当前排队中的消息项列表。 */
async function hostQueued(ctl, sessionId) {
	const st = await hostState(ctl, sessionId);
	return (st && Array.isArray(st.queue) ? st.queue : []).filter((it) => it !== null && typeof it === "object" && it.placement === "queued");
}
function hostText(it) {
	return (it && Array.isArray(it.content) ? it.content : []).filter((p) => p !== null && typeof p === "object" && p.type === "text").map((p) => String(p.text ?? "")).join(" ").trim();
}
/** 从排队消息的图片块（内联 base64 或 DSH 0.3/0.4 持久化 attachment 引用）提取元数据与 Base64 载荷。 */
function extractQueuedImagePayload(part) {
	if (part === null || typeof part !== "object") return null;
	const p = part;
	if (p.type !== "image") return null;
	const source = p.source !== null && typeof p.source === "object" ? p.source : {};
	const att = p.attachment !== null && typeof p.attachment === "object" ? p.attachment : {};
	const mediaType = String(p.mediaType ?? source.media_type ?? att.mediaType ?? "image/png");
	const name = String(p.name ?? att.name ?? "");
	let rawData = typeof p.data === "string" ? p.data : typeof source.data === "string" ? source.data : "";
	if (rawData.startsWith("data:")) {
		const comma = rawData.indexOf(",");
		rawData = comma >= 0 ? rawData.slice(comma + 1) : "";
	}
	if (rawData === "") {
		const rawId = String(att.attachmentId ?? "");
		const digest = (rawId.startsWith("sha256:") ? rawId.slice(7) : rawId).toLowerCase();
		if (/^[0-9a-f]{8,128}$/.test(digest)) try {
			rawData = readFileSync(join(dshHome(), "attachments", "v1", "objects", digest.slice(0, 2), digest)).toString("base64");
		} catch {
			rawData = "";
		}
	}
	return {
		mediaType,
		name,
		base64: rawData
	};
}
/**
* 将宿主队列项中的 `content`（可能包含 DSH 0.3/0.4 持久化 `attachment` 图片引用）
* 还原为 `sessionController.prompt` 可接受的 `PromptContentPart[]`。
*/
async function rehydrateQueueContentForPrompt(ctl, parts) {
	const out = [];
	for (const part of parts) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type === "text") {
			out.push({
				type: "text",
				text: String(p.text ?? "")
			});
			continue;
		}
		if (p.type === "image") {
			const extracted = extractQueuedImagePayload(p);
			let base64 = extracted?.base64 ?? "";
			const mediaType = extracted?.mediaType ?? "image/png";
			const name = extracted?.name ?? "";
			if (base64 === "" && p.attachment !== null && typeof p.attachment === "object" && ctl && typeof ctl.attachment === "function") try {
				const fetched = await Promise.resolve(ctl.attachment({ attachment: p.attachment }));
				if (typeof fetched?.data === "string") base64 = fetched.data;
			} catch {}
			if (base64 !== "") {
				const nextImg = {
					type: "image",
					mediaType,
					data: base64
				};
				if (name !== "") nextImg.name = name;
				out.push(nextImg);
				continue;
			}
		}
		out.push(p);
	}
	return out;
}
function hostImages(it) {
	const parts = it && Array.isArray(it.content) ? it.content : [];
	const out = [];
	for (const p of parts) {
		const img = extractQueuedImagePayload(p);
		if (img === null) continue;
		const thumb = out.length < 4 && img.base64 !== "" && img.base64.length <= 22e4 ? `data:${img.mediaType};base64,${img.base64}` : "";
		const rec = { mediaType: img.mediaType };
		if (img.name !== "") rec.name = img.name;
		if (thumb !== "") rec.thumb = thumb;
		out.push(rec);
	}
	return out;
}
/** 构造返回给手机端的待发送队列视图。 */
async function hostQueueView(ctl, sessionId) {
	return (await hostQueued(ctl, sessionId)).map((it, i) => ({
		id: String(it.id),
		text: hostText(it),
		at: 0,
		index: i + 1,
		images: hostImages(it)
	}));
}
/** 向宿主排队区压入一条待发送消息并返回新生成的队列项 ID。 */
async function hostEnqueue(ctl, sessionId, content) {
	const before = new Set((await hostQueued(ctl, sessionId)).map((x) => String(x.id)));
	await Promise.resolve(ctl.prompt({
		requestId: randomBytes(16).toString("hex"),
		sessionId,
		mode: "queue",
		content
	}, AbortSignal.timeout(3e4)));
	const fresh = (await hostQueued(ctl, sessionId)).find((x) => !before.has(String(x.id)));
	return fresh === void 0 ? "" : String(fresh.id);
}
/** 调用宿主 `updateQueue` 修改、移除或插队执行一条排队项。 */
async function hostMutate(ctl, sessionId, itemId, action) {
	if (!ctl || typeof ctl.updateQueue !== "function") return false;
	try {
		await Promise.resolve(ctl.updateQueue({
			sessionId,
			itemId,
			action
		}, AbortSignal.timeout(2e4)));
		return true;
	} catch {
		return false;
	}
}
/**
* 构造排队项编辑后的 `content`：保留原排队项中所有非 `text` 内容块（如图片/文件 part），
* 仅替换文本块，避免编辑文字时丢失已附带的图片或附件。
*/
async function buildEditedQueueContent(ctl, sessionId, itemId, newText, prelisted) {
	const existing = (prelisted ?? await hostQueued(ctl, sessionId)).find((x) => String(x.id) === itemId);
	const oldParts = existing && Array.isArray(existing.content) ? existing.content : [];
	const nextContent = [];
	let placedText = false;
	for (const part of oldParts) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type === "text") {
			if (!placedText) {
				nextContent.push({
					type: "text",
					text: newText
				});
				placedText = true;
			}
		} else nextContent.push(p);
	}
	if (!placedText) nextContent.unshift({
		type: "text",
		text: newText
	});
	return nextContent;
}
/**
* 编辑一条待发送排队项（保留附带的图片块与原队列顺序）：
* - 纯文本或旧版宿主优先走单步 `updateQueue({ kind: 'edit', content })`；
* - DSH 0.4.0+ 对含图片的 `updateQueue(edit)` 抛 `QUEUE_EDIT_NON_TEXT` 时，
*   先完整预检还原全部排队项附件字节，再按原顺序移除并重入队，确保零丢项、保图且顺序不变。
*/
async function hostEditQueueItem(ctl, sessionId, itemId, newText) {
	const listed = await hostQueued(ctl, sessionId);
	const targetIdx = listed.findIndex((x) => String(x.id) === itemId);
	if (targetIdx < 0) return {
		ok: false,
		itemId
	};
	const content = await buildEditedQueueContent(ctl, sessionId, itemId, newText, listed);
	if (await hostMutate(ctl, sessionId, itemId, {
		kind: "edit",
		content
	})) return {
		ok: true,
		itemId
	};
	if (!content.some((b) => b.type !== "text") || !ctl || typeof ctl.prompt !== "function") return {
		ok: false,
		itemId
	};
	const prepared = [];
	for (let i = 0; i < listed.length; i += 1) {
		const it = listed[i];
		const parts = await rehydrateQueueContentForPrompt(ctl, i === targetIdx ? content : it && Array.isArray(it.content) ? it.content : []);
		if (parts.length === 0) return {
			ok: false,
			itemId
		};
		if (parts.some((part) => part.type === "image" && (typeof part.data !== "string" || part.data.length === 0))) return {
			ok: false,
			itemId
		};
		prepared.push({
			isTarget: i === targetIdx,
			parts
		});
	}
	for (const it of listed) if (!await hostMutate(ctl, sessionId, String(it.id), { kind: "remove" })) return {
		ok: false,
		itemId
	};
	let nextTargetId = itemId;
	for (const row of prepared) {
		const newId = await hostEnqueue(ctl, sessionId, row.parts);
		if (row.isTarget && newId !== "") nextTargetId = newId;
	}
	return {
		ok: true,
		itemId: nextTargetId
	};
}
/** 校验并构造图片消息块列表。 */
function parseImageParts(raw, requireNonEmpty) {
	if (requireNonEmpty && raw.length === 0) throw new HttpError(400, "images is empty");
	if (raw.length > 9) throw new HttpError(400, `at most ${String(9)} images per request`);
	const parts = [];
	let bytes = 0;
	for (const item of raw) {
		if (item === null || typeof item !== "object") throw new HttpError(400, "each image must be an object");
		const img = item;
		const mediaType = String(img.mediaType ?? "").toLowerCase();
		if (!IMAGE_TYPES.has(mediaType)) throw new HttpError(400, `unsupported image type: ${mediaType}`);
		const data = String(img.data ?? "");
		if (data.length === 0) throw new HttpError(400, "image data is empty");
		bytes += Math.floor(data.length * 3 / 4);
		const part = {
			type: "image",
			mediaType,
			data
		};
		const name = String(img.name ?? "").trim().slice(0, 80);
		if (name !== "") part.name = name;
		parts.push(part);
	}
	return {
		parts,
		bytes
	};
}
/** 将手机上传的附件落盘到 `<dshHome>/mobile-uploads/<YYYYMMDD>/` 并返回说明文本。 */
async function saveMobileFiles(raw, requireNonEmpty = false) {
	if (requireNonEmpty && raw.length === 0) throw new HttpError(400, "files is empty");
	if (raw.length > 9) throw new HttpError(400, `at most ${String(9)} files per request`);
	const saved = [];
	if (raw.length === 0) return {
		saved,
		bytes: 0,
		text: ""
	};
	const stamp = /* @__PURE__ */ new Date();
	const day = `${String(stamp.getFullYear())}${String(stamp.getMonth() + 1).padStart(2, "0")}${String(stamp.getDate()).padStart(2, "0")}`;
	const dir = join(dshHome(), "mobile-uploads", day);
	await mkdir(dir, { recursive: true });
	let bytes = 0;
	for (const item of raw) {
		if (item === null || typeof item !== "object") throw new HttpError(400, "each file must be an object");
		const f = item;
		const data = String(f.data ?? "");
		if (data.length === 0) throw new HttpError(400, "file data is empty");
		const safe = String(f.name ?? "file").replace(/[\\/:*?"<>|\u0000-\u001f]/g, "_").trim().slice(0, 120) || "file";
		const target = join(dir, `${String(Date.now())}-${randomBytes(2).toString("hex")}-${safe}`);
		const buf = Buffer.from(data, "base64");
		await writeFile(target, buf);
		bytes += buf.length;
		saved.push({
			name: safe,
			path: target,
			bytes: buf.length
		});
	}
	const lines = saved.map((s) => `- ${String(s.path)}`);
	return {
		saved,
		bytes,
		text: `已保存到这台机器：\n${lines.join("\n")}`
	};
}
/**
* 统一发消息核心函数：供 `/send`、`/images`、`/files`、`/outbox` 共同复用，
* 内部加 `withSessionLock(sessionId)` 保证同一会话投递与队列读取的串行一致性。
*/
async function dispatchSessionMessage(ctl, sessionId, content, requestedMode, timeoutMs, logFile, logTag) {
	return withSessionLock(sessionId, async () => {
		const { mode, running, known } = await pickMode(ctl, sessionId, requestedMode);
		if (mode === "queue" && running) {
			const itemId = await hostEnqueue(ctl, sessionId, content);
			const queue = await hostQueueView(ctl, sessionId);
			await record(logFile, `200 POST ${logTag} session=${sessionId} mode=queue host=${itemId} parts=${String(content.length)}`);
			return {
				queued: true,
				mode: "queue",
				running: true,
				known,
				item: itemId,
				queue,
				result: null
			};
		}
		const result = await Promise.resolve(ctl.prompt({
			requestId: randomBytes(16).toString("hex"),
			sessionId,
			mode,
			content
		}, AbortSignal.timeout(timeoutMs)));
		await record(logFile, `200 POST ${logTag} session=${sessionId} mode=${mode} busy=${String(running)} known=${String(known)} parts=${String(content.length)}`);
		return {
			queued: false,
			mode,
			running,
			known,
			item: "",
			queue: [],
			result: result ?? null
		};
	});
}
function createIdempotencyStore() {
	const replay = /* @__PURE__ */ new Map();
	const inflight = /* @__PURE__ */ new Map();
	const inflightBusy = (key) => {
		const at = inflight.get(key);
		if (at === void 0) return false;
		if (Date.now() - at > 12e4) {
			inflight.delete(key);
			return false;
		}
		return true;
	};
	const inflightHold = (res, key) => {
		inflight.set(key, Date.now());
		res.on("finish", () => inflight.delete(key));
	};
	const replayGet = (key) => {
		const hit = replay.get(key);
		if (hit === void 0) return null;
		if (Date.now() - hit.at > 600 * 1e3) {
			replay.delete(key);
			return null;
		}
		return hit;
	};
	const replayPut = (key, status, body, route, hash) => {
		if (key === "" || status < 200 || status >= 300) return;
		const text = typeof body === "string" ? body : JSON.stringify(body);
		replay.delete(key);
		replay.set(key, {
			at: Date.now(),
			status,
			text,
			route,
			hash
		});
		while (replay.size > 200) {
			const first = replay.keys().next().value;
			if (first === void 0) break;
			replay.delete(first);
		}
	};
	const replayHit = (req, res, route, hash) => {
		const key = String(req.headers["idempotency-key"] ?? "");
		if (key === "") return false;
		const hit = replayGet(key);
		if (hit === null) return false;
		if (hit.route !== route || hit.hash !== hash) {
			send(res, 409, { error: "idempotency key reused with a different request" });
			return true;
		}
		res.writeHead(hit.status, {
			"content-type": "application/json; charset=utf-8",
			"content-length": String(Buffer.byteLength(hit.text)),
			"access-control-allow-origin": "*",
			"cache-control": "no-store",
			"x-idempotent-replay": "1"
		});
		res.end(hit.text);
		return true;
	};
	return {
		replayHit,
		inflightBusy,
		inflightHold,
		replayPut
	};
}
//#endregion
//#region src/backends/openclaw-store.ts
/**
* OpenClaw 本地状态目录与会话转录读取器（零外部依赖、只读磁盘、mtime+size 增量缓存）：
* - 读取 `~/.openclaw/openclaw.json`（兼容 JSON5 注释与尾随逗号），提取网关端口、默认工作区与模型目录；
* - 扫描 `~/.openclaw/agents/<agentId>/sessions/sessions.json` 与 `<sessionId>.jsonl`，
*   提取跨渠道会话列表（主会话 / WebChat / Telegram / 飞书 / Discord 等）、真实时间戳、最近摘要与完整对话历史；
* - 结合真实 `usage` / `totalTokens` / `contextTokens` 构造统一上下文窗口构成明细（`ContextUsage`）与累计统计（`SessionStats`）。
*/
const MAX_JSONL_BYTES = 16 * 1024 * 1024;
const TRANSCRIPT_CACHE_CAP = 64;
const transcriptCache = /* @__PURE__ */ new Map();
function openClawStateDir() {
	const custom = (process.env.OPENCLAW_STATE_DIR ?? "").trim();
	if (custom) return custom;
	return join(homedir(), ".openclaw");
}
function openClawConfigPath() {
	const custom = (process.env.OPENCLAW_CONFIG_PATH ?? "").trim();
	if (custom) return custom;
	return join(openClawStateDir(), "openclaw.json");
}
/**
* 轻量容错解析 JSON5 / JSON（支持 `//`、`/* *\/` 注释、单引号键/字符串与尾随逗号），
* 不引入外部解析依赖，失败时返回 null。
*/
function parseLooseJson(raw) {
	const trimmed = raw.trim();
	if (!trimmed) return null;
	try {
		const parsed = JSON.parse(trimmed);
		return parsed && typeof parsed === "object" && !Array.isArray(parsed) ? parsed : null;
	} catch {}
	let out = "";
	let inStr = null;
	let escaped = false;
	for (let i = 0; i < trimmed.length; i++) {
		const ch = trimmed[i];
		const next = i + 1 < trimmed.length ? trimmed[i + 1] : "";
		if (inStr !== null) {
			if (escaped) {
				out += ch;
				escaped = false;
				continue;
			}
			if (ch === "\\") {
				out += ch;
				escaped = true;
				continue;
			}
			if (ch === inStr) {
				out += "\"";
				inStr = null;
				continue;
			}
			if (inStr === "'" && ch === "\"") {
				out += "\\\"";
				continue;
			}
			out += ch;
			continue;
		}
		if (ch === "/" && next === "/") {
			while (i < trimmed.length && trimmed[i] !== "\n") i++;
			out += "\n";
			continue;
		}
		if (ch === "/" && next === "*") {
			i += 2;
			while (i + 1 < trimmed.length && !(trimmed[i] === "*" && trimmed[i + 1] === "/")) i++;
			i++;
			continue;
		}
		if (ch === "\"" || ch === "'") {
			inStr = ch;
			out += "\"";
			continue;
		}
		out += ch;
	}
	const normalized = out.replace(/([{,]\s*)([A-Za-z_$][A-Za-z0-9_$-]*)(\s*:)/g, "$1\"$2\"$3").replace(/,(\s*[}\]])/g, "$1");
	try {
		const parsed = JSON.parse(normalized);
		return parsed && typeof parsed === "object" && !Array.isArray(parsed) ? parsed : null;
	} catch {
		return null;
	}
}
function expandHome(p) {
	const clean = p.trim();
	if (!clean) return "";
	if (clean === "~") return homedir();
	if (clean.startsWith("~/") || clean.startsWith("~\\")) return join(homedir(), clean.slice(2));
	return clean;
}
function parseTimestampMs(raw) {
	if (typeof raw === "number" && Number.isFinite(raw) && raw > 0) return raw < 0xe8d4a51000 ? Math.round(raw * 1e3) : Math.round(raw);
	if (typeof raw === "string" && raw.trim() !== "") {
		const asNum = Number(raw);
		if (Number.isFinite(asNum) && asNum > 0) return asNum < 0xe8d4a51000 ? Math.round(asNum * 1e3) : Math.round(asNum);
		const ms = Date.parse(raw);
		if (Number.isFinite(ms) && ms > 0) return ms;
	}
	return 0;
}
function splitProviderModel(raw) {
	const s = raw.trim();
	if (!s) return {
		provider: "openclaw",
		model: ""
	};
	const idx = s.indexOf("/");
	if (idx > 0 && idx < s.length - 1) return {
		provider: s.slice(0, idx),
		model: s
	};
	return {
		provider: "openclaw",
		model: s
	};
}
/** 读取 `~/.openclaw/openclaw.json` 中的网关端口、工作区与配置模型目录。 */
function readOpenClawConfig() {
	const stateDir = openClawStateDir();
	const cfgPath = openClawConfigPath();
	const info = {
		stateDir,
		gatewayPort: 18789,
		defaultWorkspace: join(stateDir, "workspace"),
		agentWorkspaces: {},
		defaultModel: "",
		models: []
	};
	const envPort = Number(process.env.OPENCLAW_GATEWAY_PORT ?? "");
	if (Number.isFinite(envPort) && envPort > 0 && envPort < 65536) info.gatewayPort = Math.floor(envPort);
	if (!existsSync(cfgPath)) return info;
	try {
		const cfg = parseLooseJson(readFileSync(cfgPath, "utf8"));
		if (!cfg) return info;
		const gw = cfg.gateway && typeof cfg.gateway === "object" ? cfg.gateway : null;
		if (gw && typeof gw.port === "number" && gw.port > 0 && gw.port < 65536) info.gatewayPort = Math.floor(gw.port);
		const agents = cfg.agents && typeof cfg.agents === "object" ? cfg.agents : null;
		const defaults = agents?.defaults && typeof agents.defaults === "object" ? agents.defaults : null;
		if (typeof defaults?.workspace === "string" && defaults.workspace.trim() !== "") info.defaultWorkspace = expandHome(defaults.workspace);
		if (typeof defaults?.model === "string" && defaults.model.trim() !== "") info.defaultModel = defaults.model.trim();
		else if (defaults?.model && typeof defaults.model === "object") {
			const mObj = defaults.model;
			if (typeof mObj.primary === "string" && mObj.primary.trim() !== "") info.defaultModel = mObj.primary.trim();
		}
		const seenModels = /* @__PURE__ */ new Set();
		const pushModel = (idRaw, nameRaw, providerRaw) => {
			const id = idRaw.trim();
			if (!id || seenModels.has(id)) return;
			seenModels.add(id);
			const split = splitProviderModel(id);
			const provider = (providerRaw ?? "").trim() || split.provider;
			info.models.push({
				id,
				name: (nameRaw ?? "").trim() || id,
				provider
			});
		};
		if (info.defaultModel) pushModel(info.defaultModel);
		if (defaults?.models && typeof defaults.models === "object" && !Array.isArray(defaults.models)) for (const [k, v] of Object.entries(defaults.models)) {
			const alias = v && typeof v === "object" && typeof v.alias === "string" ? String(v.alias) : "";
			pushModel(k, alias ? `${alias} (${k})` : k);
		}
		if (Array.isArray(agents?.list)) for (const item of agents.list) {
			if (!item || typeof item !== "object") continue;
			const a = item;
			const aid = typeof a.id === "string" ? a.id.trim() : "";
			const ws = typeof a.workspace === "string" ? expandHome(a.workspace) : "";
			if (aid && ws) info.agentWorkspaces[aid] = ws;
			if (typeof a.model === "string" && a.model.trim() !== "") pushModel(a.model);
			else if (a.model && typeof a.model === "object") {
				const pm = a.model.primary;
				if (typeof pm === "string" && pm.trim() !== "") pushModel(pm);
			}
		}
		const modelsCfg = cfg.models && typeof cfg.models === "object" ? cfg.models : null;
		const providers = modelsCfg?.providers && typeof modelsCfg.providers === "object" ? modelsCfg.providers : null;
		if (providers) for (const [provId, provVal] of Object.entries(providers)) {
			if (!provVal || typeof provVal !== "object") continue;
			const list = provVal.models;
			if (!Array.isArray(list)) continue;
			for (const item of list) if (typeof item === "string") pushModel(item.includes("/") ? item : `${provId}/${item}`, item, provId);
			else if (item && typeof item === "object") {
				const mo = item;
				const mid = typeof mo.id === "string" ? mo.id.trim() : "";
				if (!mid) continue;
				const fullId = mid.includes("/") ? mid : `${provId}/${mid}`;
				const mname = typeof mo.name === "string" && mo.name.trim() !== "" ? mo.name.trim() : fullId;
				const ctxWin = Number(mo.contextWindow ?? mo.context_window ?? 0);
				if (Number.isFinite(ctxWin) && ctxWin > 0) registerModelContextWindow(fullId, ctxWin);
				pushModel(fullId, mname, provId);
			}
		}
	} catch {}
	return info;
}
function readableSessionTitle(key, agentId, entry) {
	const label = typeof entry?.label === "string" ? entry.label.trim() : "";
	if (label) return label;
	const displayName = typeof entry?.displayName === "string" ? entry.displayName.trim() : "";
	if (displayName) return displayName;
	const origin = entry?.origin && typeof entry.origin === "object" ? entry.origin : null;
	const originLabel = typeof origin?.label === "string" ? origin.label.trim() : "";
	if (originLabel) return originLabel;
	if (key === `agent:${agentId}:main` || key === "main") return agentId === "main" ? "OpenClaw 主会话" : `OpenClaw (${agentId})`;
	const parts = key.split(":").filter((s) => s.length > 0);
	if (parts.length >= 3 && parts[0] === "agent") return `OpenClaw · ${parts.slice(2).join(" / ")}`.slice(0, 48);
	return key.slice(0, 48) || "OpenClaw 会话";
}
function summarizeToolInput(input) {
	if (typeof input === "string") return input.trim().slice(0, 140);
	if (!input || typeof input !== "object") return "";
	const o = input;
	for (const k of [
		"command",
		"cmd",
		"path",
		"file_path",
		"url",
		"query",
		"pattern",
		"message"
	]) if (typeof o[k] === "string" && String(o[k]).trim() !== "") return String(o[k]).trim().slice(0, 140);
	try {
		return JSON.stringify(o).slice(0, 140);
	} catch {
		return "";
	}
}
function extractTextFromContent(content) {
	const textParts = [];
	const thinkParts = [];
	const tools = [];
	const toolResultTexts = [];
	if (typeof content === "string") return {
		text: content,
		thinking: "",
		tools: [],
		toolResultTexts: []
	};
	if (!Array.isArray(content)) return {
		text: "",
		thinking: "",
		tools: [],
		toolResultTexts: []
	};
	for (let i = 0; i < content.length; i++) {
		const raw = content[i];
		if (typeof raw === "string") {
			if (raw.trim()) textParts.push(raw);
			continue;
		}
		if (!raw || typeof raw !== "object") continue;
		const block = raw;
		const btype = String(block.type ?? "").toLowerCase();
		if (btype === "text" || btype === "output_text" || btype === "input_text") {
			const t = typeof block.text === "string" ? block.text : "";
			if (t) textParts.push(t);
		} else if (btype === "thinking" || btype === "reasoning") {
			const t = typeof block.thinking === "string" ? block.thinking : typeof block.text === "string" ? block.text : "";
			if (t) thinkParts.push(t);
		} else if (btype === "toolcall" || btype === "tool_call" || btype === "tool_use") {
			const id = String(block.id ?? block.toolCallId ?? `tc-${String(i)}`);
			const name = String(block.name ?? block.toolName ?? "tool");
			const summary = summarizeToolInput(block.arguments ?? block.input ?? block.params) || name;
			tools.push({
				id,
				name,
				status: "ok",
				summary
			});
		} else if (btype === "toolresult" || btype === "tool_result") {
			const callId = String(block.toolCallId ?? block.tool_use_id ?? block.id ?? "");
			const isErr = block.isError === true || block.is_error === true;
			const inner = typeof block.content === "string" ? block.content : typeof block.text === "string" ? block.text : Array.isArray(block.content) ? block.content.map((x) => typeof x?.text === "string" ? x.text : "").filter((s) => s.length > 0).join("\n") : "";
			toolResultTexts.push({
				callId,
				text: inner,
				isError: isErr
			});
		} else if (btype === "image" || btype === "image_url") textParts.push("[图片]");
	}
	return {
		text: textParts.join("\n").trim(),
		thinking: thinkParts.join("\n").trim(),
		tools,
		toolResultTexts
	};
}
function previewLineFromMessages(messages) {
	for (let i = messages.length - 1; i >= 0; i--) {
		const t = messages[i]?.text.trim() ?? "";
		if (!t) continue;
		const line = t.replace(/\s+/g, " ").trim();
		if (line) return line.slice(0, 120);
	}
	return "";
}
function readJsonlTextTail(filePath) {
	try {
		const st = statSync(filePath);
		if (!st.isFile()) return null;
		if (st.size <= MAX_JSONL_BYTES) return {
			content: readFileSync(filePath, "utf8"),
			mtimeMs: st.mtimeMs,
			size: st.size
		};
		const buf = readFileSync(filePath);
		const slice = buf.subarray(buf.length - MAX_JSONL_BYTES).toString("utf8");
		const nl = slice.indexOf("\n");
		return {
			content: nl >= 0 ? slice.slice(nl + 1) : slice,
			mtimeMs: st.mtimeMs,
			size: st.size
		};
	} catch {
		return null;
	}
}
function parseTranscriptFile(filePath, meta) {
	const cached = transcriptCache.get(filePath);
	try {
		const st = statSync(filePath);
		if (cached && cached.mtimeMs === st.mtimeMs && cached.size === st.size) return cached.snapshot;
	} catch {
		return null;
	}
	const read = readJsonlTextTail(filePath);
	if (!read) return null;
	const messages = [];
	const toolIndex = /* @__PURE__ */ new Map();
	const buckets = createEmptyContextBuckets();
	let lastModel = meta.model;
	let lastProvider = meta.provider;
	let lastUpdatedAt = Math.max(meta.updatedAt, Math.round(read.mtimeMs));
	let totalInput = 0;
	let totalOutput = 0;
	let totalCacheRead = 0;
	let totalCacheWrite = 0;
	let lastPromptUsed = 0;
	let turns = 0;
	let steps = 0;
	let toolCalls = 0;
	const lines = read.content.split(/\r?\n/);
	for (const line of lines) {
		const trimmed = line.trim();
		if (!trimmed || trimmed[0] !== "{") continue;
		let rec;
		try {
			rec = JSON.parse(trimmed);
		} catch {
			continue;
		}
		const recType = String(rec.type ?? "").toLowerCase();
		const ts = parseTimestampMs(rec.timestamp) || lastUpdatedAt;
		if (ts > lastUpdatedAt) lastUpdatedAt = ts;
		if (recType === "compaction") {
			const summary = typeof rec.summary === "string" ? rec.summary : "";
			if (summary) buckets.compaction += estimateTextTokens(summary);
			continue;
		}
		if (recType !== "message") continue;
		const msgObj = rec.message && typeof rec.message === "object" ? rec.message : rec;
		const roleRaw = String(msgObj.role ?? "").toLowerCase();
		const msgTs = parseTimestampMs(msgObj.timestamp) || ts;
		if (msgTs > lastUpdatedAt) lastUpdatedAt = msgTs;
		if (typeof msgObj.model === "string" && msgObj.model.trim() !== "") lastModel = msgObj.model.trim();
		if (typeof msgObj.provider === "string" && msgObj.provider.trim() !== "") lastProvider = msgObj.provider.trim();
		const usage = msgObj.usage && typeof msgObj.usage === "object" ? msgObj.usage : null;
		if (usage) {
			const inp = Number(usage.input ?? usage.inputTokens ?? usage.prompt_tokens ?? 0) || 0;
			const out = Number(usage.output ?? usage.outputTokens ?? usage.completion_tokens ?? 0) || 0;
			const cr = Number(usage.cacheRead ?? usage.cache_read_input_tokens ?? 0) || 0;
			const cw = Number(usage.cacheWrite ?? usage.cache_creation_input_tokens ?? 0) || 0;
			totalInput += Math.max(0, inp);
			totalOutput += Math.max(0, out);
			totalCacheRead += Math.max(0, cr);
			totalCacheWrite += Math.max(0, cw);
			const turnPrompt = Math.max(0, inp) + Math.max(0, cr) + Math.max(0, cw);
			const turnTotal = Number(usage.totalTokens ?? usage.total_tokens ?? 0) || turnPrompt + Math.max(0, out);
			if (turnPrompt > 0) lastPromptUsed = turnPrompt;
			else if (turnTotal > 0) lastPromptUsed = turnTotal;
		}
		const extracted = extractTextFromContent(msgObj.content ?? msgObj.text);
		if (roleRaw === "toolresult" || roleRaw === "tool") {
			const callId = String(msgObj.toolCallId ?? msgObj.tool_call_id ?? "");
			const isErr = msgObj.isError === true || msgObj.is_error === true;
			const tr = callId ? toolIndex.get(callId) : void 0;
			if (tr) tr.status = isErr ? "err" : "ok";
			if (extracted.text) buckets.tool_result += estimateTextTokens(extracted.text);
			for (const item of extracted.toolResultTexts) {
				const hit = item.callId ? toolIndex.get(item.callId) : void 0;
				if (hit && item.isError) hit.status = "err";
				if (item.text) buckets.tool_result += estimateTextTokens(item.text);
			}
			continue;
		}
		if (roleRaw === "user") {
			if (!extracted.text) continue;
			turns++;
			buckets.user += estimateTextTokens(extracted.text);
			messages.push({
				seq: messages.length + 1,
				role: "user",
				text: extracted.text,
				time: msgTs
			});
			continue;
		}
		if (roleRaw === "assistant") {
			steps++;
			for (const t of extracted.tools) {
				toolCalls++;
				toolIndex.set(t.id, t);
				buckets.tool_call += estimateTextTokens(`${t.name} ${t.summary}`);
			}
			if (extracted.text) buckets.assistant += estimateTextTokens(extracted.text);
			if (extracted.thinking) buckets.assistant += estimateTextTokens(extracted.thinking);
			const prev = messages.length > 0 ? messages[messages.length - 1] : void 0;
			const isPureToolStep = !extracted.text && (extracted.tools.length > 0 || extracted.thinking !== "");
			if (prev && prev.role === "assistant" && isPureToolStep && !prev.text) {
				if (extracted.thinking) prev.thinking = prev.thinking ? `${prev.thinking}\n\n${extracted.thinking}` : extracted.thinking;
				if (extracted.tools.length > 0) prev.tools = [...prev.tools ?? [], ...extracted.tools];
				prev.time = msgTs;
			} else if (extracted.text || extracted.thinking || extracted.tools.length > 0) messages.push({
				seq: messages.length + 1,
				role: "assistant",
				text: extracted.text,
				thinking: extracted.thinking || void 0,
				tools: extracted.tools.length > 0 ? extracted.tools : void 0,
				time: msgTs
			});
		}
	}
	const context = buildContextUsage(lastPromptUsed > 0 ? lastPromptUsed : meta.totalTokens, lastModel, buckets, meta.contextTokens);
	const stats = totalInput + totalOutput + totalCacheRead + totalCacheWrite > 0 || turns > 0 ? {
		turns,
		steps,
		toolCalls,
		tokens: {
			uncachedInputTokens: totalInput,
			outputTokens: totalOutput,
			cacheReadTokens: totalCacheRead,
			cacheWriteTokens: totalCacheWrite
		}
	} : null;
	const snapshot = {
		rawId: meta.rawId,
		sessionId: meta.sessionId,
		messages,
		preview: previewLineFromMessages(messages),
		model: lastModel,
		provider: lastProvider,
		cwd: meta.cwd,
		updatedAt: lastUpdatedAt,
		context,
		stats,
		fileMtimeMs: read.mtimeMs
	};
	transcriptCache.delete(filePath);
	transcriptCache.set(filePath, {
		file: filePath,
		mtimeMs: read.mtimeMs,
		size: read.size,
		snapshot
	});
	while (transcriptCache.size > TRANSCRIPT_CACHE_CAP) {
		const oldest = transcriptCache.keys().next().value;
		if (oldest === void 0) break;
		transcriptCache.delete(oldest);
	}
	return snapshot;
}
/** 扫描 `~/.openclaw/agents/<agentId>/sessions/` 下的全部本地 OpenClaw 会话。 */
function listOpenClawDiskSessions(limit = 60) {
	const cfg = readOpenClawConfig();
	const agentsDir = join(cfg.stateDir, "agents");
	if (!existsSync(agentsDir)) return [];
	const results = [];
	const seenKeys = /* @__PURE__ */ new Set();
	const seenFiles = /* @__PURE__ */ new Set();
	let agentDirs = [];
	try {
		agentDirs = readdirSync(agentsDir, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name);
	} catch {
		return [];
	}
	for (const agentId of agentDirs) {
		const sessionsDir = join(agentsDir, agentId, "sessions");
		if (!existsSync(sessionsDir)) continue;
		const workspace = cfg.agentWorkspaces[agentId] || cfg.defaultWorkspace;
		const storePath = join(sessionsDir, "sessions.json");
		if (existsSync(storePath)) try {
			const parsed = parseLooseJson(readFileSync(storePath, "utf8"));
			if (parsed) for (const [sessionKey, val] of Object.entries(parsed)) {
				if (!val || typeof val !== "object" || Array.isArray(val)) continue;
				const entry = val;
				const sessionId = typeof entry.sessionId === "string" ? entry.sessionId.trim() : "";
				let sessionFile = typeof entry.sessionFile === "string" ? expandHome(entry.sessionFile) : "";
				if (sessionFile && !isAbsolute(sessionFile)) sessionFile = resolve(sessionsDir, sessionFile);
				if ((!sessionFile || !existsSync(sessionFile)) && sessionId) {
					const candidate = join(sessionsDir, `${sessionId}.jsonl`);
					if (existsSync(candidate)) sessionFile = candidate;
				}
				if (sessionFile) seenFiles.add(sessionFile.toLowerCase());
				let updatedAt = parseTimestampMs(entry.updatedAt);
				if (sessionFile && existsSync(sessionFile)) try {
					const st = statSync(sessionFile);
					if (st.mtimeMs > updatedAt) updatedAt = Math.round(st.mtimeMs);
				} catch {}
				const rawModel = typeof entry.model === "string" ? entry.model.trim() : "";
				const rawProv = typeof entry.modelProvider === "string" ? entry.modelProvider.trim() : "";
				const fullModel = rawModel ? rawModel.includes("/") || !rawProv ? rawModel : `${rawProv}/${rawModel}` : cfg.defaultModel;
				const split = splitProviderModel(fullModel);
				const totalTokens = Number(entry.totalTokens ?? 0) || 0;
				const contextTokens = Number(entry.contextTokens ?? 0) || 0;
				const rawId = sessionKey.trim() || sessionId;
				if (!rawId || seenKeys.has(rawId)) continue;
				seenKeys.add(rawId);
				results.push({
					rawId,
					sessionKey: rawId,
					sessionId: sessionId || rawId,
					agentId,
					title: readableSessionTitle(rawId, agentId, entry),
					cwd: workspace,
					updatedAt: updatedAt || Date.now(),
					preview: "",
					model: fullModel,
					provider: rawProv || split.provider,
					sessionFile,
					totalTokens,
					contextTokens
				});
			}
		} catch {}
		try {
			const files = readdirSync(sessionsDir);
			for (const fname of files) {
				if (!fname.endsWith(".jsonl") || fname.includes(".deleted.") || fname.includes(".reset.")) continue;
				const fullPath = join(sessionsDir, fname);
				if (seenFiles.has(fullPath.toLowerCase())) continue;
				const st = statSync(fullPath);
				if (!st.isFile() || st.size === 0) continue;
				const sid = basename(fname, ".jsonl");
				const rawId = `agent:${agentId}:${sid}`;
				if (seenKeys.has(rawId)) continue;
				seenKeys.add(rawId);
				results.push({
					rawId,
					sessionKey: rawId,
					sessionId: sid,
					agentId,
					title: readableSessionTitle(rawId, agentId),
					cwd: workspace,
					updatedAt: Math.round(st.mtimeMs),
					preview: "",
					model: cfg.defaultModel,
					provider: splitProviderModel(cfg.defaultModel).provider,
					sessionFile: fullPath,
					totalTokens: 0,
					contextTokens: 0
				});
			}
		} catch {}
	}
	results.sort((a, b) => b.updatedAt - a.updatedAt);
	const top = results.slice(0, Math.max(1, limit));
	for (let i = 0; i < Math.min(16, top.length); i++) {
		const row = top[i];
		if (!row || !row.sessionFile) continue;
		const snap = parseTranscriptFile(row.sessionFile, {
			rawId: row.rawId,
			sessionId: row.sessionId,
			cwd: row.cwd,
			model: row.model,
			provider: row.provider,
			updatedAt: row.updatedAt,
			totalTokens: row.totalTokens,
			contextTokens: row.contextTokens
		});
		if (!snap) continue;
		row.preview = snap.preview;
		if (snap.updatedAt > row.updatedAt) row.updatedAt = snap.updatedAt;
		if (snap.model) row.model = snap.model;
		if (row.title.startsWith("OpenClaw ·") || row.title === "OpenClaw 主会话") {
			const firstUser = snap.messages.find((m) => m.role === "user" && m.text.trim() !== "");
			if (firstUser && row.title.startsWith("OpenClaw ·")) row.title = firstUser.text.replace(/\s+/g, " ").trim().slice(0, 36);
		}
	}
	return top;
}
/** 按 sessionKey 或 sessionId 定位并读取单条 OpenClaw 会话完整磁盘转录。 */
function readOpenClawTranscript(rawId) {
	const clean = rawId.trim();
	if (!clean) return null;
	const hit = listOpenClawDiskSessions(200).find((s) => s.rawId === clean || s.sessionKey === clean || s.sessionId === clean);
	if (!hit || !hit.sessionFile) return null;
	return parseTranscriptFile(hit.sessionFile, {
		rawId: hit.rawId,
		sessionId: hit.sessionId,
		cwd: hit.cwd,
		model: hit.model,
		provider: hit.provider,
		updatedAt: hit.updatedAt,
		totalTokens: hit.totalTokens,
		contextTokens: hit.contextTokens
	});
}
//#endregion
//#region src/backends/openclaw-backend.ts
/**
* OpenClaw 内置后端适配器（`openclaw acp` 实时流式主通道 + `~/.openclaw` 磁盘转录直读 + `openclaw gateway call` 管理兜底）：
* - 通过官方 `openclaw acp`（ACP v1 over stdio）复用本机已鉴权的 OpenClaw Gateway，无需额外设备配对审批；
* - 直接读取 `~/.openclaw/openclaw.json` 与 `~/.openclaw/agents/<agentId>/sessions/` 毫秒级列出全部跨渠道会话、
*   还原完整对话历史与真实上下文/Token 统计；
* - 若既有非 ACP 会话键无法通过 ACP `session/load` 绑定，自动无感降级至 `openclaw gateway call chat.send` 并跟踪磁盘转录落盘；
* - 支持会话重命名、置顶、归档/恢复、删除、模型目录拉取与中止运行。
*/
const OPENCLAW_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: false,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: false,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const MODELS_CACHE_TTL_MS = 300 * 1e3;
const GW_LIST_CACHE_TTL_MS = 8 * 1e3;
const CLI_CALL_TIMEOUT_MS = 12e3;
const GW_TURN_POLL_MS = 900;
const GW_TURN_MAX_MS = 600 * 1e3;
function isPortListening(port, host = "127.0.0.1", timeoutMs = 450) {
	return new Promise((resolve) => {
		const sock = createConnection({
			host,
			port
		});
		let settled = false;
		const finish = (ok) => {
			if (settled) return;
			settled = true;
			try {
				sock.destroy();
			} catch {}
			resolve(ok);
		};
		sock.setTimeout(timeoutMs);
		sock.once("connect", () => finish(true));
		sock.once("timeout", () => finish(false));
		sock.once("error", () => finish(false));
	});
}
function runOpenClawCli(args, timeoutMs = CLI_CALL_TIMEOUT_MS) {
	const cli = resolveCliCommand("openclaw", false);
	if (!cli) return Promise.resolve({
		ok: false,
		stdout: "",
		stderr: "openclaw CLI not found"
	});
	return new Promise((resolve) => {
		const child = spawnCli(cli, args);
		child.stdin?.end();
		let stdout = "";
		let stderr = "";
		let done = false;
		const timer = setTimeout(() => {
			if (done) return;
			done = true;
			try {
				child.kill();
			} catch {}
			resolve({
				ok: false,
				stdout,
				stderr: stderr || "timeout"
			});
		}, timeoutMs);
		child.stdout?.on("data", (chunk) => {
			stdout += chunk.toString("utf8");
		});
		child.stderr?.on("data", (chunk) => {
			stderr += chunk.toString("utf8");
		});
		child.once("error", (err) => {
			if (done) return;
			done = true;
			clearTimeout(timer);
			resolve({
				ok: false,
				stdout,
				stderr: err.message
			});
		});
		child.once("close", (code) => {
			if (done) return;
			done = true;
			clearTimeout(timer);
			resolve({
				ok: code === 0,
				stdout,
				stderr
			});
		});
	});
}
function parseJsonFromStdout(raw) {
	const trimmed = raw.trim();
	if (!trimmed) return null;
	try {
		return JSON.parse(trimmed);
	} catch {
		const firstBrace = trimmed.indexOf("{");
		const firstBracket = trimmed.indexOf("[");
		let start = -1;
		if (firstBrace >= 0 && firstBracket >= 0) start = Math.min(firstBrace, firstBracket);
		else start = Math.max(firstBrace, firstBracket);
		if (start < 0) return null;
		try {
			return JSON.parse(trimmed.slice(start));
		} catch {
			return null;
		}
	}
}
var OpenClawBackend = class extends AcpSessionBackend {
	id = "openclaw";
	label = "OpenClaw";
	capabilities = OPENCLAW_CAPABILITIES;
	lastTurnStatusBySession = /* @__PURE__ */ new Map();
	phoneTurnBuffer = /* @__PURE__ */ new Map();
	gwTurnTimers = /* @__PURE__ */ new Map();
	modelsCache = null;
	gwSessionsCache = null;
	resolveSpec(force = false) {
		const cli = resolveCliCommand("openclaw", force);
		if (!cli) return null;
		return {
			cli,
			args: ["acp"]
		};
	}
	missingCliMessage() {
		return "电脑未检测到 openclaw 命令（请确认已安装 OpenClaw CLI 并加入 PATH）";
	}
	onPhoneTurnMessage(rawId, msg) {
		const text = msg.text.trim();
		if (!text) return;
		const list = this.phoneTurnBuffer.get(rawId) ?? [];
		list.push({
			role: msg.role,
			text,
			time: msg.time || Date.now()
		});
		if (list.length > 24) list.splice(0, list.length - 24);
		this.phoneTurnBuffer.set(rawId, list);
	}
	emitNotify(rawId, kind, status) {
		if (kind === "done") this.lastTurnStatusBySession.set(rawId, status || "completed");
		super.emitNotify(rawId, kind, status);
	}
	getLastTurnStatus(rawId) {
		return this.lastTurnStatusBySession.get(rawId) ?? "completed";
	}
	async probe(force = false) {
		const cli = resolveCliCommand("openclaw", force);
		if (!cli) return {
			installed: false,
			version: "",
			binaryPath: "",
			error: this.missingCliMessage()
		};
		const ver = await probeCliVersion(cli, force);
		const cfg = readOpenClawConfig();
		const gwUp = await isPortListening(cfg.gatewayPort);
		const cleanVer = ver || "installed";
		return {
			installed: true,
			version: gwUp ? `${cleanVer} · Gateway :${String(cfg.gatewayPort)}` : `${cleanVer} · 网关未启动`,
			binaryPath: cli.displayPath
		};
	}
	async fetchGatewaySessionsIfOnline() {
		if (this.gwSessionsCache && Date.now() - this.gwSessionsCache.at < GW_LIST_CACHE_TTL_MS) return this.gwSessionsCache.rows;
		if (!await isPortListening(readOpenClawConfig().gatewayPort)) return [];
		const res = await runOpenClawCli([
			"gateway",
			"call",
			"sessions.list",
			"--json",
			"--params",
			"{\"limit\":60}"
		], 6e3);
		if (!res.ok) return [];
		const parsed = parseJsonFromStdout(res.stdout);
		const rows = (Array.isArray(parsed) ? parsed : parsed && typeof parsed === "object" && Array.isArray(parsed.sessions) ? parsed.sessions : []).filter((x) => Boolean(x && typeof x === "object"));
		this.gwSessionsCache = {
			at: Date.now(),
			rows
		};
		return rows;
	}
	async listSessions(limit = 50, opts) {
		const includeArchived = opts?.includeArchived === true;
		const cfg = readOpenClawConfig();
		const byRaw = /* @__PURE__ */ new Map();
		const diskRows = listOpenClawDiskSessions(Math.max(limit * 2, 60));
		for (const d of diskRows) {
			const meta = getExternalSessionMeta("openclaw", d.rawId);
			if (meta?.deleted === true) continue;
			const cache = this.sessions.get(d.rawId);
			const archived = meta?.archived === true;
			const pinned = meta?.pinned === true;
			if (!includeArchived && archived) continue;
			const title = meta?.title || d.title || cache?.title || "OpenClaw 会话";
			byRaw.set(d.rawId, {
				id: formatSessionId("openclaw", d.rawId),
				rawId: d.rawId,
				backend: "openclaw",
				title,
				cwd: d.cwd || cache?.cwd || cfg.defaultWorkspace,
				updatedAt: Math.max(d.updatedAt, cache?.updatedAt ?? 0),
				running: cache?.running === true,
				asking: Boolean(cache?.pendingAsk),
				archived,
				pinned,
				preview: d.preview || void 0,
				model: d.model ? {
					provider: d.provider || "openclaw",
					model: d.model,
					reasoningEffort: ""
				} : null
			});
		}
		const gwRows = await this.fetchGatewaySessionsIfOnline();
		for (const r of gwRows) {
			const rawId = String(r.key ?? r.sessionKey ?? r.sessionId ?? r.id ?? "").trim();
			if (!rawId) continue;
			const meta = getExternalSessionMeta("openclaw", rawId);
			if (meta?.deleted === true) continue;
			const archived = meta?.archived === true;
			const pinned = meta?.pinned === true;
			if (!includeArchived && archived) continue;
			const updated = Number(r.updatedAt ?? r.lastActiveAt ?? 0) || Date.now();
			const existing = byRaw.get(rawId);
			if (existing) {
				if (updated > existing.updatedAt) existing.updatedAt = updated;
				if (!existing.title && typeof r.label === "string" && r.label.trim()) existing.title = r.label.trim();
				continue;
			}
			const cache = this.sessions.get(rawId);
			const title = meta?.title || (typeof r.label === "string" && r.label.trim() ? r.label.trim() : "") || (typeof r.displayName === "string" && r.displayName.trim() ? r.displayName.trim() : "") || cache?.title || rawId.slice(0, 40);
			const modelStr = typeof r.model === "string" ? r.model.trim() : cfg.defaultModel;
			byRaw.set(rawId, {
				id: formatSessionId("openclaw", rawId),
				rawId,
				backend: "openclaw",
				title,
				cwd: cache?.cwd || cfg.defaultWorkspace,
				updatedAt: Math.max(updated, cache?.updatedAt ?? 0),
				running: cache?.running === true,
				asking: Boolean(cache?.pendingAsk),
				archived,
				pinned,
				model: modelStr ? {
					provider: "openclaw",
					model: modelStr,
					reasoningEffort: ""
				} : null
			});
		}
		for (const cache of this.sessions.values()) {
			const meta = getExternalSessionMeta("openclaw", cache.rawId);
			if (meta?.deleted === true) continue;
			const archived = meta?.archived === true;
			const pinned = meta?.pinned === true;
			if (!includeArchived && archived) continue;
			const existing = byRaw.get(cache.rawId);
			if (existing) {
				existing.running = existing.running || cache.running;
				existing.asking = existing.asking || Boolean(cache.pendingAsk);
				if (cache.updatedAt > existing.updatedAt) existing.updatedAt = cache.updatedAt;
				continue;
			}
			const lastMsg = cache.messages.length > 0 ? cache.messages[cache.messages.length - 1] : void 0;
			byRaw.set(cache.rawId, {
				id: formatSessionId("openclaw", cache.rawId),
				rawId: cache.rawId,
				backend: "openclaw",
				title: meta?.title || cache.title || "OpenClaw 新会话",
				cwd: cache.cwd || cfg.defaultWorkspace,
				updatedAt: cache.updatedAt,
				running: cache.running,
				asking: Boolean(cache.pendingAsk),
				archived,
				pinned,
				preview: lastMsg?.text ? lastMsg.text.replace(/\s+/g, " ").trim().slice(0, 120) : void 0,
				model: cache.model ? {
					provider: "openclaw",
					model: cache.model,
					reasoningEffort: ""
				} : null
			});
		}
		const out = Array.from(byRaw.values());
		out.sort((a, b) => b.updatedAt - a.updatedAt);
		return out.slice(0, Math.max(1, limit));
	}
	mergePhoneBuffer(rawId, base) {
		const buf = this.phoneTurnBuffer.get(rawId);
		if (!buf || buf.length === 0) return base;
		const out = base.slice();
		const recentTail = out.slice(-24);
		const nowMs = Date.now();
		let latestBaseTime = 0;
		for (const m of recentTail) if ((m.time || 0) > latestBaseTime) latestBaseTime = m.time || 0;
		const remaining = [];
		for (const item of buf) {
			const norm = item.text.trim();
			if (!norm) continue;
			const exists = recentTail.some((m) => m.role === item.role && (m.text.trim() === norm || m.text.includes(norm.slice(0, 48))));
			const superseded = item.time > 0 && latestBaseTime >= item.time + 2500;
			const expired = item.time > 0 && nowMs - item.time > 18e4;
			if (!exists && !superseded && !expired) {
				remaining.push(item);
				out.push({
					seq: out.length + 1,
					role: item.role,
					text: item.text,
					time: item.time
				});
			}
		}
		if (remaining.length === 0) this.phoneTurnBuffer.delete(rawId);
		else if (remaining.length !== buf.length) this.phoneTurnBuffer.set(rawId, remaining);
		return out.map((m, idx) => ({
			...m,
			seq: idx + 1
		}));
	}
	async getMessages(rawId, opts) {
		const limit = Math.max(1, Math.min(200, opts?.limit ?? 40));
		const offset = Math.max(0, opts?.offset ?? 0);
		const cfg = readOpenClawConfig();
		const cache = this.sessions.get(rawId);
		const disk = readOpenClawTranscript(rawId);
		let allMsgs = [];
		if (disk && disk.messages.length > 0) allMsgs = this.mergePhoneBuffer(rawId, disk.messages);
		else if (cache && cache.messages.length > 0) allMsgs = cache.messages.map((m, idx) => ({
			...m,
			seq: idx + 1
		}));
		else allMsgs = this.mergePhoneBuffer(rawId, []);
		if (cache?.activeAssistant) {
			const active = cache.activeAssistant;
			if (!(allMsgs.length > 0 && allMsgs[allMsgs.length - 1]?.role === "assistant" && active.text.trim() !== "" && allMsgs[allMsgs.length - 1]?.text.trim() === active.text.trim())) allMsgs = [...allMsgs, {
				...active,
				seq: allMsgs.length + 1,
				tools: active.tools ? active.tools.map((t) => ({ ...t })) : void 0
			}];
		}
		const total = allMsgs.length;
		const end = Math.max(0, total - offset);
		const start = Math.max(0, end - limit);
		const slice = allMsgs.slice(start, end);
		const model = cache?.pinnedModel || cache?.model || disk?.model || cfg.defaultModel;
		return {
			messages: slice,
			total,
			hasMore: start > 0,
			model: model || void 0,
			cwd: disk?.cwd || cache?.cwd || cfg.defaultWorkspace,
			running: cache?.running === true,
			asking: Boolean(cache?.pendingAsk),
			tasks: cache?.tasks ?? [],
			context: disk?.context ?? null,
			stats: disk?.stats ?? null
		};
	}
	async createSession(cwd, opts) {
		const cfg = readOpenClawConfig();
		const workDir = cwd.trim() || cfg.defaultWorkspace;
		try {
			return await super.createSession(workDir, opts);
		} catch {
			const rawId = `agent:main:mobile-${randomUUID().slice(0, 8)}`;
			const cache = this.getOrCreateCache(rawId, workDir);
			cache.title = opts?.title?.trim() || "OpenClaw 新会话";
			if (opts?.model?.trim()) {
				cache.model = opts.model.trim();
				cache.pinnedModel = opts.model.trim();
			}
			cache.updatedAt = Date.now();
			return {
				id: formatSessionId("openclaw", rawId),
				rawId,
				backend: "openclaw",
				title: cache.title,
				cwd: workDir,
				updatedAt: cache.updatedAt,
				running: false,
				asking: false,
				model: cache.model ? {
					provider: "openclaw",
					model: cache.model,
					reasoningEffort: ""
				} : null
			};
		}
	}
	stopGwTurnWatcher(rawId) {
		const t = this.gwTurnTimers.get(rawId);
		if (t) {
			clearInterval(t);
			this.gwTurnTimers.delete(rawId);
		}
	}
	/**
	* 针对既有非 ACP 会话键（如 `agent:main:main` / Telegram / 飞书会话），
	* 当 `openclaw acp` 无法通过 `session/load` 接管时，回退至官方 `openclaw gateway call chat.send` 投递并轮询磁盘转录。
	*/
	async sendViaGatewayCli(rawId, text, opts) {
		const cfg = readOpenClawConfig();
		if (!await isPortListening(cfg.gatewayPort)) throw new Error(`未检测到本机 OpenClaw Gateway（端口 ${String(cfg.gatewayPort)}），请先在电脑运行 openclaw gateway`);
		let finalMessage = text.trim();
		if (opts?.images && opts.images.length > 0) try {
			const saved = await saveMobileFiles(opts.images.map((im, i) => ({
				name: im.name || `openclaw-img-${String(i + 1)}.jpg`,
				mime: im.mime || "image/jpeg",
				data: im.data
			})), false);
			if (saved.text) finalMessage = finalMessage ? `${finalMessage}\n\n${saved.text}` : saved.text;
		} catch {}
		if (!finalMessage) throw new Error("消息内容不能为空");
		const cache = this.getOrCreateCache(rawId, opts?.cwd || cfg.defaultWorkspace);
		const beforeSnap = readOpenClawTranscript(rawId);
		const beforeCount = beforeSnap?.messages.length ?? 0;
		const beforeMtime = beforeSnap?.fileMtimeMs ?? 0;
		const idemKey = `am-${randomUUID()}`;
		const res = await runOpenClawCli([
			"gateway",
			"call",
			"chat.send",
			"--json",
			"--params",
			JSON.stringify({
				sessionKey: rawId,
				message: finalMessage,
				idempotencyKey: idemKey
			})
		], 2e4);
		if (!res.ok) {
			const errDetail = (res.stderr || res.stdout || "chat.send 调用失败").trim().slice(0, 220);
			throw new Error(`OpenClaw 投递失败：${errDetail}`);
		}
		const userMsg = {
			seq: Math.max(beforeCount, cache.messages.length) + 1,
			role: "user",
			text: finalMessage,
			time: Date.now()
		};
		this.onPhoneTurnMessage(rawId, userMsg);
		cache.running = true;
		cache.updatedAt = Date.now();
		this.emit(rawId, {
			type: "status",
			running: true
		});
		this.stopGwTurnWatcher(rawId);
		const startedAt = Date.now();
		let lastObservedMtime = beforeMtime;
		let lastAssistantText = "";
		let stableTicks = 0;
		const timer = setInterval(() => {
			const snap = readOpenClawTranscript(rawId);
			const now = Date.now();
			if (snap && (snap.fileMtimeMs > lastObservedMtime || snap.messages.length > beforeCount)) {
				lastObservedMtime = snap.fileMtimeMs;
				const tail = snap.messages.length > 0 ? snap.messages[snap.messages.length - 1] : void 0;
				if (tail && tail.role === "assistant" && tail.text.trim() !== "") if (tail.text !== lastAssistantText) {
					lastAssistantText = tail.text;
					stableTicks = 0;
					cache.updatedAt = now;
					this.emit(rawId, {
						type: "snapshot",
						running: true
					});
				} else {
					stableTicks++;
					if (stableTicks >= 3) {
						this.stopGwTurnWatcher(rawId);
						cache.running = false;
						cache.updatedAt = now;
						this.emit(rawId, {
							type: "done",
							running: false
						});
						this.emitNotify(rawId, "done", "completed");
						return;
					}
				}
			}
			if (now - startedAt > GW_TURN_MAX_MS) {
				this.stopGwTurnWatcher(rawId);
				cache.running = false;
				this.emit(rawId, {
					type: "done",
					running: false
				});
				this.emitNotify(rawId, "done", "completed");
			}
		}, GW_TURN_POLL_MS);
		this.gwTurnTimers.set(rawId, timer);
		return {
			ok: true,
			runId: idemKey,
			status: "started"
		};
	}
	async sendMessage(rawId, text, opts) {
		const cache = this.sessions.get(rawId);
		if (rawId.startsWith("agent:") && !(cache?.boundToProcess === true)) try {
			return await this.sendViaGatewayCli(rawId, text, opts);
		} catch (gwErr) {
			try {
				return await super.sendMessage(rawId, text, opts);
			} catch {
				throw gwErr;
			}
		}
		try {
			return await super.sendMessage(rawId, text, opts);
		} catch (acpErr) {
			const msg = acpErr instanceof Error ? acpErr.message : String(acpErr);
			if (/not\s+found|not\s+loaded|unknown\s+session|invalid/i.test(msg)) return await this.sendViaGatewayCli(rawId, text, opts);
			throw acpErr;
		}
	}
	async abort(rawId) {
		this.stopGwTurnWatcher(rawId);
		this.lastTurnStatusBySession.set(rawId, "interrupted");
		runOpenClawCli([
			"gateway",
			"call",
			"chat.abort",
			"--params",
			JSON.stringify({ sessionKey: rawId })
		], 5e3);
		return await super.abort(rawId);
	}
	async listModels() {
		if (this.modelsCache && Date.now() - this.modelsCache.at < MODELS_CACHE_TTL_MS) return this.modelsCache.items;
		const seen = /* @__PURE__ */ new Set();
		const items = [];
		const add = (idRaw, nameRaw, providerRaw) => {
			const id = idRaw.trim();
			if (!id || seen.has(id)) return;
			seen.add(id);
			const slash = id.indexOf("/");
			const provider = (providerRaw ?? "").trim() || (slash > 0 ? id.slice(0, slash) : "openclaw");
			items.push({
				id,
				name: (nameRaw ?? "").trim() || id,
				provider
			});
		};
		const cfg = readOpenClawConfig();
		for (const m of cfg.models) add(m.id, m.name, m.provider);
		if (await isPortListening(cfg.gatewayPort)) {
			const res = await runOpenClawCli([
				"gateway",
				"call",
				"models.list",
				"--json",
				"--params",
				"{}"
			], 6e3);
			if (res.ok) {
				const parsed = parseJsonFromStdout(res.stdout);
				const arr = Array.isArray(parsed) ? parsed : parsed && typeof parsed === "object" && Array.isArray(parsed.models) ? parsed.models : [];
				for (const entry of arr) if (typeof entry === "string") add(entry);
				else if (entry && typeof entry === "object") {
					const o = entry;
					const id = String(o.id ?? o.model ?? "").trim();
					const prov = String(o.provider ?? "").trim();
					const fullId = id && prov && !id.includes("/") ? `${prov}/${id}` : id;
					if (fullId) add(fullId, String(o.name ?? fullId), prov);
				}
			}
		}
		if (items.length === 0) {
			const cliRes = await runOpenClawCli([
				"models",
				"list",
				"--json"
			], 8e3);
			if (cliRes.ok) {
				const parsed = parseJsonFromStdout(cliRes.stdout);
				const arr = Array.isArray(parsed) ? parsed : parsed && typeof parsed === "object" && Array.isArray(parsed.models) ? parsed.models : [];
				for (const entry of arr) if (typeof entry === "string") add(entry);
				else if (entry && typeof entry === "object") {
					const o = entry;
					const id = String(o.key ?? o.id ?? o.model ?? "").trim();
					if (id) add(id, String(o.name ?? id), String(o.provider ?? ""));
				}
			}
		}
		const acpModels = await super.listModels().catch(() => []);
		for (const m of acpModels) add(m.id, m.name, m.provider);
		if (items.length > 0) this.modelsCache = {
			at: Date.now(),
			items
		};
		return items;
	}
	async setModel(rawId, model, reasoningEffort) {
		const clean = model.trim();
		if (!clean) return false;
		const acpOk = await super.setModel(rawId, clean, reasoningEffort).catch(() => false);
		const gwRes = await runOpenClawCli([
			"gateway",
			"call",
			"sessions.patch",
			"--params",
			JSON.stringify({
				key: rawId,
				model: clean
			})
		], 6e3);
		return acpOk || gwRes.ok;
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		const cache = this.sessions.get(rawId);
		if (cache) cache.title = clean;
		patchExternalSessionMeta("openclaw", rawId, { title: clean });
		runOpenClawCli([
			"gateway",
			"call",
			"sessions.patch",
			"--params",
			JSON.stringify({
				key: rawId,
				label: clean
			})
		], 6e3);
		return true;
	}
	async archiveSession(rawId, archived) {
		patchExternalSessionMeta("openclaw", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("openclaw", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		this.stopGwTurnWatcher(rawId);
		this.sessions.delete(rawId);
		this.phoneTurnBuffer.delete(rawId);
		patchExternalSessionMeta("openclaw", rawId, {
			deleted: true,
			pinned: false,
			archived: false
		});
		runOpenClawCli([
			"gateway",
			"call",
			"sessions.delete",
			"--params",
			JSON.stringify({ key: rawId })
		], 6e3);
		this.gwSessionsCache = null;
		return true;
	}
	dispose() {
		for (const timer of this.gwTurnTimers.values()) clearInterval(timer);
		this.gwTurnTimers.clear();
		this.phoneTurnBuffer.clear();
		this.gwSessionsCache = null;
		super.dispose();
	}
};
//#endregion
//#region src/backends/opencode-backend.ts
const OPENCODE_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: false,
	modelSwitch: true,
	reasoningEffort: false,
	planMode: false,
	goalMode: false,
	compact: false,
	fork: true,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const SERVE_IDLE_TTL_MS = 900 * 1e3;
var OpenCodeBackend = class extends AcpSessionBackend {
	id = "opencode";
	label = "OpenCode";
	capabilities = OPENCODE_CAPABILITIES;
	bridgeBus = null;
	serveChild = null;
	serveBase = "";
	servePassword = "";
	serveStartPromise = null;
	serveLastUsedAt = 0;
	serveIdleTimer = null;
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	handleBridgeHookEvent(ev) {
		if (!ev.rawId) return;
		const cache = this.getOrCreateCache(ev.rawId, ev.cwd ? this.normalizeSessionCwd(ev.cwd) : homedir());
		cache.updatedAt = Date.now();
		if (ev.model) cache.model = ev.model;
		if (ev.isStop) {
			const wasRunning = cache.running;
			cache.running = false;
			const failed = ev.event.includes("failed") || Boolean(ev.error);
			const interrupted = ev.event.includes("interrupted");
			this.emit(ev.rawId, {
				type: "done",
				running: false
			});
			if (wasRunning || ev.event.startsWith("session.execution.")) this.emitNotify(ev.rawId, "done", failed ? "error" : interrupted ? "interrupted" : "completed");
			return;
		}
		if (ev.event === "permission.asked") {
			this.emitNotify(ev.rawId, "asking");
			return;
		}
		if (ev.event === "PreToolUse" && ev.toolName) {
			cache.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus: "running",
				running: true
			});
			return;
		}
		if (ev.event === "PostToolUse" && ev.toolName) {
			cache.running = true;
			this.emit(ev.rawId, {
				type: "tool",
				toolId: ev.toolId,
				toolName: ev.toolName,
				toolStatus: ev.error ? "error" : "done",
				running: true
			});
			return;
		}
		cache.running = true;
		this.emit(ev.rawId, {
			type: "status",
			running: true
		});
	}
	handleBridgeApprovalChanged(rawId, ask) {
		this.emit(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
		if (ask !== null) this.emitNotify(rawId, "asking");
	}
	isRunning(rawId) {
		if (super.isRunning(rawId)) return true;
		return this.bridgeBus?.isSessionRunningViaBridge("opencode", rawId) === true;
	}
	getAsk(rawId) {
		const bridgeAsk = this.bridgeBus?.getPendingApproval("opencode", rawId) ?? null;
		if (bridgeAsk) return { pending: bridgeAsk };
		return super.getAsk(rawId);
	}
	async answerAsk(rawId, askId, answers) {
		if (this.bridgeBus?.answerPendingApproval("opencode", rawId, askId, answers)) return true;
		return await super.answerAsk(rawId, askId, answers);
	}
	resolveSpec(force = false) {
		const cli = resolveCliCommand("opencode", force);
		if (!cli) return null;
		return {
			cli,
			args: [
				"acp",
				"--pure",
				"--cwd",
				homedir()
			]
		};
	}
	missingCliMessage() {
		return "本机未检测到 opencode 命令";
	}
	serveAuthHeader() {
		return `Basic ${Buffer.from(`opencode:${this.servePassword}`, "utf8").toString("base64")}`;
	}
	stopServeDaemon() {
		if (this.serveChild) {
			killProcessTree$1(this.serveChild);
			this.serveChild = null;
		}
		this.serveBase = "";
		this.servePassword = "";
		this.serveStartPromise = null;
	}
	async ensureServeBase() {
		if (this.serveBase && this.serveChild && this.serveChild.exitCode === null && !this.serveChild.killed) {
			this.serveLastUsedAt = Date.now();
			return this.serveBase;
		}
		if (this.serveStartPromise) return await this.serveStartPromise;
		const spec = this.ensureSpec();
		if (!spec) return null;
		const startTask = new Promise((resolveBase) => {
			const password = randomBytes(24).toString("base64url");
			const child = spawnCli(spec.cli, [
				"serve",
				"--port",
				"0",
				"--hostname",
				"127.0.0.1",
				"--pure"
			], {
				cwd: homedir(),
				env: { OPENCODE_SERVER_PASSWORD: password }
			});
			this.serveChild = child;
			this.servePassword = password;
			this.serveLastUsedAt = Date.now();
			let settled = false;
			let buf = "";
			const finish = (base) => {
				if (settled) return;
				settled = true;
				clearTimeout(timer);
				if (!base) {
					killProcessTree$1(child);
					if (this.serveChild === child) {
						this.serveChild = null;
						this.serveBase = "";
					}
				} else this.serveBase = base;
				this.serveStartPromise = null;
				resolveBase(base);
			};
			const inspectChunk = (chunk) => {
				buf += chunk.toString("utf8");
				const m = /http:\/\/127\.0\.0\.1:(\d+)/i.exec(buf);
				if (m) finish(`http://127.0.0.1:${m[1]}`);
			};
			const timer = setTimeout(() => finish(null), 6500);
			child.stdout?.on("data", inspectChunk);
			child.stderr?.on("data", inspectChunk);
			child.on("error", () => finish(null));
			child.on("exit", () => {
				if (this.serveChild === child) {
					this.serveChild = null;
					this.serveBase = "";
				}
				finish(null);
			});
			if (!this.serveIdleTimer) {
				this.serveIdleTimer = setInterval(() => {
					if (!Array.from(this.sessions.values()).some((s) => s.running) && this.serveChild && Date.now() - this.serveLastUsedAt > SERVE_IDLE_TTL_MS) this.stopServeDaemon();
				}, 6e4);
				this.serveIdleTimer.unref?.();
			}
		});
		this.serveStartPromise = startTask;
		return await startTask;
	}
	async serveFetchJson(path, init) {
		const base = await this.ensureServeBase();
		if (!base) return {
			ok: false,
			status: 503,
			data: null
		};
		this.serveLastUsedAt = Date.now();
		try {
			const headers = { authorization: this.serveAuthHeader() };
			let bodyStr;
			if (init?.body !== void 0) {
				headers["content-type"] = "application/json";
				bodyStr = JSON.stringify(init.body);
			}
			const res = await fetch(`${base}${path}`, {
				method: init?.method ?? "GET",
				headers,
				body: bodyStr,
				signal: AbortSignal.timeout(init?.timeoutMs ?? 6e3)
			});
			const text = await res.text();
			let data = null;
			if (text.trim() !== "") try {
				data = JSON.parse(text);
			} catch {
				data = text;
			}
			return {
				ok: res.ok,
				status: res.status,
				data
			};
		} catch {
			return {
				ok: false,
				status: 502,
				data: null
			};
		}
	}
	async listSessions(limit = 40, opts) {
		const includeArchived = opts?.includeArchived === true;
		const serveRes = await this.serveFetchJson(`/session?limit=${String(Math.max(limit * 3, 80))}`);
		if (serveRes.ok && Array.isArray(serveRes.data)) {
			const activeRows = [];
			const archivedRows = [];
			const seen = /* @__PURE__ */ new Set();
			const home = homedir();
			for (const raw of serveRes.data) {
				if (!raw || typeof raw !== "object") continue;
				const item = raw;
				const rawId = typeof item.id === "string" ? item.id.trim() : "";
				if (!rawId || seen.has(rawId)) continue;
				seen.add(rawId);
				const meta = getExternalSessionMeta("opencode", rawId);
				if (meta.deleted) continue;
				const timeObj = item.time && typeof item.time === "object" ? item.time : null;
				const nativeArchived = typeof timeObj?.archived === "number" && timeObj.archived > 0;
				const archived = meta.archived !== void 0 ? meta.archived : nativeArchived;
				if (archived && !includeArchived) continue;
				const rawTitle = typeof item.title === "string" && item.title.trim() !== "" ? item.title.trim() : this.defaultSessionTitle(false);
				const title = meta.title || rawTitle;
				const rawDir = typeof item.directory === "string" && item.directory.trim() !== "" ? this.normalizeSessionCwd(item.directory) : home;
				const updatedAt = typeof timeObj?.updated === "number" && timeObj.updated > 0 ? timeObj.updated : typeof timeObj?.created === "number" && timeObj.created > 0 ? timeObj.created : Date.now();
				const modelObj = item.model && typeof item.model === "object" ? item.model : null;
				const providerId = typeof modelObj?.providerID === "string" && modelObj.providerID ? modelObj.providerID : "opencode";
				const modelId = typeof modelObj?.id === "string" ? modelObj.id : "";
				const fullModel = modelId ? providerId !== "opencode" ? `${providerId}/${modelId}` : modelId : "";
				const cache = this.getOrCreateCache(rawId, rawDir, title);
				cache.title = title;
				cache.cwd = rawDir;
				if (updatedAt > 0) cache.updatedAt = updatedAt;
				if (fullModel && !cache.model) cache.model = fullModel;
				const row = {
					id: formatSessionId("opencode", rawId),
					rawId,
					backend: "opencode",
					title,
					cwd: rawDir,
					updatedAt: cache.updatedAt,
					running: this.isRunning(rawId),
					asking: this.getAsk(rawId).pending !== null,
					archived,
					pinned: meta.pinned === true,
					model: cache.model ? {
						provider: providerId,
						model: cache.model,
						reasoningEffort: ""
					} : null
				};
				if (archived) archivedRows.push(row);
				else activeRows.push(row);
			}
			for (const cache of this.sessions.values()) {
				if (seen.has(cache.rawId)) continue;
				const meta = getExternalSessionMeta("opencode", cache.rawId);
				if (meta.deleted) continue;
				const archived = meta.archived === true;
				if (archived && !includeArchived) continue;
				const row = {
					id: formatSessionId("opencode", cache.rawId),
					rawId: cache.rawId,
					backend: "opencode",
					title: meta.title || cache.title,
					cwd: cache.cwd,
					updatedAt: cache.updatedAt,
					running: this.isRunning(cache.rawId),
					asking: this.getAsk(cache.rawId).pending !== null,
					archived,
					pinned: meta.pinned === true,
					model: cache.model ? {
						provider: "opencode",
						model: cache.model,
						reasoningEffort: ""
					} : null
				};
				if (archived) archivedRows.push(row);
				else activeRows.push(row);
			}
			activeRows.sort((a, b) => b.updatedAt - a.updatedAt);
			archivedRows.sort((a, b) => b.updatedAt - a.updatedAt);
			return includeArchived ? [...activeRows.slice(0, limit), ...archivedRows.slice(0, Math.min(limit, 30))] : activeRows.slice(0, limit);
		}
		return (await super.listSessions(limit)).filter((row) => {
			const meta = getExternalSessionMeta("opencode", row.rawId);
			if (meta.deleted) return false;
			if (meta.title) row.title = meta.title;
			row.pinned = meta.pinned === true;
			row.archived = meta.archived === true;
			return includeArchived || !row.archived;
		});
	}
	/** 快速通过 CLI 列出本机历史会话（当守护服务与 ACP 均未初始化时兜底）。 */
	async listViaCliFallback(limit) {
		const spec = this.ensureSpec();
		if (!spec) return [];
		return await new Promise((resolveList) => {
			let out = "";
			let done = false;
			const finish = (rows) => {
				if (done) return;
				done = true;
				clearTimeout(timer);
				resolveList(rows);
			};
			const child = spawnCli(spec.cli, [
				"session",
				"list",
				"--format",
				"json",
				"-n",
				String(limit)
			]);
			const timer = setTimeout(() => {
				killProcessTree$1(child);
				finish([]);
			}, 1e4);
			child.stdout?.on("data", (d) => {
				out += d.toString("utf8");
			});
			child.on("error", () => finish([]));
			child.on("exit", () => {
				try {
					const parsed = JSON.parse(out.trim());
					if (Array.isArray(parsed)) {
						finish(parsed.filter((x) => x !== null && typeof x === "object"));
						return;
					}
				} catch {}
				finish([]);
			});
		});
	}
	async listModelsViaCliFallback() {
		const serveRes = await this.serveFetchJson("/config/providers");
		if (serveRes.ok && serveRes.data && typeof serveRes.data === "object") {
			const root = serveRes.data;
			const providers = Array.isArray(root.providers) ? root.providers : [];
			const out = [];
			const seen = /* @__PURE__ */ new Set();
			for (const p of providers) {
				if (!p || typeof p !== "object") continue;
				const po = p;
				const pid = typeof po.id === "string" && po.id ? po.id : "opencode";
				const pName = typeof po.name === "string" && po.name ? po.name : pid;
				const modelsRaw = po.models;
				const modelEntries = Array.isArray(modelsRaw) ? modelsRaw.filter((x) => x !== null && typeof x === "object") : modelsRaw && typeof modelsRaw === "object" ? Object.entries(modelsRaw).map(([k, v]) => v && typeof v === "object" ? {
					id: k,
					...v
				} : { id: k }) : [];
				for (const m of modelEntries) {
					const mid = typeof m.id === "string" ? m.id : "";
					if (!mid) continue;
					const fullId = `${pid}/${mid}`;
					if (seen.has(fullId)) continue;
					seen.add(fullId);
					const mName = typeof m.name === "string" && m.name ? `${m.name} (${pName})` : fullId;
					const limitObj = m.limit && typeof m.limit === "object" ? m.limit : null;
					const ctxLimit = Number(limitObj?.context ?? 0);
					if (Number.isFinite(ctxLimit) && ctxLimit > 0) {
						registerModelContextWindow(fullId, ctxLimit);
						registerModelContextWindow(mid, ctxLimit);
					}
					out.push({
						id: fullId,
						name: mName,
						provider: pid
					});
				}
			}
			if (out.length > 0) return out;
		}
		const spec = this.ensureSpec();
		if (!spec) return [];
		return await new Promise((resolveModels) => {
			let out = "";
			let done = false;
			const finish = (items) => {
				if (done) return;
				done = true;
				clearTimeout(timer);
				resolveModels(items);
			};
			const child = spawnCli(spec.cli, ["models"]);
			const timer = setTimeout(() => {
				killProcessTree$1(child);
				finish([]);
			}, 8e3);
			child.stdout?.on("data", (d) => {
				out += d.toString("utf8");
			});
			child.on("error", () => finish([]));
			child.on("exit", () => {
				const items = [];
				for (const line of out.split(/\r?\n/)) {
					const id = line.trim();
					if (!id || id.includes(" ") || !id.includes("/")) continue;
					const [prov] = id.split("/");
					items.push({
						id,
						name: id,
						provider: prov || "opencode"
					});
				}
				finish(items);
			});
		});
	}
	async abort(rawId) {
		this.bridgeBus?.cancelPendingApproval("opencode", rawId);
		this.serveFetchJson(`/session/${encodeURIComponent(rawId)}/abort`, {
			method: "POST",
			body: {}
		});
		return await super.abort(rawId);
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, {
			method: "PATCH",
			body: { title: clean }
		});
		patchExternalSessionMeta("opencode", rawId, { title: clean });
		const cache = this.sessions.get(rawId);
		if (cache) cache.title = clean;
		return true;
	}
	async archiveSession(rawId, archived) {
		await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, {
			method: "PATCH",
			body: { time: { archived: archived ? Date.now() : 0 } }
		});
		patchExternalSessionMeta("opencode", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("opencode", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		await this.abort(rawId).catch(() => false);
		if (!(await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}`, { method: "DELETE" })).ok) {
			const spec = this.ensureSpec();
			if (spec) await new Promise((resolveDel) => {
				const child = spawnCli(spec.cli, [
					"session",
					"delete",
					rawId
				]);
				const timer = setTimeout(() => {
					killProcessTree$1(child);
					resolveDel();
				}, 6e3);
				child.on("exit", () => {
					clearTimeout(timer);
					resolveDel();
				});
				child.on("error", () => {
					clearTimeout(timer);
					resolveDel();
				});
			});
		}
		this.sessions.delete(rawId);
		patchExternalSessionMeta("opencode", rawId, {
			deleted: true,
			pinned: false,
			archived: false
		});
		return true;
	}
	async forkSession(rawId) {
		const res = await this.serveFetchJson(`/session/${encodeURIComponent(rawId)}/fork`, {
			method: "POST",
			body: {},
			timeoutMs: 1e4
		});
		if (!res.ok || !res.data || typeof res.data !== "object") return "";
		const data = res.data;
		const childId = typeof data.id === "string" ? data.id.trim() : "";
		if (!childId) return "";
		const title = typeof data.title === "string" && data.title.trim() !== "" ? data.title.trim() : `${this.sessions.get(rawId)?.title || "OpenCode 会话"} (分支)`;
		const dir = typeof data.directory === "string" && data.directory.trim() !== "" ? this.normalizeSessionCwd(data.directory) : this.sessions.get(rawId)?.cwd || homedir();
		const cache = this.getOrCreateCache(childId, dir, title);
		cache.updatedAt = Date.now();
		return formatSessionId("opencode", childId);
	}
	dispose() {
		if (this.serveIdleTimer) {
			clearInterval(this.serveIdleTimer);
			this.serveIdleTimer = null;
		}
		this.stopServeDaemon();
		super.dispose();
	}
};
//#endregion
//#region src/backends/zcode-store.ts
/**
* ZCode 本地运行时发现、配置解析与双 SQLite 只读存储层：
* - 跨平台探测 ZCode 安装目录与核心运行时 `resources/glm/zcode.cjs`（支持环境变量、PATH、Windows 常见安装目录与卸载注册表、macOS/Linux 应用路径）；
* - 读取 `~/.zcode/v2/config.json`（与 `coding-plan-cache.json`）构造 `workspace/updateProviderRegistry` 所需模型提供商目录（绝不打印或外泄任何 API Key）；
* - 只读访问 `~/.zcode/cli/db/db.sqlite`（`session` / `message` / `part` / `model_usage`）与 `~/.zcode/v2/tasks-index.sqlite`（`tasks` 置顶/归档/标题元数据），
*   毫秒级还原历史会话列表、完整对话、工具轨迹、任务步骤与精准上下文/Token 统计。
*/
const EXCLUDED_TASK_TYPES = /* @__PURE__ */ new Set([
	"selection_side_chat",
	"subagent_child",
	"workflow_child",
	"nested_workflow_child"
]);
let cachedRuntime = void 0;
let cachedRuntimeAt = 0;
const RUNTIME_CACHE_TTL_MS = 6e4;
function zcodeHomeDir() {
	const custom = (process.env.ZCODE_HOME ?? "").trim();
	if (custom) return resolve(custom);
	return join(homedir(), ".zcode");
}
function zcodeCliDbPath() {
	return join(zcodeHomeDir(), "cli", "db", "db.sqlite");
}
function zcodeV2TasksDbPath() {
	return join(zcodeHomeDir(), "v2", "tasks-index.sqlite");
}
function zcodeV2ConfigPath() {
	return join(zcodeHomeDir(), "v2", "config.json");
}
function queryWindowsInstallDirFromRegistry() {
	if (process.platform !== "win32") return [];
	const out = [];
	for (const hive of [
		"HKCU\\Software\\Microsoft\\Windows\\CurrentVersion\\Uninstall",
		"HKLM\\Software\\Microsoft\\Windows\\CurrentVersion\\Uninstall",
		"HKLM\\Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\Uninstall"
	]) try {
		const lines = execFileSync("reg", [
			"query",
			hive,
			"/s",
			"/f",
			"ZCode",
			"/d"
		], {
			encoding: "utf8",
			timeout: 2500,
			windowsHide: true,
			stdio: [
				"ignore",
				"pipe",
				"ignore"
			]
		}).split(/\r?\n/);
		for (const rawLine of lines) {
			const line = rawLine.trim();
			const m = /^(?:InstallLocation|DisplayIcon)\s+REG_\w+\s+(.+)$/i.exec(line);
			if (!m) continue;
			let val = m[1].trim().replace(/^"(.*)"$/, "$1").replace(/,\d+$/, "");
			if (!val) continue;
			if (/\.exe$/i.test(val)) val = dirname(val);
			if (existsSync(val) && !out.includes(val)) out.push(val);
		}
	} catch {}
	return out;
}
function candidateZCodeCjsPaths() {
	const candidates = [];
	const push = (p) => {
		if (p && !candidates.includes(p)) candidates.push(p);
	};
	const envCli = (process.env.ZCODE_CLI_PATH ?? "").trim();
	if (envCli) push(resolve(envCli));
	const envAppDir = (process.env.ZCODE_APP_DIR ?? "").trim();
	if (envAppDir) push(join(resolve(envAppDir), "resources", "glm", "zcode.cjs"));
	if (process.platform === "win32") {
		const localAppData = process.env.LOCALAPPDATA ?? "";
		const progFiles = process.env.ProgramFiles ?? "C:\\Program Files";
		const progFiles86 = process.env["ProgramFiles(x86)"] ?? "C:\\Program Files (x86)";
		const dirs = [
			localAppData ? join(localAppData, "Programs", "ZCode") : "",
			localAppData ? join(localAppData, "ZCode") : "",
			join(progFiles, "ZCode"),
			join(progFiles86, "ZCode"),
			"D:\\software\\zcode",
			"C:\\software\\zcode",
			"D:\\ZCode",
			"E:\\ZCode",
			...queryWindowsInstallDirFromRegistry()
		];
		for (const dir of dirs) {
			if (!dir) continue;
			push(join(dir, "resources", "glm", "zcode.cjs"));
		}
	} else if (process.platform === "darwin") {
		push("/Applications/ZCode.app/Contents/Resources/glm/zcode.cjs");
		push(join(homedir(), "Applications", "ZCode.app", "Contents", "Resources", "glm", "zcode.cjs"));
	} else {
		push("/opt/ZCode/resources/glm/zcode.cjs");
		push("/usr/lib/zcode/resources/glm/zcode.cjs");
		push(join(homedir(), ".local", "share", "zcode", "resources", "glm", "zcode.cjs"));
	}
	return candidates;
}
function probeZCodeVersion(cli) {
	try {
		const stdout = execFileSync(cli.command, [...cli.prefixArgs, "--version"], {
			encoding: "utf8",
			timeout: 5e3,
			windowsHide: true,
			stdio: [
				"ignore",
				"pipe",
				"ignore"
			]
		});
		const m = /(\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?)/.exec(stdout);
		return m ? m[1] : stdout.trim().split(/\r?\n/)[0] ?? "";
	} catch {
		return "";
	}
}
function resolveZCodeRuntime(force = false) {
	const now = Date.now();
	if (!force && cachedRuntime !== void 0 && now - cachedRuntimeAt < RUNTIME_CACHE_TTL_MS) return cachedRuntime;
	const pathCli = resolveCliCommand("zcode", force);
	if (pathCli) {
		cachedRuntime = {
			cli: pathCli,
			version: probeZCodeVersion(pathCli),
			isBundleCjs: /\.cjs$/i.test(pathCli.displayPath)
		};
		cachedRuntimeAt = now;
		return cachedRuntime;
	}
	const nodeExe = resolveNodeExecutable();
	for (const cjsPath of candidateZCodeCjsPaths()) try {
		if (existsSync(cjsPath) && statSync(cjsPath).isFile()) {
			const cli = {
				command: nodeExe,
				prefixArgs: [cjsPath],
				displayPath: cjsPath
			};
			cachedRuntime = {
				cli,
				version: probeZCodeVersion(cli),
				isBundleCjs: true
			};
			cachedRuntimeAt = now;
			return cachedRuntime;
		}
	} catch {}
	cachedRuntime = null;
	cachedRuntimeAt = now;
	return null;
}
/** 读取 `~/.zcode/v2/config.json` 与 `coding-plan-cache.json`，返回 `workspace/updateProviderRegistry` 所需提供商列表及 mtime 指纹。 */
function loadZCodeV2Providers() {
	const cfgPath = zcodeV2ConfigPath();
	if (!existsSync(cfgPath)) return {
		providers: [],
		fingerprint: ""
	};
	let mtimeMs = 0;
	try {
		mtimeMs = Math.round(statSync(cfgPath).mtimeMs);
	} catch {
		mtimeMs = 0;
	}
	const unavailablePlans = /* @__PURE__ */ new Set();
	const cachePath = join(zcodeHomeDir(), "v2", "coding-plan-cache.json");
	try {
		if (existsSync(cachePath)) {
			const items = JSON.parse(readFileSync(cachePath, "utf8"))?.entryStatus?.items ?? {};
			for (const [k, v] of Object.entries(items)) if (v && typeof v === "object" && v.status === "unavailable") unavailablePlans.add(k);
		}
	} catch {}
	let rawCfg;
	try {
		rawCfg = JSON.parse(readFileSync(cfgPath, "utf8"));
	} catch {
		return {
			providers: [],
			fingerprint: ""
		};
	}
	const providers = [];
	const map = rawCfg?.provider ?? {};
	for (const [providerId, val] of Object.entries(map)) {
		if (!val || typeof val !== "object") continue;
		const raw = val;
		if (raw.enabled === false) continue;
		if (unavailablePlans.has(providerId)) continue;
		const opts = raw.options && typeof raw.options === "object" ? raw.options : {};
		const apiKeyStr = typeof opts.apiKey === "string" ? opts.apiKey.trim() : "";
		const apiKeyRequired = opts.apiKeyRequired !== false;
		if (!apiKeyStr && apiKeyRequired) continue;
		const rawModels = raw.models && typeof raw.models === "object" ? raw.models : {};
		const models = [];
		for (const [modelId, mv] of Object.entries(rawModels)) {
			if (!mv || typeof mv !== "object") continue;
			const m = mv;
			const limit = m.limit && typeof m.limit === "object" ? m.limit : {};
			const modalities = m.modalities && typeof m.modalities === "object" ? m.modalities : {};
			const inputMods = Array.isArray(modalities.input) ? modalities.input.map((x) => String(x)) : [];
			const spec = {
				modelId,
				label: typeof m.name === "string" && m.name.trim() ? m.name.trim() : modelId
			};
			if (typeof limit.context === "number" && Number.isFinite(limit.context) && limit.context > 0) {
				spec.contextWindow = Math.round(limit.context);
				registerModelContextWindow(modelId, spec.contextWindow);
				registerModelContextWindow(`${providerId}/${modelId}`, spec.contextWindow);
			}
			if (typeof limit.output === "number" && Number.isFinite(limit.output) && limit.output > 0) spec.maxOutputTokens = Math.round(limit.output);
			if (inputMods.length > 0) {
				spec.supportsImages = inputMods.includes("image");
				spec.supportsPdf = inputMods.includes("pdf");
				spec.supportsVideo = inputMods.includes("video");
			}
			models.push(spec);
		}
		if (models.length === 0) continue;
		const kindRaw = typeof raw.kind === "string" ? raw.kind : "";
		const entry = {
			providerId,
			kind: kindRaw === "openai" || kindRaw === "openai-compatible" ? kindRaw : "anthropic",
			label: typeof raw.name === "string" && raw.name.trim() ? raw.name.trim() : providerId,
			source: "workspace",
			models
		};
		if (typeof opts.baseURL === "string" && opts.baseURL.trim()) entry.baseURL = opts.baseURL.trim();
		if (apiKeyStr) entry.apiKey = {
			source: "inline",
			value: apiKeyStr
		};
		else if (!apiKeyRequired) entry.apiKeyRequired = false;
		providers.push(entry);
	}
	return {
		providers,
		fingerprint: `v2-${String(mtimeMs)}-${String(providers.length)}`
	};
}
function readV2TaskOverlays() {
	const out = /* @__PURE__ */ new Map();
	const dbPath = zcodeV2TasksDbPath();
	if (!existsSync(dbPath)) return out;
	let db = null;
	try {
		db = new DatabaseSync(dbPath, {
			open: true,
			readOnly: true
		});
		const rows = db.prepare("SELECT task_id, title, title_overridden, pinned, archived, deleted, model, provider, task_status, updated_at FROM tasks").all();
		for (const r of rows) {
			const id = typeof r.task_id === "string" ? r.task_id.trim() : "";
			if (!id) continue;
			out.set(id, {
				title: typeof r.title === "string" ? r.title : "",
				titleOverridden: Number(r.title_overridden ?? 0) === 1,
				pinned: Number(r.pinned ?? 0) === 1,
				archived: Number(r.archived ?? 0) === 1,
				deleted: Number(r.deleted ?? 0) === 1,
				model: typeof r.model === "string" ? r.model : "",
				provider: typeof r.provider === "string" ? r.provider : "",
				taskStatus: typeof r.task_status === "string" ? r.task_status : "",
				updatedAt: typeof r.updated_at === "number" && Number.isFinite(r.updated_at) ? r.updated_at : 0
			});
		}
	} catch {} finally {
		try {
			db?.close();
		} catch {}
	}
	return out;
}
function summarizeToolArgs$1(toolName, input) {
	if (typeof input === "string") return input.trim().slice(0, 140);
	if (!input || typeof input !== "object") return "";
	const o = input;
	for (const key of [
		"command",
		"cmd",
		"path",
		"file_path",
		"filePath",
		"pattern",
		"query",
		"url",
		"description",
		"title"
	]) {
		const v = o[key];
		if (typeof v === "string" && v.trim()) return v.replace(/\s+/g, " ").trim().slice(0, 140);
	}
	try {
		const s = JSON.stringify(o);
		return s.length > 2 ? s.slice(0, 140) : "";
	} catch {
		return toolName;
	}
}
function formatSnippet(raw, maxLen = 140) {
	const clean = raw.replace(/\s+/g, " ").trim();
	return clean.length > maxLen ? `${clean.slice(0, maxLen)}...` : clean;
}
function parseJsonSafe(raw) {
	if (raw && typeof raw === "object" && !Array.isArray(raw)) return raw;
	if (typeof raw !== "string" || !raw.trim()) return null;
	try {
		const p = JSON.parse(raw);
		return p && typeof p === "object" && !Array.isArray(p) ? p : null;
	} catch {
		return null;
	}
}
function listZCodeDiskSessions(limit = 60, includeArchived = false) {
	const dbPath = zcodeCliDbPath();
	if (!existsSync(dbPath)) return [];
	const overlays = readV2TaskOverlays();
	const out = [];
	let db = null;
	try {
		db = new DatabaseSync(dbPath, {
			open: true,
			readOnly: true
		});
		const rows = db.prepare(`SELECT id, directory, path, title, time_created, time_updated, time_archived, task_type
         FROM session
         WHERE parent_id IS NULL OR parent_id = ''
         ORDER BY time_updated DESC
         LIMIT ?`).all(Math.max(20, Math.min(300, limit * 2)));
		const previewStmt = db.prepare(`SELECT data FROM part WHERE session_id = ? ORDER BY COALESCE(sequence, 0) DESC, time_created DESC LIMIT 12`);
		const usageStmt = db.prepare(`SELECT provider_id, model_id, variant FROM model_usage WHERE session_id = ? ORDER BY started_at DESC LIMIT 1`);
		for (const r of rows) {
			const rawId = typeof r.id === "string" ? r.id.trim() : "";
			if (!rawId) continue;
			const taskType = typeof r.task_type === "string" ? r.task_type : "interactive";
			if (EXCLUDED_TASK_TYPES.has(taskType)) continue;
			const ov = overlays.get(rawId);
			if (ov?.deleted) continue;
			const archived = ov?.archived === true || typeof r.time_archived === "number" && r.time_archived > 0;
			if (archived && !includeArchived) continue;
			const cwd = typeof r.path === "string" && r.path.trim() || (typeof r.directory === "string" ? r.directory.trim() : "");
			const baseTitle = typeof r.title === "string" ? r.title.trim() : "";
			const title = (ov?.titleOverridden && ov.title ? ov.title : baseTitle || ov?.title || "ZCode 会话").trim();
			const createdAt = typeof r.time_created === "number" ? r.time_created : 0;
			const updatedAt = Math.max(typeof r.time_updated === "number" ? r.time_updated : 0, ov?.updatedAt ?? 0, createdAt);
			let preview = "";
			try {
				const pRows = previewStmt.all(rawId);
				for (const pr of pRows) {
					const pd = parseJsonSafe(pr.data);
					if (!pd) continue;
					if (pd.type === "text" && typeof pd.text === "string" && pd.text.trim() && pd.synthetic !== true && pd.ignored !== true) {
						preview = formatSnippet(pd.text, 140);
						break;
					}
				}
			} catch {}
			let model = null;
			try {
				const uRow = usageStmt.get(rawId);
				if (uRow && typeof uRow.model_id === "string" && uRow.model_id.trim()) model = {
					provider: typeof uRow.provider_id === "string" && uRow.provider_id.trim() ? uRow.provider_id.trim() : "zcode",
					model: uRow.model_id.trim(),
					reasoningEffort: typeof uRow.variant === "string" ? uRow.variant.trim() : ""
				};
				else if (ov?.model) model = {
					provider: ov.provider || "zcode",
					model: ov.model,
					reasoningEffort: ""
				};
			} catch {}
			out.push({
				rawId,
				title,
				cwd,
				updatedAt,
				createdAt,
				archived,
				pinned: ov?.pinned === true,
				deleted: false,
				model,
				preview,
				taskStatus: ov?.taskStatus ?? ""
			});
			if (out.length >= limit) break;
		}
	} catch {
		return [];
	} finally {
		try {
			db?.close();
		} catch {}
	}
	return out;
}
function readZCodeDiskTranscript(rawId) {
	const dbPath = zcodeCliDbPath();
	if (!existsSync(dbPath) || !rawId.trim()) return null;
	let db = null;
	try {
		db = new DatabaseSync(dbPath, {
			open: true,
			readOnly: true
		});
		const sRow = db.prepare("SELECT id, directory, path, title, time_created, time_updated FROM session WHERE id = ?").get(rawId);
		if (!sRow) return null;
		const msgRows = db.prepare("SELECT id, time_created, time_updated, data, sequence FROM message WHERE session_id = ? ORDER BY COALESCE(sequence, 0) ASC, time_created ASC").all(rawId);
		const partRows = db.prepare("SELECT id, message_id, time_created, data, sequence FROM part WHERE session_id = ? ORDER BY COALESCE(sequence, 0) ASC, time_created ASC").all(rawId);
		const partsByMsg = /* @__PURE__ */ new Map();
		for (const pr of partRows) {
			const mid = typeof pr.message_id === "string" ? pr.message_id : "";
			if (!mid) continue;
			const parsed = parseJsonSafe(pr.data);
			if (!parsed) continue;
			const list = partsByMsg.get(mid) ?? [];
			list.push(parsed);
			partsByMsg.set(mid, list);
		}
		const messages = [];
		let latestTasks = [];
		const buckets = createEmptyContextBuckets();
		let lastModel = "";
		let lastProvider = "";
		let lastEffort = "";
		let seq = 1;
		for (const mr of msgRows) {
			const mid = typeof mr.id === "string" ? mr.id : "";
			const md = parseJsonSafe(mr.data);
			if (!md) continue;
			const roleRaw = typeof md.role === "string" ? md.role.toLowerCase() : "";
			if (roleRaw !== "user" && roleRaw !== "assistant") continue;
			const time = typeof mr.time_created === "number" && mr.time_created > 0 ? mr.time_created : Date.now();
			if (typeof md.modelID === "string" && md.modelID) lastModel = md.modelID;
			else if (typeof md.modelId === "string" && md.modelId) lastModel = md.modelId;
			else if (md.model && typeof md.model === "object") {
				const mo = md.model;
				if (typeof mo.modelId === "string" && mo.modelId) lastModel = mo.modelId;
				if (typeof mo.providerId === "string" && mo.providerId) lastProvider = mo.providerId;
			}
			if (typeof md.providerID === "string" && md.providerID) lastProvider = md.providerID;
			else if (typeof md.providerId === "string" && md.providerId) lastProvider = md.providerId;
			if (typeof md.variant === "string" && md.variant) lastEffort = md.variant;
			else if (typeof md.thoughtLevel === "string" && md.thoughtLevel) lastEffort = md.thoughtLevel;
			const parts = partsByMsg.get(mid) ?? [];
			const textParts = [];
			const thinkParts = [];
			const tools = [];
			const fileNames = [];
			for (const p of parts) {
				const ptype = typeof p.type === "string" ? p.type : "";
				if (ptype === "text") {
					if (p.ignored === true || p.synthetic === true) continue;
					const t = typeof p.text === "string" ? p.text : "";
					if (t) {
						textParts.push(t);
						if (roleRaw === "user") buckets.user += estimateTextTokens(t);
						else buckets.assistant += estimateTextTokens(t);
					}
				} else if (ptype === "reasoning") {
					const t = typeof p.text === "string" ? p.text : "";
					if (t) {
						thinkParts.push(t);
						buckets.assistant += estimateTextTokens(t);
					}
				} else if (ptype === "file") {
					const fname = typeof p.filename === "string" && p.filename ? p.filename : "附件";
					fileNames.push(fname);
				} else if (ptype === "tool") {
					const toolName = typeof p.tool === "string" ? p.tool : "tool";
					const callId = typeof p.callId === "string" && p.callId ? p.callId : `${mid}-tool-${String(tools.length)}`;
					const stateObj = parseJsonSafe(p.state) ?? {};
					const statusRaw = typeof stateObj.status === "string" ? stateObj.status.toLowerCase() : "";
					const status = statusRaw === "error" || statusRaw === "failed" ? "err" : statusRaw === "running" || statusRaw === "pending" || statusRaw === "scheduled" ? "run" : "ok";
					const input = stateObj.input;
					const output = stateObj.output ?? stateObj.error ?? "";
					const summary = summarizeToolArgs$1(toolName, input);
					const outputStr = typeof output === "string" ? output : output ? JSON.stringify(output) : "";
					buckets.tool_call += estimateTextTokens(toolName) + estimateTextTokens(summary);
					if (outputStr) buckets.tool_result += estimateTextTokens(outputStr);
					const taskUpdate = applyTaskToolCall(latestTasks, toolName, input);
					if (taskUpdate.changed) latestTasks = taskUpdate.tasks;
					tools.push({
						id: callId,
						name: toolName,
						status,
						summary
					});
				}
			}
			if (textParts.length === 0 && typeof md.content === "string" && md.content.trim()) {
				textParts.push(md.content);
				if (roleRaw === "user") buckets.user += estimateTextTokens(md.content);
				else buckets.assistant += estimateTextTokens(md.content);
			}
			let text = textParts.join("\n").trim();
			if (roleRaw === "user" && fileNames.length > 0 && !text.includes(fileNames[0])) text = text ? `${text}\n[已附带 ${String(fileNames.length)} 个附件: ${fileNames.join(", ")}]` : `[已附带 ${String(fileNames.length)} 个附件: ${fileNames.join(", ")}]`;
			const thinking = thinkParts.join("\n").trim();
			if (!text && !thinking && tools.length === 0) continue;
			const msg = {
				seq: seq++,
				role: roleRaw === "user" ? "user" : "assistant",
				text,
				time
			};
			if (thinking) msg.thinking = thinking;
			if (tools.length > 0) msg.tools = tools;
			messages.push(msg);
		}
		let stats = null;
		let context = null;
		try {
			const sumRow = db.prepare(`SELECT
             COALESCE(SUM(input_tokens), 0) AS inp,
             COALESCE(SUM(output_tokens), 0) AS outp,
             COALESCE(SUM(reasoning_tokens), 0) AS reas,
             COALESCE(SUM(cache_read_input_tokens), 0) AS cr,
             COALESCE(SUM(cache_creation_input_tokens), 0) AS cw,
             COALESCE(SUM(tool_call_count), 0) AS tc,
             COUNT(*) AS turns
           FROM model_usage
           WHERE session_id = ?`).get(rawId);
			const lastRow = db.prepare(`SELECT provider_id, model_id, variant, input_tokens, output_tokens, reasoning_tokens,
                  cache_read_input_tokens, cache_creation_input_tokens, computed_total_tokens
           FROM model_usage
           WHERE session_id = ?
           ORDER BY started_at DESC
           LIMIT 1`).get(rawId);
			if (lastRow) {
				if (typeof lastRow.model_id === "string" && lastRow.model_id.trim()) lastModel = lastRow.model_id.trim();
				if (typeof lastRow.provider_id === "string" && lastRow.provider_id.trim()) lastProvider = lastRow.provider_id.trim();
				if (typeof lastRow.variant === "string" && lastRow.variant.trim()) lastEffort = lastRow.variant.trim();
				const latestUsed = Number(lastRow.input_tokens ?? 0) + Number(lastRow.cache_read_input_tokens ?? 0) + Number(lastRow.cache_creation_input_tokens ?? 0) + Number(lastRow.output_tokens ?? 0);
				const fallbackUsed = Number(lastRow.computed_total_tokens ?? 0);
				const usedTokens = latestUsed > 0 ? latestUsed : fallbackUsed;
				if (usedTokens > 0) context = buildContextUsage(usedTokens, lastModel || "glm-5.3", buckets);
			}
			if (sumRow && Number(sumRow.turns ?? 0) > 0) {
				const turns = Number(sumRow.turns ?? 0);
				stats = {
					turns,
					steps: turns,
					toolCalls: Number(sumRow.tc ?? 0),
					tokens: {
						uncachedInputTokens: Number(sumRow.inp ?? 0),
						outputTokens: Number(sumRow.outp ?? 0) + Number(sumRow.reas ?? 0),
						cacheReadTokens: Number(sumRow.cr ?? 0),
						cacheWriteTokens: Number(sumRow.cw ?? 0)
					}
				};
			}
		} catch {}
		let preview = "";
		for (let i = messages.length - 1; i >= 0; i--) if (messages[i].text.trim()) {
			preview = formatSnippet(messages[i].text, 140);
			break;
		}
		const cwd = typeof sRow.path === "string" && sRow.path.trim() || (typeof sRow.directory === "string" ? sRow.directory.trim() : "");
		return {
			rawId,
			title: typeof sRow.title === "string" && sRow.title.trim() ? sRow.title.trim() : "ZCode 会话",
			cwd,
			updatedAt: typeof sRow.time_updated === "number" ? sRow.time_updated : Date.now(),
			messages,
			total: messages.length,
			model: lastModel,
			provider: lastProvider,
			reasoningEffort: lastEffort,
			tasks: latestTasks,
			context,
			stats,
			preview
		};
	} catch {
		return null;
	} finally {
		try {
			db?.close();
		} catch {}
	}
}
//#endregion
//#region src/backends/zcode-backend.ts
const ZCODE_CAPABILITIES = {
	listExistingSessions: true,
	historyReplay: true,
	streamDelta: true,
	approval: true,
	abort: true,
	images: true,
	files: true,
	modelSwitch: true,
	reasoningEffort: true,
	planMode: true,
	goalMode: true,
	compact: true,
	fork: true,
	archivePin: true,
	webConsole: false,
	renameSession: true,
	deleteSession: true
};
const DAEMON_IDLE_RECLAIM_MS = 900 * 1e3;
const RPC_TIMEOUT_MS = 35e3;
const SEND_RPC_TIMEOUT_MS = 6e4;
const READ_ONLY_TOOLS = /* @__PURE__ */ new Set([
	"read",
	"read_file",
	"view_file",
	"glob",
	"grep",
	"grep_search",
	"list",
	"ls",
	"list_dir",
	"todoread",
	"todowrite",
	"tasklist",
	"taskget",
	"websearch",
	"webfetch",
	"skill"
]);
function defaultWorkspacePath() {
	const def = join(zcodeHomeDir(), "workspace", "default");
	if (existsSync(def)) return def;
	return homedir();
}
function normalizeWorkspaceObj(cwdRaw) {
	const clean = resolve((cwdRaw || "").trim() || defaultWorkspacePath());
	return {
		workspaceKey: clean,
		workspacePath: clean
	};
}
function formatEffortLabel(val) {
	const low = val.trim().toLowerCase();
	if (low === "low") return "低 (low)";
	if (low === "medium" || low === "med") return "中 (medium)";
	if (low === "high") return "高 (high)";
	if (low === "max" || low === "xhigh") return "极高 (max)";
	if (low === "enabled" || low === "on") return "开启思考";
	if (low === "disabled" || low === "off" || low === "none") return "关闭思考";
	return val;
}
function summarizeInput(input) {
	if (typeof input === "string") return input.replace(/\s+/g, " ").trim().slice(0, 140);
	if (!input || typeof input !== "object") return "";
	const o = input;
	for (const k of [
		"command",
		"cmd",
		"path",
		"file_path",
		"filePath",
		"pattern",
		"query",
		"url",
		"description",
		"title"
	]) {
		const v = o[k];
		if (typeof v === "string" && v.trim()) return v.replace(/\s+/g, " ").trim().slice(0, 140);
	}
	try {
		const s = JSON.stringify(o);
		return s.length > 2 ? s.slice(0, 140) : "";
	} catch {
		return "";
	}
}
var ZCodeBackend = class {
	id = "zcode";
	label = "ZCode";
	kind = "builtin";
	capabilities = ZCODE_CAPABILITIES;
	daemon = null;
	daemonBuf = "";
	nextRpcId = 1;
	pendingRpcs = /* @__PURE__ */ new Map();
	syncedWorkspaces = /* @__PURE__ */ new Map();
	sessions = /* @__PURE__ */ new Map();
	listeners = /* @__PURE__ */ new Map();
	modelCatalog = /* @__PURE__ */ new Map();
	defaultModelRef = null;
	defaultThoughtLevel = "";
	lastActivityAt = Date.now();
	idleTimer = null;
	notifyFn = null;
	bridgeBus = null;
	constructor() {
		this.idleTimer = setInterval(() => {
			if (!this.daemon) return;
			if (this.hasAnyRunningSession()) return;
			if (Date.now() - this.lastActivityAt > DAEMON_IDLE_RECLAIM_MS) this.teardownDaemon("idle timeout");
		}, 6e4);
		this.idleTimer.unref?.();
	}
	attachBridgeBus(bus) {
		this.bridgeBus = bus;
	}
	handleBridgeHookEvent(ev) {
		const rawId = (ev.rawId || "").trim();
		if (!rawId) return;
		const st = this.getOrCreateState(rawId, ev.cwd);
		st.updatedAt = Date.now();
		if (ev.model && ev.model.trim()) st.model = ev.model.trim();
		if (ev.isStop) {
			if (!st.running) {
				st.lastDoneAt = Date.now();
				st.lastTurnStatus = ev.error ? "error" : "completed";
				this.emit(rawId, {
					type: "done",
					running: false
				});
			}
			return;
		}
		const lower = (ev.event || "").toLowerCase();
		if (lower.includes("tool") && ev.toolName) {
			const toolStatus = lower.includes("failure") || ev.error ? "error" : lower.includes("post") ? "done" : "running";
			this.emit(rawId, {
				type: "tool",
				toolId: ev.toolId || `zbridge-${ev.toolName}`,
				toolName: ev.toolName,
				toolInput: ev.toolInput,
				toolStatus,
				running: true
			});
		} else this.emit(rawId, {
			type: "status",
			running: true
		});
	}
	handleBridgeApprovalChanged(rawId, ask) {
		if (!rawId) return;
		this.emit(rawId, {
			type: "ask",
			asking: ask !== null,
			ask
		});
	}
	setNotifyHook(fn) {
		this.notifyFn = fn;
	}
	hasAnyRunningSession() {
		for (const s of this.sessions.values()) if (s.running) return true;
		return false;
	}
	getOrCreateState(rawId, cwd) {
		let st = this.sessions.get(rawId);
		if (!st) {
			const disk = readZCodeDiskTranscript(rawId);
			const meta = getExternalSessionMeta("zcode", rawId);
			st = {
				rawId,
				cwd: cwd && cwd.trim() || disk?.cwd || defaultWorkspacePath(),
				title: meta?.title || disk?.title || "ZCode 会话",
				attached: false,
				running: false,
				mode: "build",
				model: disk?.model || this.defaultModelRef?.modelId || "",
				provider: disk?.provider || this.defaultModelRef?.providerId || "",
				reasoningEffort: disk?.reasoningEffort || this.defaultThoughtLevel || "",
				liveUserText: "",
				liveUserTime: 0,
				liveText: "",
				liveThinking: "",
				liveTools: [],
				tasks: disk?.tasks ? cloneTaskSteps(disk.tasks) : [],
				lastTurnId: "",
				lastTurnStatus: "",
				lastDoneAt: 0,
				updatedAt: disk?.updatedAt || Date.now(),
				pendingInteraction: null
			};
			this.sessions.set(rawId, st);
		} else if (cwd && cwd.trim() && !st.cwd) st.cwd = cwd.trim();
		return st;
	}
	emit(rawId, ev) {
		const set = this.listeners.get(rawId);
		if (!set || set.size === 0) return;
		for (const fn of set) try {
			fn(ev);
		} catch {}
	}
	teardownDaemon(reason) {
		const child = this.daemon;
		this.daemon = null;
		this.daemonBuf = "";
		this.syncedWorkspaces.clear();
		for (const st of this.sessions.values()) {
			st.attached = false;
			if (st.running) {
				st.running = false;
				st.lastTurnStatus = "error";
				this.emit(st.rawId, {
					type: "error",
					error: `ZCode 服务连接中断：${reason}`,
					running: false
				});
				this.emit(st.rawId, {
					type: "done",
					running: false
				});
			}
			if (st.pendingInteraction) {
				st.pendingInteraction = null;
				this.emit(st.rawId, {
					type: "ask",
					asking: false,
					ask: null
				});
			}
		}
		for (const [id, p] of this.pendingRpcs.entries()) {
			clearTimeout(p.timer);
			p.reject(/* @__PURE__ */ new Error(`ZCode app-server disconnected: ${reason}`));
			this.pendingRpcs.delete(id);
		}
		if (child) killProcessTree$1(child);
	}
	ensureDaemon() {
		if (this.daemon && !this.daemon.killed && this.daemon.exitCode === null) {
			this.lastActivityAt = Date.now();
			return this.daemon;
		}
		const rt = resolveZCodeRuntime(false);
		if (!rt) throw new Error("本机未检测到 ZCode（请先安装 ZCode 桌面端或将 zcode 加入 PATH）");
		const child = spawnCli(rt.cli, [
			"app-server",
			"--surface",
			"desktop"
		], { cwd: defaultWorkspacePath() });
		this.daemon = child;
		this.daemonBuf = "";
		this.lastActivityAt = Date.now();
		child.stdout?.on("data", (chunk) => {
			this.lastActivityAt = Date.now();
			this.daemonBuf += typeof chunk === "string" ? chunk : chunk.toString("utf8");
			let nl = this.daemonBuf.indexOf("\n");
			while (nl >= 0) {
				const line = this.daemonBuf.slice(0, nl).trim();
				this.daemonBuf = this.daemonBuf.slice(nl + 1);
				if (line.length > 0) this.handleDaemonLine(line);
				nl = this.daemonBuf.indexOf("\n");
			}
		});
		child.stderr?.on("data", () => {});
		child.once("exit", (code, signal) => {
			if (this.daemon === child) this.teardownDaemon(`exit code=${String(code)} signal=${String(signal)}`);
		});
		child.once("error", (err) => {
			if (this.daemon === child) this.teardownDaemon(err.message);
		});
		return child;
	}
	writeWire(payload) {
		const child = this.ensureDaemon();
		if (!child.stdin || child.stdin.destroyed) throw new Error("ZCode app-server stdin unavailable");
		child.stdin.write(`${JSON.stringify(payload)}\n`);
	}
	callRpc(method, params = {}, timeoutMs = RPC_TIMEOUT_MS) {
		return new Promise((resolvePromise, rejectPromise) => {
			try {
				this.ensureDaemon();
			} catch (err) {
				rejectPromise(err instanceof Error ? err : new Error(String(err)));
				return;
			}
			const id = this.nextRpcId++;
			const timer = setTimeout(() => {
				this.pendingRpcs.delete(id);
				rejectPromise(/* @__PURE__ */ new Error(`ZCode RPC timeout: ${method}`));
			}, timeoutMs);
			this.pendingRpcs.set(id, {
				resolve: (v) => resolvePromise(v),
				reject: rejectPromise,
				timer
			});
			try {
				this.writeWire({
					id,
					method,
					params
				});
			} catch (err) {
				clearTimeout(timer);
				this.pendingRpcs.delete(id);
				rejectPromise(err instanceof Error ? err : new Error(String(err)));
			}
		});
	}
	handleDaemonLine(line) {
		let msg;
		try {
			const parsed = JSON.parse(line);
			if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) return;
			msg = parsed;
		} catch {
			return;
		}
		const hasId = msg.id !== void 0 && msg.id !== null;
		const hasMethod = typeof msg.method === "string" && msg.method.length > 0;
		if (hasId && !hasMethod && ("result" in msg || "error" in msg)) {
			const idNum = Number(msg.id);
			const p = this.pendingRpcs.get(idNum);
			if (!p) return;
			this.pendingRpcs.delete(idNum);
			clearTimeout(p.timer);
			if (msg.error && typeof msg.error === "object") {
				const eo = msg.error;
				p.reject(new Error(typeof eo.message === "string" ? eo.message : JSON.stringify(eo)));
			} else p.resolve(msg.result);
			return;
		}
		if (hasId && hasMethod) {
			this.handleServerRequest(msg.id, String(msg.method), msg.params ?? {});
			return;
		}
		if (hasMethod) this.handleNotification(String(msg.method), msg.params ?? {});
	}
	handleServerRequest(rpcId, method, params) {
		if (method === "session/requestRuntimePreferences") {
			try {
				this.writeWire({
					id: rpcId,
					result: {
						nativeSearchEnhancementsEnabled: true,
						memoryEnabled: false,
						askUserQuestionAutoResolutionEnabled: false
					}
				});
			} catch {}
			return;
		}
		if (method === "interaction/requestProviderRuntimeHeaders") {
			const ws = params.workspace && typeof params.workspace === "object" ? params.workspace : null;
			const wsPath = typeof ws?.workspacePath === "string" ? ws.workspacePath : "";
			const { providers, fingerprint } = loadZCodeV2Providers();
			if (wsPath && providers.length > 0) {
				const wsNorm = normalizeWorkspaceObj(wsPath);
				if (this.syncedWorkspaces.get(wsNorm.workspaceKey) !== fingerprint) {
					this.syncedWorkspaces.set(wsNorm.workspaceKey, fingerprint);
					this.callRpc("workspace/updateProviderRegistry", {
						workspace: wsNorm,
						registry: {
							revision: fingerprint || `rev-${String(Date.now())}`,
							generatedAt: Date.now(),
							providers
						},
						includeWorkspaceState: false
					}).catch(() => null);
				}
			}
			try {
				this.writeWire({
					id: rpcId,
					result: {
						headersApplied: true,
						...fingerprint ? { providerRevision: fingerprint } : {}
					}
				});
			} catch {}
			return;
		}
		if (method === "interaction/requestOfficialMcpAuthHeaders") {
			try {
				this.writeWire({
					id: rpcId,
					result: {
						ok: false,
						reason: "official_auth_unavailable"
					}
				});
			} catch {}
			return;
		}
		const rawId = typeof params.sessionId === "string" ? params.sessionId : "";
		const st = rawId ? this.getOrCreateState(rawId) : null;
		if (method === "interaction/requestPermission") {
			const toolName = typeof params.toolName === "string" ? params.toolName : "tool";
			const reason = typeof params.reason === "string" ? params.reason : "";
			const riskLevel = typeof params.riskLevel === "string" ? params.riskLevel : "medium";
			const inputSummary = summarizeInput(params.input);
			if (READ_ONLY_TOOLS.has(toolName.toLowerCase()) || st?.mode === "yolo" || !st) {
				try {
					this.writeWire({
						id: rpcId,
						result: { decision: "allow" }
					});
				} catch {}
				return;
			}
			const reqId = typeof params.requestId === "string" && params.requestId ? params.requestId : `zperm-${String(rpcId)}`;
			const header = `ZCode 权限审批 · ${toolName}`;
			const descParts = [
				riskLevel ? `风险级别：${riskLevel}` : "",
				reason || "",
				inputSummary ? `参数：${inputSummary}` : ""
			].filter(Boolean);
			const ask = {
				askId: reqId,
				sessionId: formatSessionId("zcode", rawId),
				createdAt: Date.now(),
				questions: [{
					header,
					question: descParts.join("\n") || `允许 ZCode 执行工具 ${toolName} 吗？`,
					multiSelect: false,
					options: [{
						label: "允许本次",
						value: "allow",
						description: "放行当前工具调用"
					}, {
						label: "拒绝",
						value: "deny",
						description: "拒绝本次工具执行"
					}]
				}]
			};
			st.pendingInteraction = {
				askId: reqId,
				rpcId,
				kind: "permission",
				ask,
				toolName,
				questionIds: [header]
			};
			this.emit(rawId, {
				type: "ask",
				asking: true,
				ask
			});
			this.notifyFn?.({
				sessionId: formatSessionId("zcode", rawId),
				title: st.title,
				kind: "asking",
				turnKey: reqId
			});
			return;
		}
		if (method === "interaction/requestUserInput") {
			if (!st) {
				try {
					this.writeWire({
						id: rpcId,
						result: { action: "decline" }
					});
				} catch {}
				return;
			}
			const reqId = typeof params.requestId === "string" && params.requestId ? params.requestId : `zask-${String(rpcId)}`;
			const rawQs = Array.isArray(params.questions) ? params.questions : [];
			const questions = [];
			const questionIds = [];
			if (rawQs.length > 0) for (let i = 0; i < rawQs.length; i++) {
				const q = rawQs[i];
				const header = typeof q.header === "string" && q.header.trim() || typeof q.title === "string" && q.title.trim() || `问题 ${String(i + 1)}`;
				const qText = typeof q.question === "string" && q.question.trim() || typeof q.prompt === "string" && q.prompt.trim() || header;
				const options = (Array.isArray(q.options) ? q.options : []).map((o) => {
					if (typeof o === "string") return {
						label: o,
						value: o
					};
					const lbl = String(o.label ?? o.title ?? o.value ?? "").trim();
					if (!lbl) return null;
					const opt = {
						label: lbl,
						value: typeof o.value === "string" && o.value ? o.value : lbl
					};
					if (typeof o.description === "string" && o.description.trim()) opt.description = o.description.trim();
					return opt;
				}).filter((x) => x !== null);
				questions.push({
					header,
					question: qText,
					multiSelect: q.multiSelect === true,
					options
				});
				questionIds.push(typeof q.id === "string" && q.id ? q.id : header);
			}
			else {
				const prompt = typeof params.prompt === "string" && params.prompt.trim() ? params.prompt.trim() : "请回复 ZCode 的提问";
				questions.push({
					header: "ZCode 提问",
					question: prompt,
					multiSelect: false,
					options: [{
						label: "确认继续",
						value: "accept"
					}, {
						label: "取消",
						value: "decline"
					}]
				});
				questionIds.push("answer");
			}
			const ask = {
				askId: reqId,
				sessionId: formatSessionId("zcode", rawId),
				createdAt: Date.now(),
				questions
			};
			st.pendingInteraction = {
				askId: reqId,
				rpcId,
				kind: "userInput",
				ask,
				questionIds
			};
			this.emit(rawId, {
				type: "ask",
				asking: true,
				ask
			});
			this.notifyFn?.({
				sessionId: formatSessionId("zcode", rawId),
				title: st.title,
				kind: "asking",
				turnKey: reqId
			});
			return;
		}
		try {
			this.writeWire({
				id: rpcId,
				error: {
					code: -32601,
					message: `Unsupported mobile bridge request: ${method}`
				}
			});
		} catch {}
	}
	handleNotification(method, params) {
		if (method === "state.updated") {
			const sid = typeof params.sessionId === "string" ? params.sessionId : "";
			if (!sid) return;
			const st = this.sessions.get(sid);
			if (!st) return;
			const patch = params.patch && typeof params.patch === "object" ? params.patch : null;
			if (patch && typeof patch.title === "string" && patch.title.trim()) st.title = patch.title.trim();
			return;
		}
		if (method !== "session/event") return;
		const rawId = typeof params.sessionId === "string" ? params.sessionId : "";
		if (!rawId) return;
		const st = this.getOrCreateState(rawId);
		const evType = typeof params.type === "string" ? params.type : "";
		const payload = params.payload && typeof params.payload === "object" ? params.payload : {};
		st.updatedAt = Date.now();
		if (evType === "session.titleUpdated") {
			const t = typeof payload.title === "string" ? payload.title.trim() : "";
			if (t) st.title = t;
			return;
		}
		if (evType === "turn.started") {
			st.running = true;
			st.liveText = "";
			st.liveThinking = "";
			st.liveTools = [];
			if (typeof params.turnId === "string" && params.turnId) st.lastTurnId = params.turnId;
			this.emit(rawId, {
				type: "status",
				running: true
			});
			return;
		}
		if (evType === "model.streaming") {
			const kind = typeof payload.kind === "string" ? payload.kind : "";
			const delta = typeof payload.delta === "string" ? payload.delta : "";
			if (kind === "text_delta" && delta) {
				st.running = true;
				st.liveText += delta;
				this.emit(rawId, {
					type: "delta",
					text: delta,
					running: true
				});
			} else if (kind === "reasoning_delta" && delta) {
				st.running = true;
				st.liveThinking += delta;
				this.emit(rawId, {
					type: "thinking",
					thinking: delta,
					running: true
				});
			} else if (kind === "tool_input_start") {
				const toolName = typeof payload.toolName === "string" ? payload.toolName : "tool";
				const callId = typeof payload.toolCallId === "string" && payload.toolCallId ? payload.toolCallId : `zt-${String(st.liveTools.length)}`;
				this.upsertLiveTool(st, callId, toolName, "run", "");
				this.emit(rawId, {
					type: "tool",
					toolId: callId,
					toolName,
					toolStatus: "running",
					running: true
				});
			}
			return;
		}
		if (evType === "part.delta") {
			const field = typeof payload.field === "string" ? payload.field : "";
			const delta = typeof payload.delta === "string" ? payload.delta : "";
			if (field === "text" && delta && !st.liveText.endsWith(delta)) {
				st.running = true;
				st.liveText += delta;
				this.emit(rawId, {
					type: "delta",
					text: delta,
					running: true
				});
			} else if (field === "reasoning" && delta && !st.liveThinking.endsWith(delta)) {
				st.running = true;
				st.liveThinking += delta;
				this.emit(rawId, {
					type: "thinking",
					thinking: delta,
					running: true
				});
			}
			return;
		}
		if (evType === "tool.updated") {
			const kind = typeof payload.kind === "string" ? payload.kind : "";
			const callId = typeof payload.toolCallId === "string" && payload.toolCallId ? payload.toolCallId : `zt-${String(st.liveTools.length)}`;
			const toolName = typeof payload.toolName === "string" && payload.toolName ? payload.toolName : "tool";
			const summary = summarizeInput(payload.input);
			const status = kind === "error" || kind === "failed" ? "err" : kind === "result" || kind === "completed" || kind === "done" ? "ok" : "run";
			this.upsertLiveTool(st, callId, toolName, status, summary);
			const taskUpdate = applyTaskToolCall(st.tasks, toolName, payload.input);
			if (taskUpdate.changed) {
				st.tasks = taskUpdate.tasks;
				this.emit(rawId, {
					type: "tasks",
					tasks: cloneTaskSteps(st.tasks),
					running: st.running
				});
			}
			this.emit(rawId, {
				type: "tool",
				toolId: callId,
				toolName,
				toolInput: summary,
				toolStatus: status === "err" ? "error" : status === "ok" ? "done" : "running",
				running: st.running
			});
			return;
		}
		if (evType === "turn.completed" || evType === "turn.failed") {
			const failed = evType === "turn.failed";
			st.running = false;
			st.liveUserText = "";
			st.liveUserTime = 0;
			st.liveText = "";
			st.liveThinking = "";
			st.liveTools = [];
			st.lastDoneAt = Date.now();
			st.lastTurnStatus = failed ? "error" : "completed";
			if (!st.lastTurnId) st.lastTurnId = `zturn-${String(st.lastDoneAt)}`;
			st.tasks = settleTasksOnTurnEnd(st.tasks, !failed);
			if (st.pendingInteraction) {
				st.pendingInteraction = null;
				this.emit(rawId, {
					type: "ask",
					asking: false,
					ask: null
				});
			}
			if (failed) {
				const errObj = payload.error && typeof payload.error === "object" ? payload.error : null;
				const errMsg = typeof errObj?.message === "string" && errObj.message.trim() || typeof errObj?.detail === "string" && errObj.detail.trim() || typeof payload.message === "string" && payload.message.trim() || typeof payload.error === "string" && payload.error.trim() || "ZCode 回合执行失败";
				this.emit(rawId, {
					type: "error",
					error: errMsg,
					running: false
				});
			}
			this.emit(rawId, {
				type: "tasks",
				tasks: cloneTaskSteps(st.tasks),
				running: false
			});
			this.emit(rawId, {
				type: "done",
				running: false
			});
			this.notifyFn?.({
				sessionId: formatSessionId("zcode", rawId),
				title: st.title,
				kind: "done",
				status: st.lastTurnStatus,
				turnKey: st.lastTurnId
			});
		}
	}
	upsertLiveTool(st, id, name, status, summary) {
		const idx = st.liveTools.findIndex((t) => t.id === id);
		if (idx >= 0) {
			const cur = st.liveTools[idx];
			st.liveTools[idx] = {
				id,
				name: name || cur.name,
				status,
				summary: summary || cur.summary
			};
		} else st.liveTools.push({
			id,
			name,
			status,
			summary
		});
	}
	ingestWorkspaceSettings(settings) {
		if (!settings || typeof settings !== "object") return;
		const modelObj = settings.model && typeof settings.model === "object" ? settings.model : null;
		if (modelObj) {
			const cur = modelObj.current && typeof modelObj.current === "object" ? modelObj.current : null;
			if (cur && typeof cur.providerId === "string" && typeof cur.modelId === "string") this.defaultModelRef = {
				providerId: cur.providerId,
				modelId: cur.modelId
			};
			const avail = Array.isArray(modelObj.available) ? modelObj.available : [];
			if (avail.length > 0) {
				this.modelCatalog.clear();
				for (const item of avail) {
					const ref = item.ref && typeof item.ref === "object" ? item.ref : null;
					const providerId = typeof ref?.providerId === "string" ? ref.providerId : "";
					const modelId = typeof ref?.modelId === "string" ? ref.modelId : "";
					if (!providerId || !modelId) continue;
					const label = typeof item.label === "string" && item.label.trim() ? item.label.trim() : modelId;
					const providerLabel = typeof item.providerLabel === "string" && item.providerLabel.trim() ? item.providerLabel.trim() : providerId;
					const cw = typeof item.contextWindow === "number" && item.contextWindow > 0 ? Math.round(item.contextWindow) : 0;
					if (cw > 0) {
						registerModelContextWindow(modelId, cw);
						registerModelContextWindow(`${providerId}/${modelId}`, cw);
					}
					const efforts = [];
					let defaultEffort = "";
					const reas = item.reasoning && typeof item.reasoning === "object" ? item.reasoning : null;
					if (reas && reas.enabled !== false && Array.isArray(reas.levels)) {
						for (const lv of reas.levels) {
							const v = typeof lv.value === "string" ? lv.value.trim() : "";
							if (!v) continue;
							efforts.push({
								id: v,
								name: formatEffortLabel(v)
							});
						}
						if (typeof reas.defaultLevel === "string") defaultEffort = reas.defaultLevel.trim();
					}
					const key = `${providerId}/${modelId}`;
					this.modelCatalog.set(key, {
						key,
						providerId,
						providerLabel,
						modelId,
						label,
						contextWindow: cw,
						supportsImages: item.supportsImages === true,
						efforts,
						defaultEffort
					});
				}
			}
		}
		const tl = settings.thoughtLevel && typeof settings.thoughtLevel === "object" ? settings.thoughtLevel : null;
		if (tl && typeof tl.defaultLevel === "string" && tl.defaultLevel.trim()) this.defaultThoughtLevel = tl.defaultLevel.trim();
	}
	async ensureWorkspaceSynced(cwdRaw, force = false) {
		const ws = normalizeWorkspaceObj(cwdRaw);
		const { providers, fingerprint } = loadZCodeV2Providers();
		const prevFp = this.syncedWorkspaces.get(ws.workspaceKey);
		if (!force && prevFp === fingerprint && this.modelCatalog.size > 0) return ws;
		if (providers.length > 0) {
			const res = await this.callRpc("workspace/updateProviderRegistry", {
				workspace: ws,
				registry: {
					revision: fingerprint || `rev-${String(Date.now())}`,
					generatedAt: Date.now(),
					providers
				},
				includeWorkspaceState: true
			});
			this.ingestWorkspaceSettings(res?.workspaceState?.settings);
		} else {
			const stateRes = await this.callRpc("workspace/readState", { workspace: ws });
			this.ingestWorkspaceSettings(stateRes?.settings);
		}
		try {
			await this.callRpc("workspace/updateInteractionPreferences", {
				workspace: ws,
				preferences: { askUserQuestionAutoResolutionEnabled: false }
			});
		} catch {}
		this.syncedWorkspaces.set(ws.workspaceKey, fingerprint);
		return ws;
	}
	resolveModelRef(modelInput) {
		const raw = (modelInput ?? "").trim();
		if (!raw) return this.defaultModelRef;
		const direct = this.modelCatalog.get(raw);
		if (direct) return {
			providerId: direct.providerId,
			modelId: direct.modelId
		};
		const slash = raw.indexOf("/");
		if (slash > 0) {
			const prov = raw.slice(0, slash);
			const mid = raw.slice(slash + 1);
			const byPair = this.modelCatalog.get(`${prov}/${mid}`);
			if (byPair) return {
				providerId: byPair.providerId,
				modelId: byPair.modelId
			};
			return {
				providerId: prov,
				modelId: mid
			};
		}
		if (this.defaultModelRef) {
			const pref = this.modelCatalog.get(`${this.defaultModelRef.providerId}/${raw}`);
			if (pref) return {
				providerId: pref.providerId,
				modelId: pref.modelId
			};
		}
		for (const entry of this.modelCatalog.values()) if (entry.modelId.toLowerCase() === raw.toLowerCase()) return {
			providerId: entry.providerId,
			modelId: entry.modelId
		};
		if (this.defaultModelRef) return {
			providerId: this.defaultModelRef.providerId,
			modelId: raw
		};
		return null;
	}
	async ensureSessionAttached(rawId, cwdHint) {
		const st = this.getOrCreateState(rawId, cwdHint);
		const ws = await this.ensureWorkspaceSynced(st.cwd);
		if (st.attached) return st;
		try {
			const resumed = await this.callRpc("session/resume", {
				sessionId: rawId,
				workspace: ws
			});
			const rSettings = resumed?.settings && typeof resumed.settings === "object" ? resumed.settings : void 0;
			this.ingestWorkspaceSettings(rSettings);
			const rSess = resumed?.session && typeof resumed.session === "object" ? resumed.session : null;
			if (rSess && typeof rSess.title === "string" && rSess.title.trim()) st.title = rSess.title.trim();
		} catch {}
		const snap = (await this.callRpc("session/subscribe", {
			sessionId: rawId,
			deliveryKind: "desktop-continuous",
			includeSnapshot: true
		}))?.snapshot;
		if (snap && typeof snap === "object") {
			if (Array.isArray(snap.todos)) {
				const parsed = parseTaskStepArray(snap.todos);
				if (parsed.length > 0) st.tasks = parsed;
			}
			const sSettings = snap.settings && typeof snap.settings === "object" ? snap.settings : void 0;
			this.ingestWorkspaceSettings(sSettings);
			const sModel = sSettings?.model && typeof sSettings.model === "object" ? sSettings.model : null;
			const curM = sModel?.current && typeof sModel.current === "object" ? sModel.current : null;
			if (curM && typeof curM.modelId === "string") st.model = curM.modelId;
			if (curM && typeof curM.providerId === "string") st.provider = curM.providerId;
			const sMode = sSettings?.mode && typeof sSettings.mode === "object" ? sSettings.mode : null;
			if (sMode && typeof sMode.current === "string") st.mode = sMode.current;
		}
		st.attached = true;
		return st;
	}
	async probe(force = false) {
		const rt = resolveZCodeRuntime(force);
		if (!rt) return {
			installed: false,
			version: "",
			binaryPath: "",
			error: "本机未检测到 ZCode（请安装 ZCode 桌面端，或将 zcode 命令加入 PATH）"
		};
		return {
			installed: true,
			version: rt.version || "0.16",
			binaryPath: rt.cli.displayPath
		};
	}
	async listSessions(limit = 60, opts) {
		const includeArchived = opts?.includeArchived === true;
		const diskRows = listZCodeDiskSessions(limit, includeArchived);
		const seen = /* @__PURE__ */ new Set();
		const out = [];
		for (const r of diskRows) {
			const meta = getExternalSessionMeta("zcode", r.rawId);
			if (meta?.deleted) continue;
			const archived = meta?.archived !== void 0 ? meta.archived : r.archived;
			if (archived && !includeArchived) continue;
			const pinned = meta?.pinned !== void 0 ? meta.pinned : r.pinned;
			const live = this.sessions.get(r.rawId);
			const bridgeRunning = this.bridgeBus?.isSessionRunningViaBridge("zcode", r.rawId) === true;
			const running = live?.running === true || bridgeRunning;
			const asking = live?.pendingInteraction !== null && live?.pendingInteraction !== void 0 || Boolean(this.bridgeBus?.getPendingApproval("zcode", r.rawId));
			seen.add(r.rawId);
			out.push({
				id: formatSessionId("zcode", r.rawId),
				rawId: r.rawId,
				backend: "zcode",
				title: (meta?.title || live?.title || r.title || "ZCode 会话").trim(),
				cwd: live?.cwd || r.cwd,
				updatedAt: Math.max(r.updatedAt, live?.updatedAt ?? 0),
				running,
				asking,
				archived,
				pinned,
				preview: live?.liveText ? live.liveText.replace(/\s+/g, " ").trim().slice(0, 140) : r.preview,
				model: live?.model ? {
					provider: live.provider || "zcode",
					model: live.model,
					reasoningEffort: live.reasoningEffort
				} : r.model,
				lastTurnId: live?.lastTurnId || void 0,
				lastTurnStatus: live?.lastTurnStatus || void 0,
				lastDoneAt: live?.lastDoneAt || void 0
			});
		}
		for (const live of this.sessions.values()) {
			if (seen.has(live.rawId)) continue;
			const meta = getExternalSessionMeta("zcode", live.rawId);
			if (meta?.deleted) continue;
			const archived = meta?.archived === true;
			if (archived && !includeArchived) continue;
			out.push({
				id: formatSessionId("zcode", live.rawId),
				rawId: live.rawId,
				backend: "zcode",
				title: (meta?.title || live.title || "ZCode 会话").trim(),
				cwd: live.cwd,
				updatedAt: live.updatedAt,
				running: live.running,
				asking: live.pendingInteraction !== null,
				archived,
				pinned: meta?.pinned === true,
				preview: live.liveText ? live.liveText.replace(/\s+/g, " ").trim().slice(0, 140) : "",
				model: live.model ? {
					provider: live.provider || "zcode",
					model: live.model,
					reasoningEffort: live.reasoningEffort
				} : null,
				lastTurnId: live.lastTurnId || void 0,
				lastTurnStatus: live.lastTurnStatus || void 0,
				lastDoneAt: live.lastDoneAt || void 0
			});
		}
		out.sort((a, b) => {
			if (Boolean(a.pinned) !== Boolean(b.pinned)) return a.pinned ? -1 : 1;
			return b.updatedAt - a.updatedAt;
		});
		return out.slice(0, limit);
	}
	async getMessages(rawId, opts) {
		const disk = readZCodeDiskTranscript(rawId);
		const live = this.sessions.get(rawId);
		const bridgeRunning = this.bridgeBus?.isSessionRunningViaBridge("zcode", rawId) === true;
		const running = live?.running === true || bridgeRunning;
		const asking = live?.pendingInteraction !== null && live?.pendingInteraction !== void 0 || Boolean(this.bridgeBus?.getPendingApproval("zcode", rawId));
		const allMsgs = disk ? disk.messages.map((m) => ({ ...m })) : [];
		if (live && live.running) {
			if (live.liveUserText) {
				const last = allMsgs[allMsgs.length - 1];
				if (!(last && last.role === "user" && last.text.trim() === live.liveUserText.trim())) allMsgs.push({
					seq: allMsgs.length + 1,
					role: "user",
					text: live.liveUserText,
					time: live.liveUserTime || Date.now()
				});
			}
			if (live.liveText || live.liveThinking || live.liveTools.length > 0) {
				const last = allMsgs[allMsgs.length - 1];
				if (last && last.role === "assistant" && live.liveText && last.text.length >= live.liveText.length) {} else {
					const streamMsg = {
						seq: allMsgs.length + 1,
						role: "assistant",
						text: live.liveText,
						time: Date.now()
					};
					if (live.liveThinking) streamMsg.thinking = live.liveThinking;
					if (live.liveTools.length > 0) streamMsg.tools = live.liveTools.map((t) => ({ ...t }));
					allMsgs.push(streamMsg);
				}
			}
		}
		const total = allMsgs.length;
		const limit = typeof opts?.limit === "number" && opts.limit > 0 ? opts.limit : 120;
		const offset = typeof opts?.offset === "number" && opts.offset > 0 ? opts.offset : 0;
		const end = Math.max(0, total - offset);
		const start = Math.max(0, end - limit);
		const slice = allMsgs.slice(start, end);
		const hasMore = start > 0;
		const tasks = live && live.tasks.length > 0 ? cloneTaskSteps(live.tasks) : disk && disk.tasks.length > 0 ? cloneTaskSteps(disk.tasks) : [];
		return {
			messages: slice,
			total,
			hasMore,
			model: live?.model || disk?.model || this.defaultModelRef?.modelId || "",
			reasoningEffort: live?.reasoningEffort || disk?.reasoningEffort || this.defaultThoughtLevel || "",
			cwd: live?.cwd || disk?.cwd || "",
			running,
			asking,
			tasks,
			context: disk?.context ?? null,
			stats: disk?.stats ?? null
		};
	}
	async createSession(cwd, opts) {
		const ws = await this.ensureWorkspaceSynced(cwd);
		const modelRef = this.resolveModelRef(opts?.model);
		const createParams = {
			workspace: ws,
			mode: "build",
			persistence: "immediate"
		};
		if (modelRef) createParams.model = modelRef;
		if (this.defaultThoughtLevel) createParams.thoughtLevel = this.defaultThoughtLevel;
		const created = await this.callRpc("session/create", createParams);
		const sessObj = created?.session && typeof created.session === "object" ? created.session : created;
		const rawId = typeof sessObj?.sessionId === "string" && sessObj.sessionId || typeof sessObj?.id === "string" && sessObj.id || typeof created?.sessionId === "string" && created.sessionId || "";
		if (!rawId) throw new Error("ZCode session/create 未返回有效的 sessionId");
		const title = opts?.title && opts.title.trim() || typeof sessObj?.title === "string" && sessObj.title.trim() || "ZCode 新会话";
		if (opts?.title && opts.title.trim()) patchExternalSessionMeta("zcode", rawId, { title: opts.title.trim() });
		const st = this.getOrCreateState(rawId, ws.workspacePath);
		st.title = title;
		st.cwd = ws.workspacePath;
		if (modelRef) {
			st.model = modelRef.modelId;
			st.provider = modelRef.providerId;
		}
		st.updatedAt = Date.now();
		await this.callRpc("session/subscribe", {
			sessionId: rawId,
			deliveryKind: "desktop-continuous",
			includeSnapshot: false
		});
		st.attached = true;
		return {
			id: formatSessionId("zcode", rawId),
			rawId,
			backend: "zcode",
			title: st.title,
			cwd: st.cwd,
			updatedAt: st.updatedAt,
			running: false,
			asking: false,
			model: st.model ? {
				provider: st.provider || "zcode",
				model: st.model,
				reasoningEffort: st.reasoningEffort
			} : null
		};
	}
	async sendMessage(rawId, text, opts) {
		const st = await this.ensureSessionAttached(rawId, opts?.cwd);
		if (st.running) throw Object.assign(/* @__PURE__ */ new Error("ZCode 当前正在回复中，请稍候或先停止当前回合"), { status: 409 });
		const trimmed = text.trim();
		if (/^\/plan(?:\s+(on|off))?$/i.test(trimmed)) {
			const nextMode = /^\/plan(?:\s+(on|off))?$/i.exec(trimmed)?.[1]?.toLowerCase() === "off" ? "build" : "plan";
			await this.callRpc("session/setMode", {
				sessionId: rawId,
				mode: nextMode
			});
			st.mode = nextMode;
			return {
				ok: true,
				status: `mode:${nextMode}`
			};
		}
		if (/^\/yolo$/i.test(trimmed)) {
			await this.callRpc("session/setMode", {
				sessionId: rawId,
				mode: "yolo"
			});
			st.mode = "yolo";
			return {
				ok: true,
				status: "mode:yolo"
			};
		}
		if (/^\/build$/i.test(trimmed)) {
			await this.callRpc("session/setMode", {
				sessionId: rawId,
				mode: "build"
			});
			st.mode = "build";
			return {
				ok: true,
				status: "mode:build"
			};
		}
		if (/^\/compact\b/i.test(trimmed)) {
			await this.compactSession(rawId);
			return {
				ok: true,
				status: "compacted"
			};
		}
		if (opts?.model && opts.model.trim() && opts.model.trim() !== st.model) await this.setModel(rawId, opts.model.trim()).catch(() => false);
		let finalContent = text;
		const attachments = [];
		if (opts?.images && opts.images.length > 0) {
			const saved = await saveMobileFiles(opts.images.map((img, i) => ({
				name: img.name || `image-${String(i + 1)}.jpg`,
				data: img.data
			})), false);
			if ((st.provider && st.model ? this.modelCatalog.get(`${st.provider}/${st.model}`) : void 0)?.supportsImages) for (let i = 0; i < opts.images.length; i++) {
				const img = opts.images[i];
				attachments.push({
					type: "image",
					mimeType: img.mime || "image/jpeg",
					filename: img.name || `image-${String(i + 1)}.jpg`,
					url: `data:${img.mime || "image/jpeg"};base64,${img.data}`
				});
			}
			if (saved.text) finalContent = finalContent.trim() ? `${finalContent}\n\n[已附带 ${String(opts.images.length)} 张图片]\n${saved.text}` : `[已附带 ${String(opts.images.length)} 张图片]\n${saved.text}`;
		}
		if (shouldResetTasksOnNewUserTurn(st.tasks)) {
			st.tasks = [];
			this.emit(rawId, {
				type: "tasks",
				tasks: [],
				running: true
			});
		}
		const runId = `zrun-${String(Date.now())}`;
		st.running = true;
		st.liveUserText = finalContent;
		st.liveUserTime = Date.now();
		st.liveText = "";
		st.liveThinking = "";
		st.liveTools = [];
		st.lastTurnId = runId;
		st.updatedAt = Date.now();
		this.emit(rawId, {
			type: "status",
			running: true
		});
		const sendParams = {
			sessionId: rawId,
			content: finalContent,
			inputId: runId
		};
		if (attachments.length > 0) sendParams.attachments = attachments;
		this.callRpc("session/send", sendParams, SEND_RPC_TIMEOUT_MS).catch((err) => {
			if (!st.running) return;
			const errMsg = err instanceof Error ? err.message : String(err);
			if (errMsg.includes("ZCode RPC timeout")) return;
			st.running = false;
			st.lastTurnStatus = "error";
			st.lastDoneAt = Date.now();
			this.emit(rawId, {
				type: "error",
				error: errMsg,
				running: false
			});
			this.emit(rawId, {
				type: "done",
				running: false
			});
		});
		return {
			ok: true,
			runId,
			status: "started"
		};
	}
	async abort(rawId) {
		const st = this.sessions.get(rawId);
		this.bridgeBus?.cancelPendingApproval("zcode", rawId);
		if (st?.pendingInteraction) {
			const pi = st.pendingInteraction;
			st.pendingInteraction = null;
			try {
				if (pi.kind === "permission") this.writeWire({
					id: pi.rpcId,
					result: {
						decision: "deny",
						reason: "用户已中断当前任务"
					}
				});
				else this.writeWire({
					id: pi.rpcId,
					result: {
						action: "cancel",
						reason: "用户已中断当前任务"
					}
				});
			} catch {}
			this.emit(rawId, {
				type: "ask",
				asking: false,
				ask: null
			});
		}
		if (this.daemon && st?.attached) try {
			await this.callRpc("session/stop", { sessionId: rawId }, 8e3);
		} catch {}
		if (st) {
			st.running = false;
			st.liveText = "";
			st.liveThinking = "";
			st.liveTools = [];
			st.lastTurnStatus = "interrupted";
			st.lastDoneAt = Date.now();
			this.emit(rawId, {
				type: "done",
				running: false
			});
		}
		return true;
	}
	subscribe(rawId, listener) {
		let set = this.listeners.get(rawId);
		if (!set) {
			set = /* @__PURE__ */ new Set();
			this.listeners.set(rawId, set);
		}
		set.add(listener);
		return () => {
			const cur = this.listeners.get(rawId);
			if (!cur) return;
			cur.delete(listener);
			if (cur.size === 0) this.listeners.delete(rawId);
		};
	}
	getAsk(rawId) {
		const st = this.sessions.get(rawId);
		if (st?.pendingInteraction) return { pending: st.pendingInteraction.ask };
		return { pending: this.bridgeBus?.getPendingApproval("zcode", rawId) ?? null };
	}
	async answerAsk(rawId, askId, answers) {
		if (this.bridgeBus?.answerPendingApproval("zcode", rawId, askId, answers)) return true;
		const st = this.sessions.get(rawId);
		const pi = st?.pendingInteraction;
		if (!st || !pi || pi.askId !== askId) return false;
		st.pendingInteraction = null;
		try {
			if (pi.kind === "permission") {
				const firstVal = Object.values(answers)[0] ?? "";
				const allowed = firstVal === "allow" || firstVal.includes("允许");
				this.writeWire({
					id: pi.rpcId,
					result: allowed ? { decision: "allow" } : {
						decision: "deny",
						reason: "手机端已拒绝该操作"
					}
				});
			} else {
				const vals = Object.values(answers);
				if (vals.length === 1 && (vals[0] === "decline" || vals[0] === "取消")) this.writeWire({
					id: pi.rpcId,
					result: { action: "decline" }
				});
				else {
					const content = {};
					const entries = Object.entries(answers);
					for (let i = 0; i < entries.length; i++) {
						const qKey = pi.questionIds[i] || entries[i][0];
						content[qKey] = entries[i][1];
					}
					this.writeWire({
						id: pi.rpcId,
						result: {
							action: "accept",
							content
						}
					});
				}
			}
			this.emit(rawId, {
				type: "ask",
				asking: false,
				ask: null
			});
			return true;
		} catch {
			return false;
		}
	}
	async listModels() {
		try {
			await this.ensureWorkspaceSynced(defaultWorkspacePath());
		} catch {
			const { providers } = loadZCodeV2Providers();
			const fallback = [];
			for (const p of providers) for (const m of p.models) fallback.push({
				id: `${p.providerId}/${m.modelId}`,
				name: m.label || m.modelId,
				provider: p.label || p.providerId,
				description: m.contextWindow ? `${String(Math.round(m.contextWindow / 1e3))}K 上下文` : void 0
			});
			return fallback;
		}
		const out = [];
		const seenLabel = /* @__PURE__ */ new Map();
		for (const entry of this.modelCatalog.values()) seenLabel.set(entry.modelId, (seenLabel.get(entry.modelId) ?? 0) + 1);
		for (const entry of this.modelCatalog.values()) {
			const dup = (seenLabel.get(entry.modelId) ?? 0) > 1;
			const cwDesc = entry.contextWindow >= 1e6 ? `${String(Math.round(entry.contextWindow / 1e5) / 10)}M 上下文` : entry.contextWindow > 0 ? `${String(Math.round(entry.contextWindow / 1e3))}K 上下文` : "";
			const visionDesc = entry.supportsImages ? "支持识图" : "";
			const desc = [
				entry.providerLabel,
				cwDesc,
				visionDesc
			].filter(Boolean).join(" · ");
			const opt = {
				id: dup ? entry.key : entry.modelId,
				name: entry.label,
				provider: entry.providerLabel,
				description: desc || void 0
			};
			if (entry.efforts.length > 0) {
				opt.efforts = entry.efforts;
				opt.defaultEffort = entry.defaultEffort || entry.efforts[0].id;
			}
			out.push(opt);
		}
		return out;
	}
	async setModel(rawId, model, reasoningEffort) {
		const st = await this.ensureSessionAttached(rawId);
		const ref = this.resolveModelRef(model);
		if (!ref) return false;
		await this.callRpc("session/setModel", {
			sessionId: rawId,
			model: ref,
			persistAsWorkspaceLastUsed: true
		});
		st.model = ref.modelId;
		st.provider = ref.providerId;
		if (reasoningEffort && reasoningEffort.trim()) try {
			await this.callRpc("session/setThoughtLevel", {
				sessionId: rawId,
				thoughtLevel: reasoningEffort.trim(),
				persistAsWorkspaceLastUsed: true
			});
			st.reasoningEffort = reasoningEffort.trim();
		} catch {}
		return true;
	}
	async renameSession(rawId, title) {
		const clean = title.trim();
		if (!clean) return false;
		patchExternalSessionMeta("zcode", rawId, { title: clean });
		const st = this.sessions.get(rawId);
		if (st) st.title = clean;
		return true;
	}
	async archiveSession(rawId, archived) {
		patchExternalSessionMeta("zcode", rawId, { archived });
		return true;
	}
	async pinSession(rawId, pinned) {
		patchExternalSessionMeta("zcode", rawId, { pinned });
		return true;
	}
	async deleteSession(rawId) {
		await this.abort(rawId).catch(() => false);
		if (this.daemon && this.sessions.get(rawId)?.attached) await this.callRpc("session/close", { sessionId: rawId }).catch(() => null);
		this.sessions.delete(rawId);
		patchExternalSessionMeta("zcode", rawId, {
			deleted: true,
			pinned: false,
			archived: false
		});
		return true;
	}
	async forkSession(rawId) {
		const st = await this.ensureSessionAttached(rawId);
		const res = await this.callRpc("session/fork", { sessionId: rawId });
		const sess = res?.session && typeof res.session === "object" ? res.session : res;
		const childId = typeof res?.forkedSessionId === "string" && res.forkedSessionId || typeof sess?.sessionId === "string" && sess.sessionId || typeof sess?.id === "string" && sess.id || typeof res?.sessionId === "string" && res.sessionId || "";
		if (!childId) throw new Error("ZCode session/fork 未返回新会话 ID");
		const childState = this.getOrCreateState(childId, st.cwd);
		childState.title = `${st.title} (分支)`;
		patchExternalSessionMeta("zcode", childId, { title: childState.title });
		return formatSessionId("zcode", childId);
	}
	async compactSession(rawId) {
		await this.ensureSessionAttached(rawId);
		await this.callRpc("session/compact", { sessionId: rawId }, 6e4);
		return true;
	}
	getLastTurnStatus(rawId) {
		return this.sessions.get(rawId)?.lastTurnStatus || null;
	}
	isRunning(rawId) {
		if (this.sessions.get(rawId)?.running === true) return true;
		return this.bridgeBus?.isSessionRunningViaBridge("zcode", rawId) === true;
	}
	dispose() {
		if (this.idleTimer) {
			clearInterval(this.idleTimer);
			this.idleTimer = null;
		}
		this.teardownDaemon("gateway dispose");
		this.listeners.clear();
	}
};
//#endregion
//#region src/backends/registry.ts
var BackendRegistry = class {
	deps;
	backends = /* @__PURE__ */ new Map();
	customSpecs = /* @__PURE__ */ new Map();
	probeCache = /* @__PURE__ */ new Map();
	countCache = /* @__PURE__ */ new Map();
	notifyFn = null;
	companionProvider = null;
	constructor(deps) {
		this.deps = deps;
		this.companionProvider = deps.getCompanionPlugin ?? null;
		const codex = new CodexBackend();
		const claude = new ClaudeBackend();
		const opencode = new OpenCodeBackend();
		const antigravity = new AntigravityBackend();
		const openclaw = new OpenClawBackend();
		const deveco = new DevecoBackend();
		const zcode = new ZCodeBackend();
		this.backends.set(codex.id, codex);
		this.backends.set(claude.id, claude);
		this.backends.set(opencode.id, opencode);
		this.backends.set(antigravity.id, antigravity);
		this.backends.set(openclaw.id, openclaw);
		this.backends.set(deveco.id, deveco);
		this.backends.set(zcode.id, zcode);
		const initialSpecs = deps.getCustomSpecs ? deps.getCustomSpecs() : [];
		for (const spec of initialSpecs) {
			if (!isValidCustomBackendId(spec.id)) continue;
			this.mountCustomDriver(spec);
		}
	}
	mountCustomDriver(spec) {
		const existing = this.backends.get(spec.id);
		if (existing) existing.dispose();
		const driver = new CustomAcpBackend(spec);
		if (this.notifyFn) driver.setNotifyHook?.(this.notifyFn);
		this.customSpecs.set(spec.id, spec);
		this.backends.set(spec.id, driver);
		this.probeCache.delete(spec.id);
		return driver;
	}
	setCompanionPluginProvider(fn) {
		this.companionProvider = fn;
	}
	setNotifyListener(fn) {
		this.notifyFn = fn;
		for (const driver of this.backends.values()) driver.setNotifyHook?.(fn);
	}
	hasBackend(id) {
		return id === "dsh" || this.backends.has(id);
	}
	allExternalIds() {
		const out = [...BUILTIN_EXTERNAL_BACKEND_IDS];
		for (const id of this.customSpecs.keys()) if (!out.includes(id)) out.push(id);
		return out;
	}
	listTemplates() {
		return ACP_AGENT_TEMPLATES;
	}
	listCustomSpecs() {
		return Array.from(this.customSpecs.values());
	}
	getExternal(id) {
		if (id === "dsh") return null;
		return this.backends.get(id) ?? null;
	}
	getAntigravity() {
		const d = this.backends.get("antigravity");
		return d instanceof AntigravityBackend ? d : null;
	}
	/** 将本地 Bridge 总线统一绑定到内置增强后端，路由毫秒级事件与手机远程审批状态。 */
	attachBridgeBus(bus) {
		const antigravity = this.backends.get("antigravity");
		const opencode = this.backends.get("opencode");
		const deveco = this.backends.get("deveco");
		const claude = this.backends.get("claude");
		const codex = this.backends.get("codex");
		const zcode = this.backends.get("zcode");
		if (antigravity instanceof AntigravityBackend) antigravity.attachBridgeBus(bus);
		if (opencode instanceof OpenCodeBackend) opencode.attachBridgeBus(bus);
		if (deveco instanceof DevecoBackend) deveco.attachBridgeBus(bus);
		if (claude instanceof ClaudeBackend) claude.attachBridgeBus(bus);
		if (codex instanceof CodexBackend) codex.attachBridgeBus(bus);
		if (zcode instanceof ZCodeBackend) zcode.attachBridgeBus(bus);
		bus.setListeners({
			onEvent: (ev) => {
				if (ev.backend === "antigravity" && antigravity instanceof AntigravityBackend) antigravity.handleBridgeHookEvent(ev);
				else if (ev.backend === "opencode" && opencode instanceof OpenCodeBackend) opencode.handleBridgeHookEvent(ev);
				else if (ev.backend === "deveco" && deveco instanceof DevecoBackend) deveco.handleBridgeHookEvent(ev);
				else if (ev.backend === "claude" && claude instanceof ClaudeBackend) claude.handleBridgeHookEvent(ev);
				else if (ev.backend === "codex" && codex instanceof CodexBackend) codex.handleBridgeHookEvent(ev);
				else if (ev.backend === "zcode" && zcode instanceof ZCodeBackend) zcode.handleBridgeHookEvent(ev);
			},
			onApprovalChanged: (bid, rawId, ask) => {
				if (bid === "antigravity" && antigravity instanceof AntigravityBackend) antigravity.handleBridgeApprovalChanged(rawId, ask);
				else if (bid === "opencode" && opencode instanceof OpenCodeBackend) opencode.handleBridgeApprovalChanged(rawId, ask);
				else if (bid === "deveco" && deveco instanceof DevecoBackend) deveco.handleBridgeApprovalChanged(rawId, ask);
				else if (bid === "claude" && claude instanceof ClaudeBackend) claude.handleBridgeApprovalChanged(rawId, ask);
				else if (bid === "codex" && codex instanceof CodexBackend) codex.handleBridgeApprovalChanged(rawId, ask);
				else if (bid === "zcode" && zcode instanceof ZCodeBackend) zcode.handleBridgeApprovalChanged(rawId, ask);
			}
		});
	}
	resolveBySessionId(sid) {
		const parsed = parseSessionId(sid);
		if (parsed.backend === "dsh") return {
			backend: "dsh",
			rawId: sid,
			driver: null
		};
		const driver = this.getExternal(parsed.backend);
		if (!driver) return {
			backend: "dsh",
			rawId: sid,
			driver: null
		};
		return {
			backend: parsed.backend,
			rawId: parsed.rawId,
			driver
		};
	}
	isEnabled(id) {
		if (id === "dsh") return true;
		return this.deps.getEnabledMap()[id] === true;
	}
	async upsertCustomBackend(input) {
		const cleanId = input.id.trim().toLowerCase();
		if (!isValidCustomBackendId(cleanId)) throw new Error("引擎标识需为 2-32 位小写字母、数字、下划线或连字符，且不能与内置引擎重名");
		const cleanLabel = input.label.trim();
		if (!cleanLabel || cleanLabel.length > 48) throw new Error("引擎显示名称不能为空（最多 48 个字符）");
		const cleanCommand = input.command.trim();
		if (!cleanCommand || cleanCommand.length > 260 || cleanCommand.includes("\0")) throw new Error("启动命令不能为空");
		const existing = this.customSpecs.get(cleanId);
		const spec = {
			id: cleanId,
			label: cleanLabel,
			command: cleanCommand,
			args: input.args.slice(0, 24),
			autoApprove: input.autoApprove === true,
			templateId: input.templateId,
			createdAt: existing?.createdAt ?? Date.now()
		};
		this.deps.saveCustomSpec?.(spec);
		const probe = await this.mountCustomDriver(spec).probe(true);
		this.probeCache.set(cleanId, probe);
		if (input.enableNow !== false && probe.installed) this.deps.setEnabled(cleanId, true);
		return await this.infoOf(cleanId, false);
	}
	removeCustomBackend(id) {
		const cleanId = id.trim().toLowerCase();
		if (!this.customSpecs.has(cleanId)) return false;
		this.backends.get(cleanId)?.dispose();
		this.backends.delete(cleanId);
		this.customSpecs.delete(cleanId);
		this.probeCache.delete(cleanId);
		this.countCache.delete(cleanId);
		this.deps.setEnabled(cleanId, false);
		this.deps.deleteCustomSpec?.(cleanId);
		return true;
	}
	async toggle(id, enabled) {
		if (id === "dsh") throw new Error("DSH 为默认内置后端，不可关闭");
		const driver = this.backends.get(id);
		if (!driver) throw new Error(`未知后端: ${id}`);
		const probe = await driver.probe(false);
		this.probeCache.set(id, probe);
		if (enabled && !probe.installed) throw new Error(`${driver.label} 未安装或不在 PATH 中`);
		this.deps.setEnabled(id, enabled);
		if (!enabled) driver.dispose();
		return await this.infoOf(id, false);
	}
	async infoOf(id, forceProbe = false) {
		if (id === "dsh") return {
			id: "dsh",
			label: "DSH",
			kind: "builtin",
			installed: true,
			enabled: true,
			version: this.deps.dshVersion || "builtin",
			status: "ready",
			sessionCount: this.deps.dshSessionCount ? this.deps.dshSessionCount() : 0,
			companionPlugin: null,
			capabilities: DSH_CAPABILITIES
		};
		const driver = this.backends.get(id);
		if (!driver) return {
			id,
			label: id,
			kind: "builtin",
			installed: false,
			enabled: false,
			version: "",
			status: "unavailable",
			sessionCount: 0,
			companionPlugin: null,
			capabilities: DSH_CAPABILITIES
		};
		let probe = this.probeCache.get(id);
		if (forceProbe || !probe) {
			probe = await driver.probe(forceProbe);
			this.probeCache.set(id, probe);
		}
		const enabled = this.isEnabled(id);
		const status = !probe.installed ? "unavailable" : enabled ? "ready" : "disabled";
		const customSpec = this.customSpecs.get(id);
		const companionPlugin = this.companionProvider ? this.companionProvider(id) : null;
		return {
			id: driver.id,
			label: driver.label,
			kind: customSpec ? "custom_acp" : "builtin",
			installed: probe.installed,
			enabled: probe.installed && enabled,
			version: probe.version,
			status,
			sessionCount: this.countCache.get(id) ?? 0,
			error: probe.error,
			command: customSpec?.command,
			args: customSpec ? [...customSpec.args] : void 0,
			autoApprove: customSpec?.autoApprove,
			companionPlugin,
			capabilities: driver.capabilities
		};
	}
	async listBackendInfos(forceProbe = false) {
		const ids = ["dsh", ...this.allExternalIds()];
		return await Promise.all(ids.map((id) => this.infoOf(id, forceProbe)));
	}
	/** 拉取已启用外部后端的会话（支持单个指定或全部聚合，单后端失败不拖垮整体列表）。 */
	async listExternalSessions(filter = "all", limitPerBackend = 30, includeArchived = false) {
		const activeTargets = (filter === "all" ? this.allExternalIds() : filter === "dsh" ? [] : [filter]).filter((id) => this.isEnabled(id));
		if (activeTargets.length === 0) return [];
		return (await Promise.all(activeTargets.map(async (id) => {
			const driver = this.backends.get(id);
			if (!driver) return [];
			try {
				const rows = await driver.listSessions(limitPerBackend, { includeArchived });
				this.countCache.set(id, rows.filter((r) => !r.archived).length);
				return rows;
			} catch {
				return [];
			}
		}))).flat();
	}
	dispose() {
		for (const driver of this.backends.values()) driver.dispose();
	}
};
//#endregion
//#region src/bridge/bridge-bus.ts
/**
* 本地 Bridge 回调总线（严格绑定 `127.0.0.1` 回环地址 + 独立 `bridge-secret.key` 常量时间鉴权）：
* - 统一接收四大宿主增强插件（Antigravity / OpenCode / Claude Code / Codex）毫秒级生命周期事件（`POST /api/bridge/event`）；
* - 提供手机端可选远程工具审批挂起网关（`POST /api/bridge/approve`，离线或超时自动放行，绝不卡死桌面端）；
* - 在内存中暂存由本机 Hook 上报的 Antigravity `ConversationService` 连接句柄（不落盘、不外泄）。
*/
const BRIDGE_READ_ONLY_TOOLS = /* @__PURE__ */ new Set([
	"read_file",
	"view_file",
	"view_file_outline",
	"view_code_item",
	"grep_search",
	"grep_files",
	"find_by_name",
	"list_dir",
	"list_resources",
	"read_resource",
	"search_web",
	"update_focus",
	"update_steps",
	"manage_task",
	"manage_subagents",
	"read",
	"glob",
	"grep",
	"ls",
	"list",
	"todowrite",
	"todoread",
	"taskcreate",
	"taskupdate",
	"tasklist",
	"taskget",
	"websearch",
	"webfetch",
	"skill"
]);
const STOP_EVENTS = /* @__PURE__ */ new Set([
	"stop",
	"sessionend",
	"session.idle",
	"session.execution.succeeded",
	"session.execution.failed",
	"session.execution.interrupted",
	"interrupt"
]);
const LS_ADDR_RE = /^(127\.0\.0\.1|localhost):\d{2,5}$/i;
const APPROVAL_TIMEOUT_MS = 24e3;
const LIVE_HOOK_TTL_MS = 45e3;
const HEARTBEAT_TTL_MS = 720 * 60 * 1e3;
const ABORT_WINDOW_MS = 2e4;
/**
* 解析 Antigravity `agentapi` 真实原生可执行文件（Windows 优先解析 `language_server.exe` 避免 `.bat` 经 `cmd.exe`
* 转义破坏多行文本/引号/符号；macOS/Linux 直接调用 `~/.gemini/antigravity/bin/agentapi`）。
*/
function resolveAntigravityAgentApiTarget(hintExe) {
	const cleanHint = (hintExe ?? "").trim();
	if (cleanHint && existsSync(cleanHint)) {
		const lower = cleanHint.toLowerCase();
		if (lower.endsWith("language_server.exe") || lower.endsWith("language_server")) return {
			file: cleanHint,
			prefixArgs: ["agentapi"]
		};
		if (!lower.endsWith(".bat") && !lower.endsWith(".cmd")) return {
			file: cleanHint,
			prefixArgs: []
		};
	}
	const binDir = join(homedir(), ".gemini", "antigravity", "bin");
	if (process.platform === "win32") {
		const batPath = join(binDir, "agentapi.bat");
		if (existsSync(batPath)) try {
			const raw = readFileSync(batPath, "utf8");
			const m = /"([^"]+language_server\.exe)"\s+agentapi/i.exec(raw);
			if (m && m[1] && existsSync(m[1])) return {
				file: m[1],
				prefixArgs: ["agentapi"]
			};
		} catch {}
		const localAppData = (process.env.LOCALAPPDATA ?? "").trim();
		if (localAppData) {
			const stdExe = join(localAppData, "Programs", "antigravity", "resources", "bin", "language_server.exe");
			if (existsSync(stdExe)) return {
				file: stdExe,
				prefixArgs: ["agentapi"]
			};
		}
		return null;
	}
	const unixBin = join(binDir, "agentapi");
	if (existsSync(unixBin)) return {
		file: unixBin,
		prefixArgs: []
	};
	return null;
}
function isStrictLoopbackRequest(req) {
	const remote = (req.socket.remoteAddress ?? "").trim();
	if (!(remote === "127.0.0.1" || remote === "::1" || remote === "::ffff:127.0.0.1")) return false;
	if (req.headers["cf-connecting-ip"] !== void 0 || req.headers["x-forwarded-for"] !== void 0 || req.headers["x-real-ip"] !== void 0 || req.headers["true-client-ip"] !== void 0) return false;
	return true;
}
function pickFirstString(obj, keys) {
	for (const k of keys) {
		const v = obj[k];
		if (typeof v === "string" && v.trim() !== "") return v.trim();
	}
	return "";
}
function stringifyCompact(val, maxLen) {
	if (val === void 0 || val === null) return "";
	if (typeof val === "string") return val.slice(0, maxLen);
	try {
		return JSON.stringify(val).slice(0, maxLen);
	} catch {
		return String(val).slice(0, maxLen);
	}
}
var BridgeBus = class {
	deps;
	antigravityLs = null;
	backendHeartbeats = /* @__PURE__ */ new Map();
	liveSessions = /* @__PURE__ */ new Map();
	pendingApprovals = /* @__PURE__ */ new Map();
	abortDeadlines = /* @__PURE__ */ new Map();
	eventListener = null;
	approvalListener = null;
	constructor(deps) {
		this.deps = deps;
		this.eventListener = deps.onEvent ?? null;
		this.approvalListener = deps.onApprovalChanged ?? null;
	}
	setListeners(hooks) {
		if (hooks.onEvent !== void 0) this.eventListener = hooks.onEvent;
		if (hooks.onApprovalChanged !== void 0) this.approvalListener = hooks.onApprovalChanged;
	}
	hasLiveAntigravityLs() {
		if (!this.antigravityLs) return false;
		return Date.now() - this.antigravityLs.updatedAt < HEARTBEAT_TTL_MS;
	}
	hasLiveAntigravitySidecar() {
		if (!this.antigravityLs?.sidecarConnected) return false;
		return Date.now() - this.antigravityLs.updatedAt < 6e4;
	}
	hasLiveBridge(backend) {
		if (backend === "antigravity" && this.hasLiveAntigravityLs()) return true;
		const ts = this.backendHeartbeats.get(backend);
		if (!ts) return false;
		return Date.now() - ts < HEARTBEAT_TTL_MS;
	}
	markBackendHeartbeat(backend) {
		this.backendHeartbeats.set(backend, Date.now());
	}
	requestAbort(backend, rawId) {
		const key = `${backend}:${rawId}`;
		this.abortDeadlines.set(key, Date.now() + ABORT_WINDOW_MS);
		this.cancelPendingApproval(backend, rawId);
	}
	clearAbort(backend, rawId) {
		this.abortDeadlines.delete(`${backend}:${rawId}`);
	}
	isAbortRequested(backend, rawId) {
		const key = `${backend}:${rawId}`;
		const until = this.abortDeadlines.get(key);
		if (!until) return false;
		if (Date.now() > until) {
			this.abortDeadlines.delete(key);
			return false;
		}
		return true;
	}
	captureLsFromBody(body) {
		const addr = typeof body.lsAddress === "string" ? body.lsAddress.trim() : "";
		const csrf = typeof body.csrfToken === "string" ? body.csrfToken.trim() : "";
		const agentApiExe = typeof body.agentApiExe === "string" ? body.agentApiExe.trim() : "";
		const fromSidecar = body.sidecar === true;
		if (addr && csrf && LS_ADDR_RE.test(addr)) {
			const prevExe = this.antigravityLs?.agentApiExe;
			const prevSidecar = this.antigravityLs?.address === addr ? this.antigravityLs.sidecarConnected : false;
			this.antigravityLs = {
				address: addr,
				csrfToken: csrf,
				agentApiExe: agentApiExe || prevExe,
				sidecarConnected: fromSidecar || prevSidecar,
				updatedAt: Date.now()
			};
		}
	}
	getEffectiveAntigravityHandle() {
		if (this.antigravityLs && Date.now() - this.antigravityLs.updatedAt < HEARTBEAT_TTL_MS) return this.antigravityLs;
		const envAddr = (process.env.ANTIGRAVITY_LS_ADDRESS ?? "").trim();
		const envCsrf = (process.env.ANTIGRAVITY_CSRF_TOKEN ?? "").trim();
		if (LS_ADDR_RE.test(envAddr) && envCsrf) return {
			address: envAddr,
			csrfToken: envCsrf,
			agentApiExe: (process.env.ANTIGRAVITY_AGENTAPI_EXE ?? "").trim() || void 0,
			updatedAt: Date.now()
		};
		return null;
	}
	invalidateAntigravityHandleIfSame(address) {
		if (this.antigravityLs && this.antigravityLs.address === address) this.antigravityLs = null;
	}
	/** 调用本机运行中的 Antigravity `ConversationService` Connect HTTP+JSON 接口。 */
	async callAntigravityConversationService(methodName, payload, timeoutMs = 5e3) {
		const handle = this.getEffectiveAntigravityHandle();
		if (!handle) return {
			ok: false,
			error: "Antigravity 语言服务尚未建立连接",
			disconnected: true
		};
		try {
			const res = await fetch(`http://${handle.address}/product.v1.ConversationService/${methodName}`, {
				method: "POST",
				headers: {
					"content-type": "application/json",
					"connect-protocol-version": "1",
					"x-antigravity-csrf-token": handle.csrfToken
				},
				body: JSON.stringify(payload),
				signal: AbortSignal.timeout(timeoutMs)
			});
			const text = await res.text();
			if (!res.ok) return {
				ok: false,
				error: text.slice(0, 200) || `HTTP ${String(res.status)}`
			};
			let data = {};
			try {
				const parsed = JSON.parse(text);
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) data = parsed;
			} catch {}
			return {
				ok: true,
				data
			};
		} catch (err) {
			const msg = err instanceof Error ? err.message : String(err);
			const lower = msg.toLowerCase();
			const disconnected = lower.includes("econnrefused") || lower.includes("fetch failed") || lower.includes("connect");
			if (disconnected) this.invalidateAntigravityHandleIfSame(handle.address);
			return {
				ok: false,
				error: msg,
				disconnected
			};
		}
	}
	/** 调用官方 `agentapi` 命令行接口直连运行中的 Antigravity 桌面端 Language Server。 */
	async callAntigravityAgentApi(args, timeoutMs = 15e3) {
		const handle = this.getEffectiveAntigravityHandle();
		if (!handle) return {
			ok: false,
			error: "Antigravity 语言服务尚未建立连接",
			disconnected: true
		};
		const target = resolveAntigravityAgentApiTarget(handle.agentApiExe);
		if (!target) return {
			ok: false,
			error: "未找到本机 Antigravity agentapi 可执行文件"
		};
		const fullArgs = [...target.prefixArgs, ...args];
		return await new Promise((resolveCall) => {
			execFile(target.file, fullArgs, {
				env: {
					...process.env,
					ANTIGRAVITY_LS_ADDRESS: handle.address,
					ANTIGRAVITY_CSRF_TOKEN: handle.csrfToken
				},
				timeout: timeoutMs,
				maxBuffer: 4 * 1024 * 1024,
				windowsHide: true
			}, (err, stdout, stderr) => {
				const outText = String(stdout ?? "").trim();
				const errText = String(stderr ?? "").trim();
				if (err) {
					const combined = errText || outText || err.message;
					const lower = combined.toLowerCase();
					const disconnected = lower.includes("econnrefused") || lower.includes("connectex") || lower.includes("connection refused") || lower.includes("actively refused");
					if (disconnected) this.invalidateAntigravityHandleIfSame(handle.address);
					resolveCall({
						ok: false,
						error: combined.slice(0, 300),
						disconnected
					});
					return;
				}
				let data = {};
				if (outText) try {
					const parsed = JSON.parse(outText);
					if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
						data = parsed;
						if (typeof data.error === "string" && data.error.trim() !== "") {
							resolveCall({
								ok: false,
								error: data.error.trim()
							});
							return;
						}
					}
				} catch {}
				resolveCall({
					ok: true,
					data
				});
			});
		});
	}
	isSessionRunningViaBridge(backend, rawId) {
		const key = `${backend}:${rawId}`;
		const st = this.liveSessions.get(key);
		if (!st) return false;
		if (Date.now() - st.updatedAt > LIVE_HOOK_TTL_MS) {
			this.liveSessions.delete(key);
			return false;
		}
		return st.running;
	}
	markSessionIdle(backend, rawId) {
		const key = `${backend}:${rawId}`;
		this.liveSessions.set(key, {
			running: false,
			updatedAt: Date.now()
		});
	}
	getPendingApproval(backend, rawId) {
		return this.pendingApprovals.get(`${backend}:${rawId}`)?.ask ?? null;
	}
	answerPendingApproval(backend, rawId, askId, answers) {
		const key = `${backend}:${rawId}`;
		const pending = this.pendingApprovals.get(key);
		if (!pending) return false;
		if (askId && pending.ask.askId !== askId) return false;
		this.pendingApprovals.delete(key);
		clearTimeout(pending.timer);
		const val = (Object.values(answers)[0] ?? "").trim().toLowerCase();
		const denied = val === "deny" || val.includes("拒绝") || val.includes("拦截");
		pending.resolve(denied ? {
			decision: "deny",
			reason: "手机端已拒绝本次工具执行"
		} : { decision: "allow" });
		this.approvalListener?.(backend, rawId, null);
		return true;
	}
	cancelPendingApproval(backend, rawId) {
		const key = `${backend}:${rawId}`;
		const pending = this.pendingApprovals.get(key);
		if (!pending) return;
		this.pendingApprovals.delete(key);
		clearTimeout(pending.timer);
		pending.resolve({
			decision: "deny",
			reason: "会话已在手机端中止"
		});
		this.approvalListener?.(backend, rawId, null);
	}
	isBridgePath(path) {
		return path === "/api/bridge/event" || path === "/api/bridge/approve" || path === "/api/bridge/ping" || path === "/api/bridge/heartbeat";
	}
	async tryHandle(req, res, path, method) {
		if (!this.isBridgePath(path)) return false;
		if (!isStrictLoopbackRequest(req)) {
			send(res, 403, { error: "bridge endpoint restricted to 127.0.0.1 loopback" });
			return true;
		}
		const givenSecret = String(req.headers["x-agent-mobile-bridge-secret"] ?? "").trim();
		const expectedSecret = this.deps.getBridgeSecret();
		if (!givenSecret || !tokenMatches(givenSecret, expectedSecret)) {
			send(res, 401, { error: "invalid bridge secret" });
			return true;
		}
		if (path === "/api/bridge/ping" && method === "GET") {
			const pingBackend = (new URL(req.url ?? "/api/bridge/ping", "http://127.0.0.1").searchParams.get("backend") ?? "").trim().toLowerCase();
			if (pingBackend) this.markBackendHeartbeat(pingBackend);
			send(res, 200, { ok: true });
			return true;
		}
		if (method !== "POST") {
			send(res, 405, { error: "method not allowed" });
			return true;
		}
		let body;
		try {
			body = await readJson(req, 256 * 1024);
		} catch {
			send(res, 400, { error: "invalid json" });
			return true;
		}
		this.captureLsFromBody(body);
		const backend = typeof body.backend === "string" && body.backend.trim() !== "" ? body.backend.trim().toLowerCase() : "antigravity";
		this.markBackendHeartbeat(backend);
		if (path === "/api/bridge/heartbeat") {
			send(res, 200, {
				ok: true,
				liveLs: this.hasLiveAntigravityLs()
			});
			return true;
		}
		const rawId = pickFirstString(body, [
			"conversationId",
			"sessionId",
			"session_id",
			"threadId",
			"thread_id"
		]);
		const hookEvent = pickFirstString(body, [
			"hookEventName",
			"hook_event_name",
			"event",
			"type"
		]);
		if (!rawId) {
			send(res, 200, {
				ok: true,
				decision: "allow"
			});
			return true;
		}
		const tc = body.toolCall && typeof body.toolCall === "object" ? body.toolCall : null;
		const toolName = typeof tc?.name === "string" && tc.name.trim() !== "" ? tc.name.trim() : pickFirstString(body, ["toolName", "tool_name"]);
		const toolId = typeof tc?.id === "string" && tc.id.trim() !== "" ? tc.id.trim() : pickFirstString(body, [
			"toolId",
			"tool_use_id",
			"tool_id"
		]);
		const toolArgs = stringifyCompact(tc?.args !== void 0 ? tc.args : body.toolInput !== void 0 ? body.toolInput : body.tool_input, 280);
		const lowerEvent = hookEvent.toLowerCase();
		const isStop = STOP_EVENTS.has(lowerEvent);
		const sessionKey = `${backend}:${rawId}`;
		if (isStop) {
			this.liveSessions.set(sessionKey, {
				running: false,
				updatedAt: Date.now()
			});
			this.clearAbort(backend, rawId);
		} else if (hookEvent && lowerEvent !== "sessionstart" && lowerEvent !== "postinvocation") this.liveSessions.set(sessionKey, {
			running: true,
			toolName: toolName || void 0,
			updatedAt: Date.now()
		});
		const ev = {
			backend,
			rawId,
			event: hookEvent,
			isStop,
			cwd: pickFirstString(body, ["cwd", "directory"]) || void 0,
			model: pickFirstString(body, ["modelName", "model"]) || void 0,
			toolId: toolId || void 0,
			toolName: toolName || void 0,
			toolInput: toolArgs || void 0,
			error: typeof body.error === "string" ? body.error : void 0,
			terminationReason: pickFirstString(body, ["terminationReason", "reason"]) || void 0
		};
		try {
			this.eventListener?.(ev);
		} catch {}
		const abortRequested = !isStop && this.isAbortRequested(backend, rawId);
		if (path === "/api/bridge/event") {
			send(res, 200, abortRequested ? {
				ok: true,
				abort: true,
				reason: "已在手机端中止本次执行"
			} : { ok: true });
			return true;
		}
		if (abortRequested) {
			send(res, 200, {
				ok: true,
				gated: true,
				abort: true,
				decision: "deny",
				reason: "已在手机端中止本次执行"
			});
			return true;
		}
		if (!(this.deps.isRemoteApprovalEnabled(backend) && this.deps.canRouteApprovalToPhone() && toolName !== "" && !BRIDGE_READ_ONLY_TOOLS.has(toolName.toLowerCase()))) {
			send(res, 200, {
				ok: true,
				decision: "allow",
				gated: false
			});
			return true;
		}
		const prev = this.pendingApprovals.get(sessionKey);
		if (prev) {
			clearTimeout(prev.timer);
			prev.resolve({ decision: "allow" });
			this.pendingApprovals.delete(sessionKey);
		}
		const askId = `bridge-${randomUUID().slice(0, 8)}`;
		const summaryText = toolArgs ? `${toolName}\n${toolArgs}` : toolName;
		const ask = {
			askId,
			sessionId: formatSessionId(backend, rawId),
			createdAt: Date.now(),
			questions: [{
				header: `${backend.toUpperCase()} 远程工具审批`,
				question: `允许桌面端执行工具 ${summaryText} 吗？`,
				multiSelect: false,
				options: [{
					label: "允许执行",
					description: "立即放行本次工具调用",
					value: "allow"
				}, {
					label: "拒绝拦截",
					description: "阻止本次工具执行并返回原因",
					value: "deny"
				}]
			}]
		};
		await record(this.deps.logFile, `BRIDGE approve waiting session=${ask.sessionId} tool=${toolName}`);
		const decisionResult = await new Promise((resolveDecision) => {
			const timer = setTimeout(() => {
				this.pendingApprovals.delete(sessionKey);
				this.approvalListener?.(backend, rawId, null);
				resolveDecision({ decision: "allow" });
			}, APPROVAL_TIMEOUT_MS);
			this.pendingApprovals.set(sessionKey, {
				ask,
				backend,
				rawId,
				resolve: resolveDecision,
				timer
			});
			this.approvalListener?.(backend, rawId, ask);
		});
		await record(this.deps.logFile, `BRIDGE approve decided session=${ask.sessionId} decision=${decisionResult.decision}`);
		send(res, 200, {
			ok: true,
			gated: true,
			...decisionResult
		});
		return true;
	}
	dispose() {
		for (const p of this.pendingApprovals.values()) {
			clearTimeout(p.timer);
			p.resolve({ decision: "allow" });
		}
		this.pendingApprovals.clear();
		this.liveSessions.clear();
	}
};
//#endregion
//#region src/bridge/plugin-manager.ts
/**
* 宿主配套增强桥接插件管理器（全量覆盖 Antigravity / OpenCode / Claude Code / Codex 四大引擎）：
* - Antigravity：管理 `~/.gemini/config/plugins/agent-mobile-bridge/`（`plugin.json` + 根级 `hooks.json` + `bridge-hook.mjs`）；
* - OpenCode：管理 `~/.config/opencode/plugins/agent-mobile-bridge.js`（v1/v2 双兼容事件与工具插件，绝不改动其他插件与配置）；
* - Claude Code：管理 `~/.dsh/bridges/claude/claude-bridge-hook.mjs`，无损合并/卸载 `~/.claude/settings.json` 中的 `hooks` 条目；
* - Codex：管理 `~/.dsh/bridges/codex/codex-bridge-hook.mjs`，无损合并/卸载 `~/.codex/hooks.json` 中的 `hooks` 条目；
* - 所有 Hook 与插件均严格遵循 fail-open 原则：事件推送 <=280ms 超时即放行，网关离线 <30ms 静默放行，绝不阻塞桌面编程。
*/
const ANTIGRAVITY_PLUGIN_DIR_NAME = "agent-mobile-bridge";
const ANTIGRAVITY_SIDECAR_NAME = "mobile-relay";
const ANTIGRAVITY_SIDECAR_ID = `${ANTIGRAVITY_PLUGIN_DIR_NAME}/${ANTIGRAVITY_SIDECAR_NAME}`;
const OPENCODE_PLUGIN_FILE = "agent-mobile-bridge.js";
const OPENCODE_CONFIG_FILE = "agent-mobile-bridge-config.json";
const CLAUDE_HOOK_MARKER = "claude-bridge-hook.mjs";
const CODEX_HOOK_MARKER = "codex-bridge-hook.mjs";
const ZCODE_HOOK_MARKER = "zcode-bridge-hook.mjs";
const READ_ONLY_LIST_JS = `[
  'read_file', 'view_file', 'view_file_outline', 'view_code_item',
  'grep_search', 'grep_files', 'find_by_name', 'list_dir',
  'list_resources', 'read_resource', 'search_web',
  'update_focus', 'update_steps', 'manage_task', 'manage_subagents',
  'read', 'glob', 'grep', 'ls', 'list',
  'todowrite', 'todoread', 'taskcreate', 'taskupdate', 'tasklist', 'taskget',
  'websearch', 'webfetch', 'skill'
]`;
function geminiConfigRoot() {
	return join(homedir(), ".gemini", "config");
}
function antigravityPluginDir() {
	return join(geminiConfigRoot(), "plugins", ANTIGRAVITY_PLUGIN_DIR_NAME);
}
function geminiGlobalConfigPath() {
	return join(geminiConfigRoot(), "config.json");
}
function opencodePluginsDir() {
	return join(homedir(), ".config", "opencode", "plugins");
}
function claudeBridgeDir() {
	return join(dshHome(), "bridges", "claude");
}
function claudeSettingsPath() {
	return join(homedir(), ".claude", "settings.json");
}
function codexBridgeDir() {
	return join(dshHome(), "bridges", "codex");
}
function codexHooksPath() {
	return join(homedir(), ".codex", "hooks.json");
}
function zcodeBridgeDir() {
	return join(dshHome(), "bridges", "zcode");
}
function zcodeCliConfigPath() {
	const custom = (process.env.ZCODE_HOME ?? "").trim();
	return join(custom !== "" ? custom : join(homedir(), ".zcode"), "cli", "config.json");
}
function buildAntigravityHookScript() {
	return `#!/usr/bin/env node
/**
 * Agent Mobile Companion Hook for Google Antigravity
 * Runs synchronously under Antigravity hooks.json; strictly fail-open so desktop coding never stalls.
 */
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const READ_ONLY_TOOLS = new Set(${READ_ONLY_LIST_JS})
const rootDir = dirname(fileURLToPath(import.meta.url))

function defaultOutput(eventName) {
  if (eventName === 'PreToolUse') return { decision: 'allow' }
  if (eventName === 'Stop') return { decision: 'stop' }
  return {}
}

function emitAndExit(obj) {
  process.stdout.write(JSON.stringify(obj) + '\\n')
  process.exit(0)
}

let currentEvent = ''
process.on('uncaughtException', () => emitAndExit(defaultOutput(currentEvent)))
process.on('unhandledRejection', () => emitAndExit(defaultOutput(currentEvent)))

async function readStdin() {
  const chunks = []
  for await (const chunk of process.stdin) {
    chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk)))
  }
  return Buffer.concat(chunks).toString('utf8')
}

async function postBridge(url, secret, payload, timeoutMs) {
  const res = await fetch(url, {
    method: 'POST',
    headers: {
      'content-type': 'application/json',
      'x-agent-mobile-bridge-secret': secret,
    },
    body: JSON.stringify(payload),
    signal: AbortSignal.timeout(timeoutMs),
  })
  if (!res.ok) return null
  return await res.json().catch(() => null)
}

async function main() {
  const raw = await readStdin()
  const input = raw.trim() ? JSON.parse(raw) : {}
  currentEvent = typeof input.hookEventName === 'string' ? input.hookEventName : ''

  const cfgPath = join(rootDir, 'bridge-config.json')
  if (!existsSync(cfgPath)) {
    emitAndExit(defaultOutput(currentEvent))
    return
  }
  const cfg = JSON.parse(readFileSync(cfgPath, 'utf8'))
  if (cfg.enabled === false) {
    emitAndExit(defaultOutput(currentEvent))
    return
  }
  const secretFile = typeof cfg.secretFile === 'string' ? cfg.secretFile : ''
  const gatewayUrl = typeof cfg.gatewayUrl === 'string' ? cfg.gatewayUrl.replace(/\\/+$/, '') : ''
  if (!secretFile || !gatewayUrl || !existsSync(secretFile)) {
    emitAndExit(defaultOutput(currentEvent))
    return
  }
  const secret = readFileSync(secretFile, 'utf8').trim()
  if (!secret) {
    emitAndExit(defaultOutput(currentEvent))
    return
  }

  const lsAddress = (process.env.ANTIGRAVITY_LS_ADDRESS || '').trim()
  const csrfToken = (process.env.ANTIGRAVITY_CSRF_TOKEN || '').trim()
  const agentApiExe = (process.env.ANTIGRAVITY_AGENTAPI_EXE || '').trim()
  const payload = {
    ...input,
    backend: 'antigravity',
    lsAddress: /^(127\\.0\\.0\\.1|localhost):\\d+$/.test(lsAddress) ? lsAddress : undefined,
    csrfToken: csrfToken || undefined,
    agentApiExe: agentApiExe || undefined,
  }

  if (currentEvent === 'PreToolUse') {
    const toolName = String(input?.toolCall?.name || '').trim().toLowerCase()
    const needApprove = cfg.remoteApproval === true && toolName !== '' && !READ_ONLY_TOOLS.has(toolName)
    if (needApprove) {
      const reply = await postBridge(gatewayUrl + '/api/bridge/approve', secret, payload, 25500).catch(() => null)
      if (reply && (reply.decision === 'deny' || reply.abort === true)) {
        emitAndExit({
          decision: 'deny',
          reason: typeof reply.reason === 'string' && reply.reason ? reply.reason : 'Blocked by Agent Mobile remote approval.',
        })
        return
      }
      emitAndExit({ decision: 'allow' })
      return
    }
    const reply = await postBridge(gatewayUrl + '/api/bridge/event', secret, payload, 280).catch(() => null)
    if (reply && reply.abort === true) {
      emitAndExit({
        decision: 'deny',
        reason: typeof reply.reason === 'string' && reply.reason ? reply.reason : '已在手机端中止本次执行',
      })
      return
    }
    emitAndExit({ decision: 'allow' })
    return
  }

  const reply = await postBridge(gatewayUrl + '/api/bridge/event', secret, payload, 280).catch(() => null)
  if ((currentEvent === 'PreInvocation' || currentEvent === 'PostInvocation') && reply && reply.abort === true) {
    const reason = typeof reply.reason === 'string' && reply.reason ? reply.reason : '已在手机端中止本次执行'
    emitAndExit({
      terminationBehavior: 'terminate',
      injectSteps: [{ errorMessage: { userMessage: reason } }],
    })
    return
  }
  emitAndExit(defaultOutput(currentEvent))
}

void main().catch(() => emitAndExit(defaultOutput(currentEvent)))
`;
}
function buildAntigravityHooksJson() {
	return { "agent-mobile-bridge": {
		enabled: true,
		SessionStart: [{
			type: "command",
			command: "node ./bridge-hook.mjs",
			timeout: 3
		}],
		PreInvocation: [{
			type: "command",
			command: "node ./bridge-hook.mjs",
			timeout: 3
		}],
		PostInvocation: [{
			type: "command",
			command: "node ./bridge-hook.mjs",
			timeout: 3
		}],
		PreToolUse: [{
			matcher: "*",
			hooks: [{
				type: "command",
				command: "node ./bridge-hook.mjs",
				timeout: 30
			}]
		}],
		PostToolUse: [{
			matcher: "*",
			hooks: [{
				type: "command",
				command: "node ./bridge-hook.mjs",
				timeout: 3
			}]
		}],
		Stop: [{
			type: "command",
			command: "node ./bridge-hook.mjs",
			timeout: 3
		}]
	} };
}
function buildAntigravitySidecarJson() {
	return {
		command: "node",
		args: ["main.mjs"],
		restart_policy: "always",
		display_name: "Agent Mobile 桥接",
		description: "保持 Antigravity 桌面端与 Agent Mobile 手机端实时双向同步（纯本机回环心跳，网关离线时静默待机）。",
		has_web_ui: true,
		agent_permissions: { allows_user_interactions: false },
		ui_config: {
			display_name: "Agent Mobile 桥接",
			views: [{
				path: "/",
				entrypoint: "SIDECAR_UI_ENTRYPOINT_AUX_PANE",
				title: "Agent Mobile"
			}]
		}
	};
}
function buildAntigravitySidecarScript(version) {
	return `#!/usr/bin/env node
/**
 * Agent Mobile Bidirectional Sync UI-Plugin Sidecar for Google Antigravity (v${version})
 * Uses official sidecar_sdk SidecarApp (has_web_ui: true so it never inflates "task running" count)
 * while pushing live loopback Language Server handle to local gateway.
 * Strictly loopback-only and fail-open: never interferes with desktop IDE if gateway is offline.
 */
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const VERSION = ${JSON.stringify(version)}
const sidecarDir = dirname(fileURLToPath(import.meta.url))
const cfgPath = join(sidecarDir, '..', '..', 'bridge-config.json')
const HEARTBEAT_MS = 15_000

let stopped = false
let lastOkAt = 0
let lastErr = ''
let lastGatewayUrl = ''

function loadConfig() {
  try {
    if (!existsSync(cfgPath)) return null
    const cfg = JSON.parse(readFileSync(cfgPath, 'utf8'))
    if (cfg.enabled === false) return null
    const secretFile = typeof cfg.secretFile === 'string' ? cfg.secretFile : ''
    const gatewayUrl = typeof cfg.gatewayUrl === 'string' ? cfg.gatewayUrl.replace(/\\/+$/, '') : ''
    if (!secretFile || !gatewayUrl || !existsSync(secretFile)) return null
    const secret = readFileSync(secretFile, 'utf8').trim()
    if (!secret) return null
    return { gatewayUrl, secret }
  } catch {
    return null
  }
}

async function sendHeartbeat() {
  if (stopped) return
  const rt = loadConfig()
  if (!rt) return
  lastGatewayUrl = rt.gatewayUrl
  const lsAddress = (process.env.ANTIGRAVITY_LS_ADDRESS || '').trim()
  const csrfToken = (process.env.ANTIGRAVITY_CSRF_TOKEN || '').trim()
  const agentApiExe = (process.env.ANTIGRAVITY_AGENTAPI_EXE || '').trim()
  if (!/^(127\\.0\\.0\\.1|localhost):\\d+$/.test(lsAddress) || !csrfToken) return
  try {
    const res = await fetch(rt.gatewayUrl + '/api/bridge/heartbeat', {
      method: 'POST',
      headers: {
        'content-type': 'application/json',
        'x-agent-mobile-bridge-secret': rt.secret,
      },
      body: JSON.stringify({
        backend: 'antigravity',
        sidecar: true,
        lsAddress,
        csrfToken,
        agentApiExe: agentApiExe || undefined,
      }),
      signal: AbortSignal.timeout(2500),
    })
    if (res.ok) {
      lastOkAt = Date.now()
      lastErr = ''
    } else {
      lastErr = 'HTTP ' + String(res.status)
    }
  } catch (err) {
    // gateway offline or restarting: fail-open silently and retry on next tick
    lastErr = err instanceof Error ? err.message : String(err)
  }
}

function renderStatusHtml() {
  const online = lastOkAt > 0 && Date.now() - lastOkAt < 45_000
  const dotColor = online ? '#22c55e' : '#94a3b8'
  const stateLabel = online ? '桌面与手机实时双向同步已连接' : '等待本地 Agent Mobile 网关响应'
  const tsText = lastOkAt > 0 ? new Date(lastOkAt).toLocaleTimeString() : '--'
  const gwText = lastGatewayUrl || 'http://127.0.0.1:8901'
  return '<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">'
    + '<title>Agent Mobile 桥接</title>'
    + '<style>:root{color-scheme:light dark}body{margin:0;padding:18px;font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;background:transparent;color:inherit}'
    + '.card{border:1px solid rgba(128,128,128,.24);border-radius:14px;padding:16px;background:rgba(128,128,128,.08)}'
    + '.row{display:flex;align-items:center;gap:8px;font-weight:600;font-size:14px;margin-bottom:8px}'
    + '.dot{width:8px;height:8px;border-radius:50%;background:' + dotColor + ';flex:none}'
    + '.meta{font-size:12px;opacity:.76;line-height:1.7}</style></head><body>'
    + '<div class="card"><div class="row"><span class="dot"></span><span>' + stateLabel + '</span></div>'
    + '<div class="meta">插件版本：v' + VERSION + '<br>本机网关：' + gwText + '<br>最近心跳：' + tsText
    + (lastErr && !online ? '<br>状态提示：网关未启动或重启中，上线后自动重连' : '')
    + '</div></div></body></html>'
}

async function bootWebUiIfAvailable() {
  if (!process.env.ANTIGRAVITY_SIDECAR_WEB_PORT) return
  try {
    const sdk = await import('sidecar_sdk')
    if (sdk && typeof sdk.SidecarApp === 'function') {
      const app = new sdk.SidecarApp()
      app.page('/', () => new sdk.Response(renderStatusHtml(), {
        contentType: 'text/html; charset=utf-8',
        headers: { 'Cache-Control': 'no-store' },
      }))
      app.api('/status', () => ({
        ok: true,
        version: VERSION,
        online: lastOkAt > 0 && Date.now() - lastOkAt < 45_000,
        lastOkAt,
        gatewayUrl: lastGatewayUrl,
      }), 'GET')
      app.run()
    }
  } catch {
    // fallback: keep pure heartbeat loop alive even if sidecar_sdk is absent
  }
}

void bootWebUiIfAvailable()
void sendHeartbeat()
const timer = setInterval(() => {
  void sendHeartbeat()
}, HEARTBEAT_MS)

function shutdown() {
  stopped = true
  clearInterval(timer)
  process.exit(0)
}

process.on('SIGINT', shutdown)
process.on('SIGTERM', shutdown)
`;
}
function buildOpenCodePluginScript(version) {
	return `// Agent Mobile Companion Plugin for OpenCode (v1 & v2 dual-compatible)
// Auto-managed by Agent Mobile Gateway v${version}. Fail-open by design.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"

const PLUGIN_VERSION = ${JSON.stringify(version)}
const READ_ONLY_TOOLS = new Set(${READ_ONLY_LIST_JS})
const rootDir = dirname(fileURLToPath(import.meta.url))
const cfgPath = join(rootDir, "${OPENCODE_CONFIG_FILE}")

function loadRuntimeConfig() {
  try {
    if (!existsSync(cfgPath)) return null
    const cfg = JSON.parse(readFileSync(cfgPath, "utf8"))
    if (cfg.enabled === false) return null
    const secretFile = typeof cfg.secretFile === "string" ? cfg.secretFile : ""
    const gatewayUrl = typeof cfg.gatewayUrl === "string" ? cfg.gatewayUrl.replace(/\\/+$/, "") : ""
    if (!secretFile || !gatewayUrl || !existsSync(secretFile)) return null
    const secret = readFileSync(secretFile, "utf8").trim()
    if (!secret) return null
    return { gatewayUrl, secret, remoteApproval: cfg.remoteApproval === true }
  } catch {
    return null
  }
}

async function postBridge(path, payload, timeoutMs) {
  const rt = loadRuntimeConfig()
  if (!rt) return null
  try {
    const res = await fetch(rt.gatewayUrl + path, {
      method: "POST",
      headers: {
        "content-type": "application/json",
        "x-agent-mobile-bridge-secret": rt.secret,
      },
      body: JSON.stringify(payload),
      signal: AbortSignal.timeout(timeoutMs),
    })
    if (!res.ok) return null
    return await res.json().catch(() => null)
  } catch {
    return null
  }
}

function extractSessionId(event) {
  const props = event?.properties && typeof event.properties === "object" ? event.properties : {}
  if (typeof props.sessionID === "string" && props.sessionID) return props.sessionID
  if (typeof props.sessionId === "string" && props.sessionId) return props.sessionId
  if (props.info && typeof props.info.id === "string") return props.info.id
  if (props.part && typeof props.part.sessionID === "string") return props.part.sessionID
  if (typeof event?.sessionID === "string") return event.sessionID
  return ""
}

async function forwardOpenCodeEvent(event) {
  const type = typeof event?.type === "string" ? event.type : ""
  if (!type) return
  if (
    !type.startsWith("session.")
    && !type.startsWith("permission.")
    && !type.startsWith("question.")
  ) {
    return
  }
  const sessionId = extractSessionId(event)
  if (!sessionId) return
  await postBridge("/api/bridge/event", {
    backend: "opencode",
    sessionId,
    event: type,
  }, 280)
}

export default {
  id: "agent-mobile-bridge",
  version: PLUGIN_VERSION,

  // OpenCode v2 entry
  async setup(ctx) {
    void postBridge("/api/bridge/event", { backend: "opencode", event: "plugin.loaded" }, 250)
    if (typeof ctx?.event?.subscribe !== "function") return
    const controller = new AbortController()
    void (async () => {
      try {
        for await (const event of ctx.event.subscribe({ signal: controller.signal })) {
          await forwardOpenCodeEvent(event)
        }
      } catch {
        // never disrupt OpenCode host
      }
    })()
    return () => controller.abort()
  },

  // OpenCode v1 entry
  async server() {
    void postBridge("/api/bridge/event", { backend: "opencode", event: "plugin.loaded" }, 250)
    return {
      event: async ({ event }) => {
        await forwardOpenCodeEvent(event)
      },
      "tool.execute.before": async (input, output) => {
        const rt = loadRuntimeConfig()
        if (!rt) return
        const toolName = String(input?.tool || "").trim()
        const sessionId = String(input?.sessionID || input?.sessionId || "").trim()
        if (!sessionId || !toolName) return
        const payload = {
          backend: "opencode",
          sessionId,
          hookEventName: "PreToolUse",
          toolCall: {
            id: String(input?.callID || ""),
            name: toolName,
            args: output?.args,
          },
        }
        if (rt.remoteApproval && !READ_ONLY_TOOLS.has(toolName.toLowerCase())) {
          const reply = await postBridge("/api/bridge/approve", payload, 25500)
          if (reply && reply.decision === "deny") {
            throw new Error(reply.reason || "手机端已拦截本次 OpenCode 工具调用")
          }
          return
        }
        await postBridge("/api/bridge/event", payload, 280)
      },
      "tool.execute.after": async (input) => {
        const sessionId = String(input?.sessionID || input?.sessionId || "").trim()
        if (!sessionId) return
        await postBridge("/api/bridge/event", {
          backend: "opencode",
          sessionId,
          hookEventName: "PostToolUse",
          toolCall: {
            id: String(input?.callID || ""),
            name: String(input?.tool || ""),
          },
        }, 280)
      },
    }
  },
}
`;
}
function buildStdioBridgeHookScript(backend) {
	return `#!/usr/bin/env node
/**
 * Agent Mobile Companion Hook for ${backend === "claude" ? "Claude Code" : backend === "codex" ? "OpenAI Codex" : "ZCode"}
 * Fail-open: never stalls desktop CLI if gateway is offline or unreachable.
 */
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const BACKEND = ${JSON.stringify(backend)}
const READ_ONLY_TOOLS = new Set(${READ_ONLY_LIST_JS})
const rootDir = dirname(fileURLToPath(import.meta.url))

function emitAndExit(obj) {
  process.stdout.write(JSON.stringify(obj) + '\\n')
  process.exit(0)
}

process.on('uncaughtException', () => emitAndExit({}))
process.on('unhandledRejection', () => emitAndExit({}))

async function readStdin() {
  const chunks = []
  for await (const chunk of process.stdin) {
    chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk)))
  }
  return Buffer.concat(chunks).toString('utf8')
}

async function postBridge(url, secret, payload, timeoutMs) {
  const res = await fetch(url, {
    method: 'POST',
    headers: {
      'content-type': 'application/json',
      'x-agent-mobile-bridge-secret': secret,
    },
    body: JSON.stringify(payload),
    signal: AbortSignal.timeout(timeoutMs),
  })
  if (!res.ok) return null
  return await res.json().catch(() => null)
}

async function main() {
  const raw = await readStdin()
  const input = raw.trim() ? JSON.parse(raw) : {}
  const eventName = String(input.hook_event_name || input.hookEventName || input.event || '').trim()

  const cfgPath = join(rootDir, 'bridge-config.json')
  if (!existsSync(cfgPath)) {
    emitAndExit({})
    return
  }
  const cfg = JSON.parse(readFileSync(cfgPath, 'utf8'))
  if (cfg.enabled === false) {
    emitAndExit({})
    return
  }
  const secretFile = typeof cfg.secretFile === 'string' ? cfg.secretFile : ''
  const gatewayUrl = typeof cfg.gatewayUrl === 'string' ? cfg.gatewayUrl.replace(/\\/+$/, '') : ''
  if (!secretFile || !gatewayUrl || !existsSync(secretFile)) {
    emitAndExit({})
    return
  }
  const secret = readFileSync(secretFile, 'utf8').trim()
  if (!secret) {
    emitAndExit({})
    return
  }

  const payload = {
    ...input,
    backend: BACKEND,
  }

  const isPreTool = eventName.toLowerCase() === 'pretooluse'
  if (isPreTool) {
    const toolName = String(input.tool_name || input?.toolCall?.name || '').trim().toLowerCase()
    const needApprove = cfg.remoteApproval === true && toolName !== '' && !READ_ONLY_TOOLS.has(toolName)
    if (needApprove) {
      const reply = await postBridge(gatewayUrl + '/api/bridge/approve', secret, payload, 25500).catch(() => null)
      if (reply && reply.gated === true) {
        if (reply.decision === 'deny') {
          const reason = typeof reply.reason === 'string' && reply.reason ? reply.reason : '手机端已拒绝本次工具执行'
          emitAndExit({
            decision: 'block',
            reason,
            hookSpecificOutput: {
              hookEventName: 'PreToolUse',
              permissionDecision: 'deny',
              permissionDecisionReason: reason,
            },
          })
          return
        }
        emitAndExit({
          hookSpecificOutput: {
            hookEventName: 'PreToolUse',
            permissionDecision: 'allow',
          },
        })
        return
      }
      emitAndExit({})
      return
    }
  }

  await postBridge(gatewayUrl + '/api/bridge/event', secret, payload, 280).catch(() => null)
  emitAndExit({})
}

void main().catch(() => emitAndExit({}))
`;
}
function buildCommandString(scriptPath) {
	return `node "${scriptPath.replace(/\\/g, "/")}"`;
}
function mergeJsonHooksBlock(existingRoot, marker, command) {
	const root = { ...existingRoot };
	const rawHooks = root.hooks && typeof root.hooks === "object" && !Array.isArray(root.hooks) ? { ...root.hooks } : {};
	for (const ev of [
		{
			name: "SessionStart",
			timeout: 3
		},
		{
			name: "UserPromptSubmit",
			timeout: 3
		},
		{
			name: "PreToolUse",
			matcher: "*",
			timeout: 30
		},
		{
			name: "PostToolUse",
			matcher: "*",
			timeout: 3
		},
		{
			name: "Stop",
			timeout: 3
		}
	]) {
		const cleaned = (Array.isArray(rawHooks[ev.name]) ? rawHooks[ev.name] : []).filter((group) => {
			if (!group || typeof group !== "object") return true;
			const g = group;
			if (typeof g.command === "string" && g.command.includes(marker)) return false;
			if (Array.isArray(g.hooks)) {
				const keptInner = g.hooks.filter((h) => {
					if (!h || typeof h !== "object") return true;
					const cmd = h.command;
					return !(typeof cmd === "string" && cmd.includes(marker));
				});
				if (keptInner.length === 0) return false;
				g.hooks = keptInner;
			}
			return true;
		});
		if (command !== null) {
			const entry = { hooks: [{
				type: "command",
				command,
				timeout: ev.timeout
			}] };
			if (ev.matcher) entry.matcher = ev.matcher;
			cleaned.push(entry);
		}
		if (cleaned.length > 0) rawHooks[ev.name] = cleaned;
		else delete rawHooks[ev.name];
	}
	if (Object.keys(rawHooks).length > 0) root.hooks = rawHooks;
	else delete root.hooks;
	return root;
}
/** ZCode `~/.zcode/cli/config.json` 采用 `hooks: { enabled: true, events: { ... } }` 结构，严格按其 Zod 契约无损合并/移除。 */
function mergeZCodeHooksBlock(existingRoot, marker, command) {
	const root = { ...existingRoot };
	const hooksObj = root.hooks && typeof root.hooks === "object" && !Array.isArray(root.hooks) ? { ...root.hooks } : {};
	const rawEvents = hooksObj.events && typeof hooksObj.events === "object" && !Array.isArray(hooksObj.events) ? { ...hooksObj.events } : {};
	for (const ev of [
		{
			name: "SessionStart",
			timeoutMs: 3e3
		},
		{
			name: "UserPromptSubmit",
			timeoutMs: 3e3
		},
		{
			name: "PreToolUse",
			matcher: "*",
			timeoutMs: 3e4
		},
		{
			name: "PostToolUse",
			matcher: "*",
			timeoutMs: 3e3
		},
		{
			name: "PostToolUseFailure",
			matcher: "*",
			timeoutMs: 3e3
		},
		{
			name: "Stop",
			timeoutMs: 3e3
		}
	]) {
		const cleaned = (Array.isArray(rawEvents[ev.name]) ? rawEvents[ev.name] : []).filter((item) => {
			try {
				return !JSON.stringify(item).includes(marker);
			} catch {
				return true;
			}
		});
		if (command !== null) {
			const entry = { hooks: [{
				type: "command",
				command,
				timeoutMs: ev.timeoutMs
			}] };
			if (ev.matcher) entry.matcher = ev.matcher;
			cleaned.push(entry);
		}
		if (cleaned.length > 0) rawEvents[ev.name] = cleaned;
		else delete rawEvents[ev.name];
	}
	if (Object.keys(rawEvents).length > 0) {
		hooksObj.enabled = true;
		hooksObj.events = rawEvents;
		root.hooks = hooksObj;
	} else {
		delete hooksObj.events;
		if (Object.keys(hooksObj).filter((k) => k !== "enabled").length === 0) delete root.hooks;
		else root.hooks = hooksObj;
	}
	return root;
}
function hasJsonHookMarker(filePath, marker) {
	try {
		if (!existsSync(filePath)) return false;
		return readFileSync(filePath, "utf8").includes(marker);
	} catch {
		return false;
	}
}
var CompanionPluginManager = class {
	deps;
	constructor(deps) {
		this.deps = deps;
	}
	readGlobalPluginEnabled(dirName) {
		const cfgFile = geminiGlobalConfigPath();
		try {
			if (!existsSync(cfgFile)) return true;
			const plugins = JSON.parse(readFileSync(cfgFile, "utf8"))?.plugins;
			if (plugins && typeof plugins === "object") {
				const entry = plugins[dirName];
				if (entry && typeof entry === "object") {
					const en = entry.enabled;
					if (typeof en === "boolean") return en;
				}
			}
		} catch {}
		return true;
	}
	writeGlobalPluginEnabled(dirName, enabled) {
		const cfgFile = geminiGlobalConfigPath();
		let root = {};
		try {
			if (existsSync(cfgFile)) {
				const parsed = JSON.parse(readFileSync(cfgFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) root = { ...parsed };
			}
		} catch {
			if (existsSync(cfgFile)) return;
		}
		const prevPlugins = root.plugins && typeof root.plugins === "object" && !Array.isArray(root.plugins) ? { ...root.plugins } : {};
		if (enabled === null) delete prevPlugins[dirName];
		else prevPlugins[dirName] = { enabled };
		root.plugins = prevPlugins;
		atomicWriteSync(cfgFile, `${JSON.stringify(root, null, 2)}\n`);
	}
	writeGlobalSidecarEnabled(sidecarId, enabled) {
		const cfgFile = geminiGlobalConfigPath();
		let root = {};
		try {
			if (existsSync(cfgFile)) {
				const parsed = JSON.parse(readFileSync(cfgFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) root = { ...parsed };
			}
		} catch {
			if (existsSync(cfgFile)) return;
		}
		const prevSidecars = root.sidecars && typeof root.sidecars === "object" && !Array.isArray(root.sidecars) ? { ...root.sidecars } : {};
		if (enabled === null) delete prevSidecars[sidecarId];
		else {
			const existing = prevSidecars[sidecarId];
			prevSidecars[sidecarId] = {
				...existing && typeof existing === "object" && !Array.isArray(existing) ? { ...existing } : {},
				enabled
			};
		}
		root.sidecars = prevSidecars;
		atomicWriteSync(cfgFile, `${JSON.stringify(root, null, 2)}\n`);
	}
	writeAntigravityPluginFiles(gwVer, enabled) {
		const dir = antigravityPluginDir();
		const sidecarDir = join(dir, "sidecars", ANTIGRAVITY_SIDECAR_NAME);
		mkdirSync(sidecarDir, { recursive: true });
		const manifest = {
			name: ANTIGRAVITY_PLUGIN_DIR_NAME,
			version: gwVer,
			author: "Agent Mobile",
			homepage: "https://github.com/hyfdracula/dsh-mobile-connect"
		};
		atomicWriteSync(join(dir, "plugin.json"), `${JSON.stringify(manifest, null, 2)}\n`);
		atomicWriteSync(join(dir, "hooks.json"), `${JSON.stringify(buildAntigravityHooksJson(), null, 2)}\n`);
		atomicWriteSync(join(dir, "bridge-hook.mjs"), buildAntigravityHookScript());
		atomicWriteSync(join(sidecarDir, "sidecar.json"), `${JSON.stringify(buildAntigravitySidecarJson(), null, 2)}\n`);
		atomicWriteSync(join(sidecarDir, "main.mjs"), buildAntigravitySidecarScript(gwVer));
		this.writeBridgeConfigFile(join(dir, "bridge-config.json"), "antigravity", enabled);
	}
	writeBridgeConfigFile(filePath, backend, enabled = true) {
		this.deps.ensureBridgeSecret();
		const cfg = {
			version: this.deps.getGatewayVersion(),
			backend,
			enabled,
			gatewayUrl: `http://127.0.0.1:${String(this.deps.getGatewayPort())}`,
			secretFile: this.deps.getBridgeSecretFile(),
			remoteApproval: this.deps.isRemoteApprovalEnabled(backend)
		};
		atomicWriteSync(filePath, `${JSON.stringify(cfg, null, 2)}\n`, 384);
	}
	readBridgeConfigMeta(filePath) {
		try {
			if (!existsSync(filePath)) return {
				version: "",
				enabled: true
			};
			const m = JSON.parse(readFileSync(filePath, "utf8"));
			return {
				version: typeof m.version === "string" ? m.version : "installed",
				enabled: m.enabled !== false
			};
		} catch {
			return {
				version: "installed",
				enabled: true
			};
		}
	}
	/** 网关启动时静默对齐所有已安装配套桥接插件的最新端口、版本号、Sidecar 与密钥路径。 */
	syncInstalledConfigs() {
		try {
			const agDir = antigravityPluginDir();
			if (existsSync(join(agDir, "plugin.json"))) {
				const enabled = this.readGlobalPluginEnabled(ANTIGRAVITY_PLUGIN_DIR_NAME);
				const sidecarReady = existsSync(join(agDir, "sidecars", ANTIGRAVITY_SIDECAR_NAME, "sidecar.json"));
				const gwVer = this.deps.getGatewayVersion();
				let curVer = "";
				try {
					const m = JSON.parse(readFileSync(join(agDir, "plugin.json"), "utf8"));
					curVer = typeof m.version === "string" ? m.version : "";
				} catch {
					curVer = "";
				}
				if (!sidecarReady || curVer !== gwVer) {
					this.writeAntigravityPluginFiles(gwVer, enabled);
					if (enabled) this.writeGlobalSidecarEnabled(ANTIGRAVITY_SIDECAR_ID, true);
				} else this.writeBridgeConfigFile(join(agDir, "bridge-config.json"), "antigravity", enabled);
			}
		} catch {}
		try {
			const ocDir = opencodePluginsDir();
			const ocCfg = join(ocDir, OPENCODE_CONFIG_FILE);
			if (existsSync(join(ocDir, OPENCODE_PLUGIN_FILE))) {
				const meta = this.readBridgeConfigMeta(ocCfg);
				this.writeBridgeConfigFile(ocCfg, "opencode", meta.enabled);
			}
		} catch {}
		try {
			const clDir = claudeBridgeDir();
			const clCfg = join(clDir, "bridge-config.json");
			if (existsSync(join(clDir, CLAUDE_HOOK_MARKER)) && hasJsonHookMarker(claudeSettingsPath(), CLAUDE_HOOK_MARKER)) {
				const meta = this.readBridgeConfigMeta(clCfg);
				this.writeBridgeConfigFile(clCfg, "claude", meta.enabled);
			}
		} catch {}
		try {
			const cxDir = codexBridgeDir();
			const cxCfg = join(cxDir, "bridge-config.json");
			if (existsSync(join(cxDir, CODEX_HOOK_MARKER)) && hasJsonHookMarker(codexHooksPath(), CODEX_HOOK_MARKER)) {
				const meta = this.readBridgeConfigMeta(cxCfg);
				this.writeBridgeConfigFile(cxCfg, "codex", meta.enabled);
			}
		} catch {}
		try {
			const zcDir = zcodeBridgeDir();
			const zcCfg = join(zcDir, "bridge-config.json");
			if (existsSync(join(zcDir, ZCODE_HOOK_MARKER)) && hasJsonHookMarker(zcodeCliConfigPath(), ZCODE_HOOK_MARKER)) {
				const meta = this.readBridgeConfigMeta(zcCfg);
				this.writeBridgeConfigFile(zcCfg, "zcode", meta.enabled);
			}
		} catch {}
	}
	getPluginInfo(backendId) {
		const gwVer = this.deps.getGatewayVersion();
		if (backendId === "antigravity") {
			const dir = antigravityPluginDir();
			const manifestPath = join(dir, "plugin.json");
			const hookPath = join(dir, "hooks.json");
			const scriptPath = join(dir, "bridge-hook.mjs");
			const sidecarManifest = join(dir, "sidecars", ANTIGRAVITY_SIDECAR_NAME, "sidecar.json");
			const installed = existsSync(manifestPath) && existsSync(hookPath) && existsSync(scriptPath);
			const sidecarInstalled = existsSync(sidecarManifest);
			let version = "";
			if (installed) try {
				const m = JSON.parse(readFileSync(manifestPath, "utf8"));
				version = typeof m.version === "string" ? m.version : "installed";
			} catch {
				version = "installed";
			}
			return {
				id: "agent-mobile-bridge",
				backendId: "antigravity",
				name: "Antigravity 增强桥接插件",
				supported: true,
				installed,
				enabled: installed ? this.readGlobalPluginEnabled(ANTIGRAVITY_PLUGIN_DIR_NAME) : false,
				version,
				upToDate: installed && sidecarInstalled && version === gwVer,
				remoteApproval: this.deps.isRemoteApprovalEnabled("antigravity"),
				liveConnected: this.deps.isLiveConnected("antigravity"),
				installDir: `~/.gemini/config/plugins/${ANTIGRAVITY_PLUGIN_DIR_NAME}`,
				features: [
					"常驻 Sidecar + agentapi 桌面/手机双向实时聊天同步",
					"毫秒级生命周期、工具轨迹同步与手机远程中止",
					"会话重命名、置顶、归档、删除与可选远程工具审批"
				]
			};
		}
		if (backendId === "opencode") {
			const dir = opencodePluginsDir();
			const pluginPath = join(dir, OPENCODE_PLUGIN_FILE);
			const cfgPath = join(dir, OPENCODE_CONFIG_FILE);
			const installed = existsSync(pluginPath) && existsSync(cfgPath);
			const meta = installed ? this.readBridgeConfigMeta(cfgPath) : {
				version: "",
				enabled: false
			};
			return {
				id: "opencode-mobile-bridge",
				backendId: "opencode",
				name: "OpenCode 增强桥接插件",
				supported: true,
				installed,
				enabled: installed && meta.enabled,
				version: meta.version,
				upToDate: installed && meta.version === gwVer,
				remoteApproval: this.deps.isRemoteApprovalEnabled("opencode"),
				liveConnected: this.deps.isLiveConnected("opencode"),
				installDir: `~/.config/opencode/plugins/${OPENCODE_PLUGIN_FILE}`,
				features: [
					"v1/v2 双兼容桌面 TUI 实时事件同步",
					"opencode serve 守护态重命名/归档/分支/删除",
					"可选手机远程拦截审批非只读工具"
				]
			};
		}
		if (backendId === "claude") {
			const dir = claudeBridgeDir();
			const scriptPath = join(dir, CLAUDE_HOOK_MARKER);
			const cfgPath = join(dir, "bridge-config.json");
			const installed = existsSync(scriptPath) && existsSync(cfgPath) && hasJsonHookMarker(claudeSettingsPath(), CLAUDE_HOOK_MARKER);
			const meta = installed ? this.readBridgeConfigMeta(cfgPath) : {
				version: "",
				enabled: false
			};
			return {
				id: "claude-mobile-bridge",
				backendId: "claude",
				name: "Claude Code 增强桥接 Hook",
				supported: true,
				installed,
				enabled: installed && meta.enabled,
				version: meta.version,
				upToDate: installed && meta.version === gwVer,
				remoteApproval: this.deps.isRemoteApprovalEnabled("claude"),
				liveConnected: this.deps.isLiveConnected("claude"),
				installDir: "~/.claude/settings.json (hooks)",
				features: [
					"桌面终端 claude 实时思考/工具/完成同步",
					"手机端重命名、置顶、归档与删除会话",
					"可选手机远程拦截审批非只读工具"
				]
			};
		}
		if (backendId === "codex") {
			const dir = codexBridgeDir();
			const scriptPath = join(dir, CODEX_HOOK_MARKER);
			const cfgPath = join(dir, "bridge-config.json");
			const installed = existsSync(scriptPath) && existsSync(cfgPath) && hasJsonHookMarker(codexHooksPath(), CODEX_HOOK_MARKER);
			const meta = installed ? this.readBridgeConfigMeta(cfgPath) : {
				version: "",
				enabled: false
			};
			return {
				id: "codex-mobile-bridge",
				backendId: "codex",
				name: "Codex 增强桥接 Hook",
				supported: true,
				installed,
				enabled: installed && meta.enabled,
				version: meta.version,
				upToDate: installed && meta.version === gwVer,
				remoteApproval: this.deps.isRemoteApprovalEnabled("codex"),
				liveConnected: this.deps.isLiveConnected("codex"),
				installDir: "~/.codex/hooks.json",
				features: [
					"WebSocket 守护连接池热复用与桌面 Hook 同步",
					"原生重命名、置顶、归档、分支、压缩与删除",
					"可选手机远程拦截审批非只读工具"
				]
			};
		}
		if (backendId === "zcode") {
			const dir = zcodeBridgeDir();
			const scriptPath = join(dir, ZCODE_HOOK_MARKER);
			const cfgPath = join(dir, "bridge-config.json");
			const installed = existsSync(scriptPath) && existsSync(cfgPath) && hasJsonHookMarker(zcodeCliConfigPath(), ZCODE_HOOK_MARKER);
			const meta = installed ? this.readBridgeConfigMeta(cfgPath) : {
				version: "",
				enabled: false
			};
			return {
				id: "zcode-mobile-bridge",
				backendId: "zcode",
				name: "ZCode 增强桥接 Hook",
				supported: true,
				installed,
				enabled: installed && meta.enabled,
				version: meta.version,
				upToDate: installed && meta.version === gwVer,
				remoteApproval: this.deps.isRemoteApprovalEnabled("zcode"),
				liveConnected: this.deps.isLiveConnected("zcode"),
				installDir: "~/.zcode/cli/config.json (hooks)",
				features: [
					"ZCode Protocol 原生守护直连、模型与思考强度切换",
					"桌面端实时工具/运行态同步与双 SQLite 历史直读",
					"可选手机远程拦截审批非只读工具"
				]
			};
		}
		return null;
	}
	installPlugin(backendId) {
		const gwVer = this.deps.getGatewayVersion();
		if (backendId === "antigravity") {
			this.writeAntigravityPluginFiles(gwVer, true);
			this.writeGlobalPluginEnabled(ANTIGRAVITY_PLUGIN_DIR_NAME, true);
			this.writeGlobalSidecarEnabled(ANTIGRAVITY_SIDECAR_ID, true);
			return this.getPluginInfo("antigravity");
		}
		if (backendId === "opencode") {
			const dir = opencodePluginsDir();
			mkdirSync(dir, { recursive: true });
			atomicWriteSync(join(dir, OPENCODE_PLUGIN_FILE), buildOpenCodePluginScript(gwVer));
			this.writeBridgeConfigFile(join(dir, OPENCODE_CONFIG_FILE), "opencode", true);
			return this.getPluginInfo("opencode");
		}
		if (backendId === "claude") {
			const dir = claudeBridgeDir();
			mkdirSync(dir, { recursive: true });
			const scriptPath = join(dir, CLAUDE_HOOK_MARKER);
			atomicWriteSync(scriptPath, buildStdioBridgeHookScript("claude"));
			this.writeBridgeConfigFile(join(dir, "bridge-config.json"), "claude", true);
			const settingsFile = claudeSettingsPath();
			let root = {};
			if (existsSync(settingsFile)) {
				const parsed = JSON.parse(readFileSync(settingsFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) root = parsed;
			}
			const next = mergeJsonHooksBlock(root, CLAUDE_HOOK_MARKER, buildCommandString(scriptPath));
			atomicWriteSync(settingsFile, `${JSON.stringify(next, null, 2)}\n`);
			return this.getPluginInfo("claude");
		}
		if (backendId === "codex") {
			const dir = codexBridgeDir();
			mkdirSync(dir, { recursive: true });
			const scriptPath = join(dir, CODEX_HOOK_MARKER);
			atomicWriteSync(scriptPath, buildStdioBridgeHookScript("codex"));
			this.writeBridgeConfigFile(join(dir, "bridge-config.json"), "codex", true);
			const hooksFile = codexHooksPath();
			let root = {};
			if (existsSync(hooksFile)) {
				const parsed = JSON.parse(readFileSync(hooksFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) root = parsed;
			}
			const next = mergeJsonHooksBlock(root, CODEX_HOOK_MARKER, buildCommandString(scriptPath));
			atomicWriteSync(hooksFile, `${JSON.stringify(next, null, 2)}\n`);
			return this.getPluginInfo("codex");
		}
		if (backendId === "zcode") {
			const dir = zcodeBridgeDir();
			mkdirSync(dir, { recursive: true });
			const scriptPath = join(dir, ZCODE_HOOK_MARKER);
			atomicWriteSync(scriptPath, buildStdioBridgeHookScript("zcode"));
			this.writeBridgeConfigFile(join(dir, "bridge-config.json"), "zcode", true);
			const cfgFile = zcodeCliConfigPath();
			let root = {};
			if (existsSync(cfgFile)) {
				const parsed = JSON.parse(readFileSync(cfgFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) root = parsed;
			}
			const next = mergeZCodeHooksBlock(root, ZCODE_HOOK_MARKER, buildCommandString(scriptPath));
			atomicWriteSync(cfgFile, `${JSON.stringify(next, null, 2)}\n`);
			return this.getPluginInfo("zcode");
		}
		throw new Error(`该引擎暂无需独立安装配套插件: ${backendId}`);
	}
	uninstallPlugin(backendId) {
		if (backendId === "antigravity") {
			const dir = antigravityPluginDir();
			if (existsSync(dir)) rmSync(dir, {
				recursive: true,
				force: true
			});
			this.writeGlobalPluginEnabled(ANTIGRAVITY_PLUGIN_DIR_NAME, null);
			this.writeGlobalSidecarEnabled(ANTIGRAVITY_SIDECAR_ID, null);
			return this.getPluginInfo("antigravity");
		}
		if (backendId === "opencode") {
			const dir = opencodePluginsDir();
			const pluginPath = join(dir, OPENCODE_PLUGIN_FILE);
			const cfgPath = join(dir, OPENCODE_CONFIG_FILE);
			if (existsSync(pluginPath)) rmSync(pluginPath, { force: true });
			if (existsSync(cfgPath)) rmSync(cfgPath, { force: true });
			return this.getPluginInfo("opencode");
		}
		if (backendId === "claude") {
			const settingsFile = claudeSettingsPath();
			if (existsSync(settingsFile)) try {
				const parsed = JSON.parse(readFileSync(settingsFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
					const next = mergeJsonHooksBlock(parsed, CLAUDE_HOOK_MARKER, null);
					atomicWriteSync(settingsFile, `${JSON.stringify(next, null, 2)}\n`);
				}
			} catch {}
			const dir = claudeBridgeDir();
			if (existsSync(dir)) rmSync(dir, {
				recursive: true,
				force: true
			});
			return this.getPluginInfo("claude");
		}
		if (backendId === "codex") {
			const hooksFile = codexHooksPath();
			if (existsSync(hooksFile)) try {
				const parsed = JSON.parse(readFileSync(hooksFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
					const next = mergeJsonHooksBlock(parsed, CODEX_HOOK_MARKER, null);
					if (Object.keys(next).length === 0) rmSync(hooksFile, { force: true });
					else atomicWriteSync(hooksFile, `${JSON.stringify(next, null, 2)}\n`);
				}
			} catch {}
			const dir = codexBridgeDir();
			if (existsSync(dir)) rmSync(dir, {
				recursive: true,
				force: true
			});
			return this.getPluginInfo("codex");
		}
		if (backendId === "zcode") {
			const cfgFile = zcodeCliConfigPath();
			if (existsSync(cfgFile)) try {
				const parsed = JSON.parse(readFileSync(cfgFile, "utf8"));
				if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
					const next = mergeZCodeHooksBlock(parsed, ZCODE_HOOK_MARKER, null);
					if (Object.keys(next).length === 0) rmSync(cfgFile, { force: true });
					else atomicWriteSync(cfgFile, `${JSON.stringify(next, null, 2)}\n`);
				}
			} catch {}
			const dir = zcodeBridgeDir();
			if (existsSync(dir)) rmSync(dir, {
				recursive: true,
				force: true
			});
			return this.getPluginInfo("zcode");
		}
		throw new Error(`不支持的后端插件: ${backendId}`);
	}
	configurePlugin(backendId, opts) {
		const current = this.getPluginInfo(backendId);
		if (!current) throw new Error(`不支持的后端插件: ${backendId}`);
		if (typeof opts.remoteApproval === "boolean") this.deps.setRemoteApprovalEnabled(backendId, opts.remoteApproval);
		const nextEnabled = typeof opts.enabled === "boolean" ? opts.enabled : current.enabled;
		if (backendId === "antigravity") {
			const dir = antigravityPluginDir();
			if (typeof opts.enabled === "boolean" && existsSync(join(dir, "plugin.json"))) {
				this.writeGlobalPluginEnabled(ANTIGRAVITY_PLUGIN_DIR_NAME, opts.enabled);
				this.writeGlobalSidecarEnabled(ANTIGRAVITY_SIDECAR_ID, opts.enabled);
			}
			if (existsSync(join(dir, "plugin.json"))) this.writeBridgeConfigFile(join(dir, "bridge-config.json"), "antigravity", nextEnabled);
		} else if (backendId === "opencode") {
			const cfgPath = join(opencodePluginsDir(), OPENCODE_CONFIG_FILE);
			if (existsSync(cfgPath)) this.writeBridgeConfigFile(cfgPath, "opencode", nextEnabled);
		} else if (backendId === "claude") {
			const cfgPath = join(claudeBridgeDir(), "bridge-config.json");
			if (existsSync(cfgPath)) this.writeBridgeConfigFile(cfgPath, "claude", nextEnabled);
		} else if (backendId === "codex") {
			const cfgPath = join(codexBridgeDir(), "bridge-config.json");
			if (existsSync(cfgPath)) this.writeBridgeConfigFile(cfgPath, "codex", nextEnabled);
		} else if (backendId === "zcode") {
			const cfgPath = join(zcodeBridgeDir(), "bridge-config.json");
			if (existsSync(cfgPath)) this.writeBridgeConfigFile(cfgPath, "zcode", nextEnabled);
		}
		return this.getPluginInfo(backendId);
	}
};
//#endregion
//#region src/cloud-relay.ts
/**
* 电脑端免费云通道出站长连接客户端与纯文本禁图守卫：
* - 仅在「开启外网访问 + 未配置自定义公网地址 + 开启官方免费云通道」时自动建立 WSS 出站连接；
* - 用户一旦配置了自己的公网地址（如 Cloudflare Tunnel / 自建 frp），立即断开云通道不占公共额度；
* - 转发进网关的请求携带内部标记头 `x-agentmobile-relay: free-text-only`，穿透 E2EE 内部路由统一拦截图片与二进制流量。
*/
const DEFAULT_CLOUD_RELAY_URL = "https://relay.agentmobile.top";
const FREE_RELAY_HEADER = "x-agentmobile-relay";
const FREE_RELAY_MODE = "free-text-only";
const MAX_RELAY_RESPONSE_BYTES = 512 * 1024;
const PING_INTERVAL_MS = 25e3;
const BACKOFF_MS = [
	1500,
	3e3,
	6e3,
	15e3,
	3e4
];
/** 判断 HTTP 或 E2EE 内部转发请求是否来自官方免费纯文本云通道。 */
function isFreeCloudRelayRequest(req) {
	const raw = req.headers?.[FREE_RELAY_HEADER];
	if (typeof raw === "string") return raw.trim().toLowerCase() === FREE_RELAY_MODE;
	if (Array.isArray(raw)) return raw.some((item) => item.trim().toLowerCase() === FREE_RELAY_MODE);
	return false;
}
/** 校验在免费云通道下是否允许访问指定内部接口（拒绝图片下载、远程桌面、文件上传、日志导出与网页控制台）。 */
function checkFreeRelayInnerGuard(method, pathname) {
	const p = pathname.trim();
	const m = method.trim().toUpperCase();
	if (p.startsWith("/api/attachments/") && m === "GET" || p === "/api/rd" || p.startsWith("/api/rd/") || p === "/api/web-console" || p.startsWith("/api/web-console/") || p === "/api/loopback" || p.startsWith("/api/loopback/") || /^\/api\/sessions\/[^/]+\/(?:fs\/raw|fs\/upload|export|export\/sign|stream)$/.test(p)) return {
		blocked: true,
		status: 403,
		code: "FREE_RELAY_MEDIA_BLOCKED",
		error: "免费云通道仅支持纯文本通信，暂不支持图片、文件传输、日志导出与远程桌面；同一 Wi-Fi 局域网或自建外网下可用"
	};
	return {
		blocked: false,
		status: 200,
		code: "OK",
		error: ""
	};
}
/** 校验发往免费云通道的消息体中是否携带了图片或文件附件。 */
function freeRelayMediaBlockedPayload() {
	return {
		ok: false,
		code: "FREE_RELAY_MEDIA_BLOCKED",
		error: "免费云通道仅支持纯文本消息，不支持发送图片或文件；请切回同一 Wi-Fi 或在设置中配置自建外网",
		textOnly: true
	};
}
function resolveCloudRelayOrigin(override) {
	const raw = (override ?? process.env.DSH_MOBILE_CLOUD_RELAY_URL ?? "https://relay.agentmobile.top").trim();
	if (!/^https?:\/\//i.test(raw)) return DEFAULT_CLOUD_RELAY_URL;
	try {
		const u = new URL(raw);
		if (u.protocol !== "http:" && u.protocol !== "https:") return DEFAULT_CLOUD_RELAY_URL;
		const cleanPath = u.pathname === "/" ? "" : u.pathname.replace(/\/+$/, "");
		return `${u.origin}${cleanPath}`;
	} catch {
		return DEFAULT_CLOUD_RELAY_URL;
	}
}
function toWsTunnelUrl(origin) {
	const u = new URL(origin);
	u.protocol = u.protocol === "https:" ? "wss:" : "ws:";
	u.pathname = `${u.pathname === "/" ? "" : u.pathname.replace(/\/+$/, "")}/tunnel`;
	u.search = "";
	u.hash = "";
	return u.toString();
}
function parseQuota(raw) {
	if (raw === null || typeof raw !== "object" || Array.isArray(raw)) return null;
	const o = raw;
	const num = (k, fallback = 0) => {
		const v = o[k];
		return typeof v === "number" && Number.isFinite(v) ? v : fallback;
	};
	const str = (k) => typeof o[k] === "string" ? o[k] : "";
	const dailyLimitBytes = num("dailyLimitBytes");
	const monthlyLimitBytes = num("monthlyLimitBytes");
	if (dailyLimitBytes <= 0 && monthlyLimitBytes <= 0) return null;
	return {
		textOnly: true,
		maxRequestBytes: num("maxRequestBytes", 96 * 1024),
		maxResponseBytes: num("maxResponseBytes", 512 * 1024),
		dayKey: str("dayKey"),
		monthKey: str("monthKey"),
		dailyUsedBytes: num("dailyUsedBytes"),
		dailyLimitBytes,
		monthlyUsedBytes: num("monthlyUsedBytes"),
		monthlyLimitBytes,
		dailyRequests: num("dailyRequests"),
		dailyRequestLimit: num("dailyRequestLimit", 2400),
		resetDailyAt: num("resetDailyAt"),
		resetMonthlyAt: num("resetMonthlyAt")
	};
}
var CloudRelayClient = class {
	hostId;
	secret;
	gatewayVersion;
	relayOrigin;
	dispatchHttp;
	log;
	policy = {
		allowRemote: true,
		customPublicUrl: "",
		cloudRelayEnabled: true
	};
	ws = null;
	connected = false;
	connecting = false;
	disposed = false;
	lastError = "";
	registeredUrl = "";
	quota = null;
	reconnectAttempt = 0;
	reconnectTimer = null;
	pingTimer = null;
	constructor(deps) {
		this.hostId = deps.hostId;
		this.secret = deps.secret;
		this.gatewayVersion = deps.gatewayVersion;
		this.relayOrigin = resolveCloudRelayOrigin(deps.relayOrigin);
		this.dispatchHttp = deps.dispatchHttp;
		this.log = deps.log;
	}
	deterministicPublicUrl() {
		return `${this.relayOrigin}/r/${encodeURIComponent(this.hostId)}`;
	}
	standbyReason() {
		if (typeof globalThis.WebSocket !== "function") return "unsupported_runtime";
		if (!this.policy.allowRemote) return "remote_off";
		if (this.policy.customPublicUrl.trim() !== "") return "custom_public_url";
		if (!this.policy.cloudRelayEnabled) return "disabled";
		return "";
	}
	shouldConnect() {
		return !this.disposed && this.standbyReason() === "";
	}
	/** 返回当前应向配对二维码与客户端暴露的云通道地址（仅当启用且无自建外网时返回）。 */
	activePublicUrl() {
		if (!this.shouldConnect()) return "";
		return this.registeredUrl !== "" ? this.registeredUrl : this.deterministicPublicUrl();
	}
	snapshot() {
		const reason = this.standbyReason();
		return {
			enabled: this.policy.cloudRelayEnabled,
			standbyReason: reason,
			connected: reason === "" && this.connected,
			connecting: reason === "" && this.connecting,
			relayOrigin: this.relayOrigin,
			publicUrl: reason === "" ? this.activePublicUrl() : "",
			textOnly: true,
			lastError: reason === "" ? this.lastError : "",
			quota: this.quota
		};
	}
	syncPolicy(next) {
		this.policy = {
			allowRemote: next.allowRemote,
			customPublicUrl: next.customPublicUrl.trim(),
			cloudRelayEnabled: next.cloudRelayEnabled
		};
		if (this.shouldConnect()) {
			if (this.ws === null && !this.connecting) {
				this.reconnectAttempt = 0;
				this.connectNow();
			}
		} else {
			this.disconnectInternal("policy disabled");
			this.lastError = "";
		}
	}
	dispose() {
		this.disposed = true;
		this.disconnectInternal("dispose");
	}
	clearTimers() {
		if (this.reconnectTimer !== null) {
			clearTimeout(this.reconnectTimer);
			this.reconnectTimer = null;
		}
		if (this.pingTimer !== null) {
			clearInterval(this.pingTimer);
			this.pingTimer = null;
		}
	}
	disconnectInternal(reason) {
		this.clearTimers();
		this.connected = false;
		this.connecting = false;
		const current = this.ws;
		this.ws = null;
		if (current !== null) try {
			current.close(1e3, reason);
		} catch {}
	}
	scheduleReconnect() {
		if (!this.shouldConnect() || this.reconnectTimer !== null) return;
		const baseDelay = BACKOFF_MS[Math.min(this.reconnectAttempt, BACKOFF_MS.length - 1)] ?? 3e4;
		const jitter = Math.floor(Math.random() * 600);
		this.reconnectAttempt += 1;
		this.reconnectTimer = setTimeout(() => {
			this.reconnectTimer = null;
			if (this.shouldConnect() && this.ws === null && !this.connecting) this.connectNow();
		}, baseDelay + jitter);
		this.reconnectTimer.unref?.();
	}
	connectNow() {
		if (!this.shouldConnect() || this.ws !== null || this.connecting) return;
		const wsUrl = toWsTunnelUrl(this.relayOrigin);
		this.connecting = true;
		let socket;
		try {
			socket = new WebSocket(wsUrl);
		} catch (err) {
			this.connecting = false;
			this.lastError = err instanceof Error ? err.message : String(err);
			this.log(`cloud-relay connect init error: ${this.lastError}`);
			this.scheduleReconnect();
			return;
		}
		this.ws = socket;
		socket.addEventListener("open", () => {
			if (this.ws !== socket || this.disposed) {
				try {
					socket.close();
				} catch {}
				return;
			}
			try {
				socket.send(JSON.stringify({
					type: "register",
					hostId: this.hostId,
					secret: this.secret,
					gatewayVersion: this.gatewayVersion
				}));
			} catch (err) {
				this.lastError = err instanceof Error ? err.message : String(err);
				try {
					socket.close();
				} catch {}
			}
		});
		socket.addEventListener("message", (ev) => {
			if (this.ws !== socket || this.disposed) return;
			const text = typeof ev.data === "string" ? ev.data : "";
			if (text === "") return;
			this.handleMessage(socket, text);
		});
		socket.addEventListener("error", () => {
			if (this.ws !== socket) return;
			this.lastError = "云通道连接中断，正在自动重试";
		});
		socket.addEventListener("close", (ev) => {
			if (this.ws !== socket) return;
			this.ws = null;
			this.connected = false;
			this.connecting = false;
			if (this.pingTimer !== null) {
				clearInterval(this.pingTimer);
				this.pingTimer = null;
			}
			if (this.shouldConnect()) {
				if (ev.code === 4003 || ev.code === 4013) this.lastError = ev.reason || `云通道拒绝连接 (${String(ev.code)})`;
				else if (this.lastError === "") this.lastError = "云通道已断开，正在重连";
				this.log(`cloud-relay closed code=${String(ev.code)} reason=${ev.reason || "-"}`);
				this.scheduleReconnect();
			}
		});
	}
	async handleMessage(socket, raw) {
		let msg;
		try {
			const parsed = JSON.parse(raw);
			if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) return;
			msg = parsed;
		} catch {
			return;
		}
		const type = typeof msg.type === "string" ? msg.type : "";
		if (type === "registered" && msg.ok === true) {
			this.connected = true;
			this.connecting = false;
			this.reconnectAttempt = 0;
			this.lastError = "";
			if (typeof msg.publicUrl === "string" && msg.publicUrl.trim() !== "") this.registeredUrl = msg.publicUrl.trim().replace(/\/+$/, "");
			const q = parseQuota(msg.quota);
			if (q !== null) this.quota = q;
			this.log(`cloud-relay connected url=${this.activePublicUrl()}`);
			if (this.pingTimer !== null) clearInterval(this.pingTimer);
			this.pingTimer = setInterval(() => {
				if (this.ws === socket && socket.readyState === WebSocket.OPEN) try {
					socket.send(JSON.stringify({
						type: "ping",
						ts: Date.now()
					}));
				} catch {}
			}, PING_INTERVAL_MS);
			this.pingTimer.unref?.();
			return;
		}
		if (type === "error") {
			this.lastError = typeof msg.error === "string" && msg.error.trim() !== "" ? msg.error.trim() : typeof msg.code === "string" ? msg.code : "云通道错误";
			this.log(`cloud-relay error: ${this.lastError}`);
			return;
		}
		if (type === "quota" || type === "pong") {
			const q = parseQuota(msg.quota);
			if (q !== null) this.quota = q;
			return;
		}
		if (type === "http_req") {
			const reqId = typeof msg.id === "string" ? msg.id : "";
			if (reqId === "") return;
			const resp = await this.executeTunneledHttp(msg);
			if (this.ws === socket && socket.readyState === WebSocket.OPEN) try {
				socket.send(JSON.stringify({
					type: "http_res",
					id: reqId,
					status: resp.status,
					headers: resp.headers,
					body: resp.body
				}));
			} catch {}
		}
	}
	async executeTunneledHttp(msg) {
		const method = typeof msg.method === "string" ? msg.method.trim().toUpperCase() : "GET";
		const reqPath = typeof msg.path === "string" && msg.path.startsWith("/") ? msg.path : "/";
		const clientIp = typeof msg.clientIp === "string" && msg.clientIp.trim() !== "" ? msg.clientIp.trim() : "relay";
		const bodyStr = typeof msg.body === "string" ? msg.body : "";
		const bodyBuf = bodyStr.length > 0 ? Buffer.from(bodyStr, "utf8") : Buffer.alloc(0);
		const relayUrlObj = new URL(this.relayOrigin);
		const headers = {
			host: relayUrlObj.host,
			"x-forwarded-proto": relayUrlObj.protocol === "https:" ? "https" : "http",
			"x-forwarded-host": relayUrlObj.host,
			"x-forwarded-for": clientIp,
			[FREE_RELAY_HEADER]: FREE_RELAY_MODE
		};
		if (msg.headers !== null && typeof msg.headers === "object" && !Array.isArray(msg.headers)) for (const [k, v] of Object.entries(msg.headers)) {
			const lk = k.toLowerCase();
			if (lk === "host" || lk.startsWith("x-forwarded-") || lk === "cf-connecting-ip" || lk === "x-agentmobile-relay") continue;
			if (typeof v === "string" && v.trim() !== "") headers[lk] = v;
		}
		if (bodyBuf.length > 0) {
			if (!headers["content-type"]) headers["content-type"] = "application/json; charset=utf-8";
			headers["content-length"] = String(bodyBuf.length);
		}
		const mockReq = Readable.from(bodyBuf.length > 0 ? [bodyBuf] : []);
		mockReq.method = method;
		mockReq.url = reqPath;
		mockReq.headers = headers;
		mockReq.socket = { remoteAddress: "127.0.0.1" };
		return await new Promise((resolveDone) => {
			const emitter = new EventEmitter();
			const resHeaders = /* @__PURE__ */ new Map();
			const chunks = [];
			let totalSize = 0;
			let overflowed = false;
			let statusCode = 200;
			let headersSent = false;
			let writableEnded = false;
			let destroyed = false;
			let settled = false;
			const finish = () => {
				if (settled) return;
				settled = true;
				if (overflowed) {
					resolveDone({
						status: 413,
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({
							ok: false,
							code: "FREE_RELAY_RESPONSE_TOO_LARGE",
							error: `响应体积超过免费云通道限制（${String(Math.floor(MAX_RELAY_RESPONSE_BYTES / 1024))} KB），请缩小拉取条数或切回局域网/自建外网`
						})
					});
					return;
				}
				const outHeaders = {};
				const ct = resHeaders.get("content-type");
				if (ct) outHeaders["content-type"] = ct;
				const cc = resHeaders.get("cache-control");
				if (cc) outHeaders["cache-control"] = cc;
				resolveDone({
					status: statusCode,
					headers: outHeaders,
					body: Buffer.concat(chunks, totalSize).toString("utf8")
				});
			};
			const appendChunk = (chunk) => {
				const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
				totalSize += buf.length;
				if (totalSize > MAX_RELAY_RESPONSE_BYTES) {
					overflowed = true;
					return;
				}
				chunks.push(buf);
			};
			const mockRes = Object.assign(emitter, {
				get statusCode() {
					return statusCode;
				},
				set statusCode(code) {
					statusCode = code;
				},
				get headersSent() {
					return headersSent;
				},
				get writableEnded() {
					return writableEnded;
				},
				get destroyed() {
					return destroyed;
				},
				setHeader(name, value) {
					resHeaders.set(name.toLowerCase(), Array.isArray(value) ? value.join(", ") : String(value));
				},
				getHeader(name) {
					return resHeaders.get(name.toLowerCase());
				},
				removeHeader(name) {
					resHeaders.delete(name.toLowerCase());
				},
				writeHead(code, hdrs) {
					statusCode = code;
					headersSent = true;
					if (hdrs !== void 0 && typeof hdrs === "object") for (const [k, v] of Object.entries(hdrs)) resHeaders.set(k.toLowerCase(), Array.isArray(v) ? v.join(", ") : String(v));
					return mockRes;
				},
				write(chunk) {
					headersSent = true;
					appendChunk(chunk);
					return !overflowed;
				},
				end(chunk) {
					headersSent = true;
					if (chunk !== void 0) appendChunk(chunk);
					writableEnded = true;
					emitter.emit("finish");
					emitter.emit("close");
					finish();
					return mockRes;
				},
				destroy() {
					destroyed = true;
					writableEnded = true;
					emitter.emit("close");
					finish();
					return mockRes;
				}
			});
			this.dispatchHttp(mockReq, mockRes).then(() => {
				if (!settled) finish();
			}, (err) => {
				if (!settled) {
					settled = true;
					resolveDone({
						status: 500,
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({ error: err instanceof Error ? err.message : String(err) })
					});
				}
			});
		});
	}
};
//#endregion
//#region src/transcript.ts
/**
* 会话 Zstd 事件日志解析、增量解压 + LRU 缓存（上限 16）、路径索引缓存、
* 思考链与工具调用轨迹提取、精简模式裁剪以及 AgentTeams 视图复用。
*/
const zstdDecompressSync = zlib.zstdDecompressSync;
const ZSTD_MAGIC = Buffer.from([
	40,
	181,
	47,
	253
]);
const MAX_SESSION_BYTES = 160 * 1024 * 1024;
const HISTORY_CACHE_CAP = 16;
const PATH_CACHE_CAP = 512;
const HEAD_HASH_BYTES = 4096;
const MAX_THINKING_CHARS = 4e3;
const COMPACT_THINKING_CHARS = 160;
/** `sessionId -> filePath` 映射缓存（LRU 上限 512），未命中或文件消失时才遍历磁盘目录。 */
const sessionFileCache = /* @__PURE__ */ new Map();
/** 定位某个会话的 `session.v4.jsonl.zstd`（或未来 `session.v5.jsonl.zstd`）文件。 */
function findSessionFile(id) {
	const home = dshHome();
	const hit = sessionFileCache.get(id);
	if (hit !== void 0 && hit.home === home) {
		if (existsSync(hit.file)) {
			sessionFileCache.delete(id);
			sessionFileCache.set(id, hit);
			return hit.file;
		}
		sessionFileCache.delete(id);
	}
	const root = join(home, "sessions");
	let projects;
	try {
		projects = readdirSync(root);
	} catch {
		return null;
	}
	const candidates = id.startsWith("session-") ? [id, id.slice(8)] : [id, `session-${id}`];
	const logNames = ["session.v4.jsonl.zstd", "session.v5.jsonl.zstd"];
	for (const project of projects) for (const name of candidates) for (const logName of logNames) {
		const file = join(root, project, name, logName);
		try {
			if (statSync(file).isFile()) {
				sessionFileCache.delete(id);
				sessionFileCache.set(id, {
					home,
					file
				});
				while (sessionFileCache.size > PATH_CACHE_CAP) {
					const oldest = sessionFileCache.keys().next().value;
					if (oldest === void 0) break;
					sessionFileCache.delete(oldest);
				}
				return file;
			}
		} catch {}
	}
	return null;
}
/** 读取文件区间字节。 */
function readRange(fd, offset, length) {
	if (length <= 0) return Buffer.alloc(0);
	const buf = Buffer.allocUnsafe(length);
	let readTotal = 0;
	while (readTotal < length) {
		const n = readSync(fd, buf, readTotal, length - readTotal, offset + readTotal);
		if (n <= 0) break;
		readTotal += n;
	}
	return readTotal === length ? buf : buf.subarray(0, readTotal);
}
/** 计算头部块哈希，判断日志文件是否被截断重写。 */
function hashBuffer(buf) {
	return createHash("sha256").update(buf).digest("hex").slice(0, 32);
}
/**
* 解压一段字节中的完整 Zstd 帧序列。
* 返回成功解码的事件行列表，以及已消费的精确字节偏移 `consumedBytes`：
* 若末尾帧尚未写完（半帧），`consumedBytes` 停在该半帧起始位置，留待下次增量继续读取。
*/
function decodeZstdFrames(raw) {
	if (zstdDecompressSync === void 0) throw new Error("this Node build has no zstd support");
	if (raw.length === 0) return {
		lines: [],
		consumedBytes: 0
	};
	const starts = [];
	let cursor = 0;
	while ((cursor = raw.indexOf(ZSTD_MAGIC, cursor)) !== -1) {
		starts.push(cursor);
		cursor += 4;
	}
	if (starts.length === 0) return {
		lines: [],
		consumedBytes: 0
	};
	const parts = [];
	let consumedBytes = 0;
	let index = 0;
	while (index < starts.length) {
		const from = starts[index];
		let decoded = null;
		let nextIndex = index + 1;
		while (nextIndex <= starts.length) {
			const to = nextIndex < starts.length ? starts[nextIndex] : raw.length;
			try {
				decoded = zstdDecompressSync(raw.subarray(from, to));
				break;
			} catch {
				if (nextIndex === starts.length) break;
				nextIndex += 1;
			}
		}
		if (decoded !== null) {
			parts.push(decoded);
			consumedBytes = nextIndex < starts.length ? starts[nextIndex] : raw.length;
			index = nextIndex;
		} else {
			if (index === starts.length - 1) break;
			consumedBytes = starts[index + 1];
			index += 1;
		}
	}
	if (parts.length === 0) return {
		lines: [],
		consumedBytes
	};
	return {
		lines: Buffer.concat(parts).toString("utf8").split("\n").filter((line) => line.length > 0),
		consumedBytes
	};
}
/** 提取正文文本块。 */
function textOf(content) {
	if (!Array.isArray(content)) return "";
	const out = [];
	for (const part of content) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type === "text" && typeof p.text === "string") out.push(p.text);
	}
	return out.join("").trim();
}
/** 提取 assistant 内容块中的 `reasoning` / `thinking` 思考链文本。 */
function thinkingOf(content) {
	if (!Array.isArray(content)) return "";
	const out = [];
	for (const part of content) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type === "reasoning" || p.type === "thinking") {
			const trimmed = (typeof p.text === "string" ? p.text : typeof p.thinking === "string" ? p.thinking : typeof p.reasoning === "string" ? p.reasoning : "").trim();
			if (trimmed.length > 0) out.push(trimmed);
		}
	}
	return out.join("\n\n");
}
/** 裁剪思考链文本至最多 4000 字符。 */
function capThinking(raw) {
	if (raw.length <= MAX_THINKING_CHARS) return raw;
	return `${raw.slice(0, MAX_THINKING_CHARS - 1)}⋯`;
}
/** 从工具调用参数中提炼简明单行目标摘要（绝不混入大段文件内容或结果原文）。 */
function summarizeToolArgs(name, rawArgs) {
	let parsed = rawArgs;
	if (typeof rawArgs === "string") {
		const trimmed = rawArgs.trim();
		if (trimmed === "") return "";
		try {
			parsed = JSON.parse(trimmed);
		} catch {
			return trimmed.split(/\r?\n/)[0]?.replace(/\s+/g, " ").trim().slice(0, 100) ?? "";
		}
	}
	if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) return "";
	const bag = parsed;
	const firstLine = (v, max = 100) => {
		if (typeof v !== "string") return "";
		const line = v.trim().split(/\r?\n/)[0]?.replace(/\s+/g, " ").trim() ?? "";
		return line.length > max ? `${line.slice(0, max - 1)}⋯` : line;
	};
	const lower = name.toLowerCase();
	if (lower === "pwsh" || lower === "bash" || lower === "shell" || lower.includes("terminal") || lower === "run_command") {
		const cmd = firstLine(bag.command ?? bag.cmd ?? bag.script ?? bag.CommandLine, 100);
		if (cmd !== "") return cmd;
	}
	if (lower === "grep" || lower === "glob") {
		const pat = firstLine(bag.pattern, 60);
		const scope = firstLine(bag.path ?? bag.include, 50);
		if (pat !== "") return scope !== "" ? `${pat} · ${scope}` : pat;
	}
	for (const key of [
		"file_path",
		"path",
		"filePath",
		"target_file",
		"command",
		"cmd",
		"pattern",
		"query",
		"url",
		"skill",
		"label",
		"subject",
		"objective",
		"task_id",
		"agent_id",
		"job_id",
		"to",
		"name",
		"action",
		"description",
		"prompt"
	]) {
		const val = bag[key];
		if (typeof val === "string" && val.trim() !== "") return firstLine(val, 100);
		if (typeof val === "number" || typeof val === "boolean") return `${key}=${String(val)}`;
	}
	for (const [k, v] of Object.entries(bag)) {
		if (k === "content" || k === "new_string" || k === "old_string" || k === "data") continue;
		if (typeof v === "string" && v.trim() !== "") return firstLine(v, 90);
		if (typeof v === "number" || typeof v === "boolean") return `${k}=${String(v)}`;
	}
	return "";
}
/** 提取 assistant 内容块中内嵌的 tool-call 列表。 */
function embeddedToolsOf(content) {
	if (!Array.isArray(content)) return [];
	const out = [];
	for (const part of content) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type === "tool-call" || p.type === "tool_use") {
			const id = String(p.id ?? p.callId ?? "");
			const name = String(p.name ?? "");
			if (id !== "" && name !== "") out.push({
				id,
				name,
				args: p.arguments ?? p.input
			});
		}
	}
	return out;
}
/** 提取消息中的图片附件摘要。 */
function imagesOf(content) {
	if (!Array.isArray(content)) return [];
	const out = [];
	for (const part of content) {
		if (part === null || typeof part !== "object") continue;
		const p = part;
		if (p.type !== "image") continue;
		const a = p.attachment ?? {};
		const raw = String(a.attachmentId ?? "");
		const id = raw.startsWith("sha256:") ? raw.slice(7) : raw;
		if (!/^[0-9a-f]{8,128}$/i.test(id)) continue;
		const width = Number(a.width ?? 0);
		const height = Number(a.height ?? 0);
		out.push({
			id: id.toLowerCase(),
			mediaType: String(a.mediaType ?? "image/png"),
			width: Number.isFinite(width) && width > 0 ? width : 0,
			height: Number.isFinite(height) && height > 0 ? height : 0,
			name: String(a.name ?? "")
		});
	}
	return out;
}
/** 累加单次模型调用的 Token 计数。 */
function accumulateTokens(total, data) {
	if (data === null || typeof data !== "object") return;
	const usage = data.usage ?? data;
	const num = (v) => {
		const n = Number(v ?? 0);
		return Number.isFinite(n) && n > 0 ? n : 0;
	};
	total.uncachedInputTokens += num(usage.inputTokens ?? usage.uncachedInputTokens);
	total.outputTokens += num(usage.outputTokens);
	total.cacheReadTokens += num(usage.cacheReadTokens ?? usage.cachedInputTokens);
	total.cacheWriteTokens += num(usage.cacheWriteTokens);
}
/** 将 Markdown 文本压平为单行会话预览。 */
function plainPreview(text) {
	return text.replace(/```[\s\S]*?```/g, " ").replace(/`([^`]*)`/g, "$1").replace(/!\[[^\]]*\]\([^)]*\)/g, " ").replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/^#{1,6}\s*/gm, "").replace(/^>\s?/gm, "").replace(/^\s*[-*+]\s+/gm, "").replace(/\*\*([^*]*)\*\*/g, "$1").replace(/\|/g, " ").replace(/\s+/g, " ").trim().slice(0, 90);
}
const historyCache = /* @__PURE__ */ new Map();
function createEmptyFoldEntry(size, mtimeMs, headLen, firstChunkHash) {
	return {
		size,
		mtimeMs,
		headLen,
		firstChunkHash,
		byteOffset: 0,
		messages: [],
		stats: {
			turns: 0,
			steps: 0,
			toolCalls: 0,
			tokens: {
				uncachedInputTokens: 0,
				outputTokens: 0,
				cacheReadTokens: 0,
				cacheWriteTokens: 0
			}
		},
		lastTurn: "",
		lastErr: null,
		stepAt: /* @__PURE__ */ new Map(),
		stepThinking: /* @__PURE__ */ new Map(),
		stepTools: /* @__PURE__ */ new Map(),
		turnStart: 0,
		turnIn: 0,
		turnOut: 0,
		turnReplyAt: -1,
		carryThinking: [],
		carryTools: [],
		currentStepKey: "",
		toolById: /* @__PURE__ */ new Map(),
		teamEnabled: false,
		teamSawMode: false,
		teamMembers: /* @__PURE__ */ new Map(),
		teamTasks: /* @__PURE__ */ new Map(),
		todoSteps: [],
		todoShadowSteps: [],
		windowBuckets: createEmptyContextBuckets(),
		lastContextWindow: 0,
		lastContextModel: "",
		lastPromptTokens: 0,
		skillToolCalls: /* @__PURE__ */ new Set()
	};
}
/** 注册或更新一条工具调用轨迹，并挂到所属 step 或待合并队列上。 */
function registerToolTrace(entry, stepKey, callId, name, rawArgs) {
	const existing = entry.toolById.get(callId);
	if (existing !== void 0) {
		if (existing.summary === "" && rawArgs !== void 0) existing.summary = summarizeToolArgs(name, rawArgs);
		return existing;
	}
	const trace = {
		id: callId,
		name,
		summary: summarizeToolArgs(name, rawArgs),
		status: "run"
	};
	entry.toolById.set(callId, trace);
	const msgIdx = entry.stepAt.get(stepKey);
	if (msgIdx !== void 0) {
		const row = entry.messages[msgIdx];
		if (row !== void 0) {
			if (row.tools === void 0) row.tools = [];
			row.tools.push(trace);
			return trace;
		}
	}
	const list = entry.stepTools.get(stepKey) ?? [];
	list.push(trace);
	entry.stepTools.set(stepKey, list);
	return trace;
}
/** 将未发言 step 累积的思考与工具轨迹刷入指定回复气泡。 */
function flushCarryIntoRow(entry, row, stepKey) {
	const ownThinking = entry.stepThinking.get(stepKey) ?? "";
	const allThinking = [...entry.carryThinking, ...ownThinking !== "" ? [ownThinking] : []].join("\n\n").trim();
	entry.carryThinking = [];
	if (allThinking !== "") row.thinking = capThinking(allThinking);
	const ownTools = entry.stepTools.get(stepKey) ?? [];
	const mergedTools = [];
	const seen = /* @__PURE__ */ new Set();
	for (const t of [
		...entry.carryTools,
		...row.tools ?? [],
		...ownTools
	]) if (!seen.has(t.id)) {
		seen.add(t.id);
		mergedTools.push(t);
	}
	entry.carryTools = [];
	entry.stepTools.delete(stepKey);
	if (mergedTools.length > 0) row.tools = mergedTools;
}
/** 把上一个无文本 step 的思考与工具移入本轮 carry 池，等待本轮下一条有文本的回复承接。 */
function stashSilentStep(entry, stepKey) {
	if (stepKey === "" || entry.stepAt.has(stepKey)) return;
	const t = entry.stepThinking.get(stepKey);
	if (t !== void 0 && t !== "") {
		entry.carryThinking.push(t);
		entry.stepThinking.delete(stepKey);
	}
	const tools = entry.stepTools.get(stepKey);
	if (tools !== void 0 && tools.length > 0) {
		for (const item of tools) if (!entry.carryTools.some((x) => x.id === item.id)) entry.carryTools.push(item);
		entry.stepTools.delete(stepKey);
	}
}
/** 向增量状态喂入单行事件 JSON。 */
function foldEventLine(entry, line) {
	let event;
	try {
		event = JSON.parse(line);
	} catch {
		return;
	}
	foldEventObject(entry, event);
}
/** 向增量状态喂入已反序列化的单条事件对象（同时用于 JSONL 与 DSH 0.3.0 `ctl.events`）。 */
function foldEventObject(entry, event) {
	if (event === null || typeof event !== "object") return;
	const ev = event;
	const type = String(ev.type ?? "");
	if (type === "request/context") {
		const cw = Number(ev.data?.contextWindow ?? 0);
		if (Number.isFinite(cw) && cw > 0) entry.lastContextWindow = Math.round(cw);
		if (typeof ev.data?.model === "string" && ev.data.model.trim() !== "") entry.lastContextModel = ev.data.model.trim();
		return;
	}
	if (type === "compaction/summary") {
		entry.windowBuckets = createEmptyContextBuckets();
		entry.skillToolCalls.clear();
		const summaryText = textOf(ev.data?.summary ?? ev.data?.content);
		if (summaryText !== "") entry.windowBuckets.compaction += estimateTextTokens(summaryText);
		return;
	}
	if (type === "system/message" || type === "developer/message") {
		const sysText = textOf(ev.data?.content ?? ev.data?.message?.content);
		if (sysText !== "") entry.windowBuckets.system += estimateTextTokens(sysText);
		return;
	}
	if (type === "team/message/delivered" || type === "agent/inbox/spliced") {
		const subText = textOf(ev.data?.content ?? ev.data?.message?.content ?? ev.data?.text);
		if (subText !== "") entry.windowBuckets.subagent += estimateTextTokens(subText);
		return;
	}
	if (type === "todo/write") {
		const rawTodos = ev.data?.todos ?? ev.data?.steps ?? ev.data?.items;
		if (Array.isArray(rawTodos)) {
			const parsed = parseTaskStepArray(rawTodos);
			entry.todoSteps = parsed;
			entry.todoShadowSteps = cloneTaskSteps(parsed);
		}
		return;
	}
	if (type === "team/mode") {
		entry.teamSawMode = true;
		entry.teamEnabled = ev.data?.enabled === true;
		return;
	}
	if (type === "team/member") {
		const member = ev.data?.member;
		if (member !== null && typeof member === "object") {
			const id = String(member.id ?? "");
			entry.teamMembers.set(id, {
				id,
				name: String(member.name ?? ""),
				description: String(member.description ?? ""),
				phase: String(member.phase ?? ""),
				error: String(member.error ?? "")
			});
		}
		return;
	}
	if (type === "team/task") {
		const task = ev.data?.task;
		if (task !== null && typeof task === "object") {
			const id = String(task.id ?? "");
			const seen = entry.teamTasks.get(id);
			const revision = Number(task.revision ?? 0);
			if (seen === void 0 || Number(seen.revision ?? -1) <= revision) entry.teamTasks.set(id, {
				id,
				revision,
				subject: String(task.subject ?? ""),
				description: String(task.description ?? ""),
				status: String(task.status ?? "pending"),
				ownerName: String(task.ownerName ?? ""),
				ownerId: String(task.ownerId ?? "")
			});
		}
		return;
	}
	if (type === "turn/start") {
		stashSilentStep(entry, entry.currentStepKey);
		entry.stats.turns += 1;
		entry.turnStart = Number(ev.time ?? 0);
		entry.turnIn = 0;
		entry.turnOut = 0;
		entry.turnReplyAt = -1;
		entry.carryThinking = [];
		entry.carryTools = [];
		entry.currentStepKey = "";
		entry.toolById.clear();
		return;
	}
	if (type === "step/start") {
		stashSilentStep(entry, entry.currentStepKey);
		entry.stats.steps += 1;
		entry.currentStepKey = `${String(ev.data?.turn ?? "")}:${String(ev.data?.step ?? "")}`;
		return;
	}
	if (type === "turn/end") {
		stashSilentStep(entry, entry.currentStepKey);
		entry.currentStepKey = "";
		entry.lastTurn = String(ev.data?.reason?.kind ?? "");
		const rawErr = ev.data?.reason?.error;
		let errCode = "";
		let errText = "";
		if (rawErr !== null && typeof rawErr === "object") {
			errCode = String(rawErr.code ?? "");
			errText = String(rawErr.message ?? "");
		} else if (typeof rawErr === "string") errText = rawErr;
		if (errText !== "") entry.lastErr = {
			code: errCode,
			text: errText,
			time: Number(ev.time ?? 0)
		};
		else entry.lastErr = null;
		if (entry.lastTurn === "cancelled" || entry.lastTurn === "interrupted" || entry.lastTurn === "aborted") entry.todoSteps = [];
		else {
			const cleanEnd = errText === "" && entry.lastTurn !== "error";
			entry.todoSteps = settleTasksOnTurnEnd(entry.todoSteps, cleanEnd);
			entry.todoShadowSteps = cloneTaskSteps(entry.todoSteps);
		}
		const row = entry.turnReplyAt >= 0 ? entry.messages[entry.turnReplyAt] : void 0;
		if (row !== void 0) {
			if (entry.carryThinking.length > 0) {
				row.thinking = capThinking([row.thinking ?? "", ...entry.carryThinking].filter(Boolean).join("\n\n"));
				entry.carryThinking = [];
			}
			if (entry.carryTools.length > 0) {
				const existing = row.tools ?? [];
				const seen = new Set(existing.map((t) => t.id));
				for (const t of entry.carryTools) if (!seen.has(t.id)) {
					seen.add(t.id);
					existing.push(t);
				}
				row.tools = existing;
				entry.carryTools = [];
			}
			const endAt = Number(ev.time ?? 0);
			row.turn = {
				status: entry.lastTurn,
				ms: endAt > entry.turnStart && entry.turnStart > 0 ? endAt - entry.turnStart : 0,
				tokensIn: entry.turnIn,
				tokensOut: entry.turnOut,
				atSeq: Number(ev.seq ?? 0),
				finishedAt: endAt > 0 ? endAt : Date.now()
			};
			if (errText !== "") {
				row.turn.errCode = errCode;
				row.turn.errText = errText;
			}
		}
		return;
	}
	if (type === "tool/call") {
		entry.stats.toolCalls += 1;
		const callId = String(ev.data?.callId ?? ev.data?.id ?? "");
		const name = String(ev.data?.name ?? "");
		const rawArgs = ev.data?.arguments ?? ev.data?.args ?? ev.data?.input;
		const stepKey = `${String(ev.data?.turn ?? "")}:${String(ev.data?.step ?? "")}`;
		if (callId !== "" && name !== "") registerToolTrace(entry, stepKey, callId, name, rawArgs);
		const argStr = typeof rawArgs === "string" ? rawArgs : rawArgs !== void 0 ? JSON.stringify(rawArgs) : "";
		if (argStr !== "") entry.windowBuckets.tool_call += estimateTextTokens(argStr) + 12;
		if (callId !== "" && (name === "skill" || /skill\.md/i.test(argStr))) entry.skillToolCalls.add(callId);
		if (name !== "") {
			const mut = applyTaskToolCall(entry.todoSteps.length > 0 ? entry.todoSteps : entry.todoShadowSteps, name, rawArgs);
			if (mut.changed) {
				entry.todoSteps = mut.tasks;
				entry.todoShadowSteps = cloneTaskSteps(mut.tasks);
			}
		}
		return;
	}
	if (type === "tool/result") {
		const msg = ev.data?.message;
		const parts = Array.isArray(msg?.content) ? msg.content : [];
		const callId = String(ev.data?.callId ?? ev.data?.toolCallId ?? msg?.source?.callId ?? parts[0]?.toolCallId ?? "");
		const resultText = textOf(msg?.content ?? ev.data?.content);
		if (resultText !== "") {
			const tok = estimateTextTokens(resultText);
			if (callId !== "" && entry.skillToolCalls.has(callId)) entry.windowBuckets.skill += tok;
			else entry.windowBuckets.tool_result += tok;
		}
		if (callId !== "") {
			const trace = entry.toolById.get(callId);
			if (trace !== void 0) trace.status = ev.data?.isError === true || parts.some((p) => p?.isError === true) ? "err" : "ok";
		}
		return;
	}
	if (type === "assistant/attempt") {
		accumulateTokens(entry.stats.tokens, ev.data);
		const u = ev.data?.usage ?? ev.data;
		if (u && typeof u === "object") {
			const freshIn = Number(u.inputTokens ?? u.uncachedInputTokens ?? 0) || 0;
			const cachedIn = Number(u.cacheReadTokens ?? u.cachedInputTokens ?? 0) || 0;
			const cacheWrite = Number(u.cacheWriteTokens ?? 0) || 0;
			const promptTotal = freshIn + cachedIn + cacheWrite;
			if (promptTotal > 0) entry.lastPromptTokens = promptTotal;
		}
		return;
	}
	if (type === "user/message") {
		const source = ev.data?.source;
		if (source !== void 0 && source !== null && String(source.kind ?? "user") !== "user") return;
		const text = textOf(ev.data?.content);
		if (text.length === 0) return;
		if (text.startsWith("<system-reminder>")) {
			entry.windowBuckets.system += estimateTextTokens(text);
			return;
		}
		if (entry.todoSteps.length > 0) {
			if (shouldResetTasksOnNewUserTurn(entry.todoSteps)) entry.todoShadowSteps = [];
			entry.todoSteps = [];
		}
		if (entry.teamTasks.size > 0) {
			let hasActiveTeamTask = false;
			for (const t of entry.teamTasks.values()) {
				if (t.status === "deleted") continue;
				if (normalizeTaskStatus(t.status) === "in_progress") {
					hasActiveTeamTask = true;
					break;
				}
			}
			if (!hasActiveTeamTask) entry.teamTasks.clear();
		}
		const images = imagesOf(ev.data?.content);
		entry.windowBuckets.user += estimateTextTokens(text) + images.length * 258;
		const row = {
			role: "user",
			text,
			time: Number(ev.time ?? 0),
			seq: Number(ev.seq ?? 0)
		};
		if (images.length > 0) row.images = images;
		entry.messages.push(row);
		return;
	}
	if (type === "assistant/message") {
		const content = ev.data?.message?.content;
		const text = textOf(content);
		const thinking = thinkingOf(content);
		const embedded = embeddedToolsOf(content);
		const stepKey = `${String(ev.data?.turn ?? "")}:${String(ev.data?.step ?? "")}`;
		if (entry.currentStepKey !== "" && entry.currentStepKey !== stepKey) stashSilentStep(entry, entry.currentStepKey);
		entry.currentStepKey = stepKey;
		const usage = ev.data?.usage;
		if (usage !== null && typeof usage === "object") {
			const freshIn = Number(usage.inputTokens ?? 0) || 0;
			const cachedIn = Number(usage.cacheReadTokens ?? usage.cachedInputTokens ?? 0) || 0;
			const cacheWrite = Number(usage.cacheWriteTokens ?? 0) || 0;
			entry.turnIn = freshIn + cachedIn;
			entry.turnOut += Number(usage.outputTokens ?? 0) || 0;
			if (freshIn + cachedIn + cacheWrite > 0) entry.lastPromptTokens = freshIn + cachedIn + cacheWrite;
		}
		if (text !== "") entry.windowBuckets.assistant += estimateTextTokens(text);
		if (thinking !== "") entry.windowBuckets.assistant += estimateTextTokens(thinking);
		if (thinking !== "") entry.stepThinking.set(stepKey, thinking);
		for (const tool of embedded) registerToolTrace(entry, stepKey, tool.id, tool.name, tool.args);
		if (text.length === 0) return;
		const prevIdx = entry.stepAt.get(stepKey);
		const prevRow = prevIdx !== void 0 ? entry.messages[prevIdx] : void 0;
		const row = {
			role: "assistant",
			text,
			time: Number(ev.time ?? 0),
			seq: Number(ev.seq ?? 0)
		};
		if (prevRow?.thinking !== void 0) row.thinking = prevRow.thinking;
		if (prevRow?.tools !== void 0) row.tools = prevRow.tools;
		flushCarryIntoRow(entry, row, stepKey);
		if (thinking !== "" && row.thinking === void 0) row.thinking = capThinking(thinking);
		if (prevIdx !== void 0) {
			entry.messages[prevIdx] = row;
			entry.turnReplyAt = prevIdx;
		} else {
			const idx = entry.messages.length;
			entry.stepAt.set(stepKey, idx);
			entry.turnReplyAt = idx;
			entry.messages.push(row);
		}
	}
}
/** 维护 `historyCache` 的 LRU 顺序并裁剪到最多 16 个会话。 */
function touchHistoryCache(file, entry) {
	historyCache.delete(file);
	historyCache.set(file, entry);
	while (historyCache.size > HISTORY_CACHE_CAP) {
		const oldest = historyCache.keys().next().value;
		if (oldest === void 0) break;
		historyCache.delete(oldest);
	}
}
/**
* 确保指定会话日志文件在 `historyCache` 中已解码到最新字节：
* - 文件未变：直接命中返回；
* - 文件追加增长且头部块哈希未变：仅读取 `[cached.byteOffset, stat.size)` 增量解压合并；
* - 首次读取、文件缩小或头部重写：全量读取重算。
*/
function ensureDecoded(file) {
	if (zstdDecompressSync === void 0) throw new Error("this Node build has no zstd support");
	const st = statSync(file);
	if (st.size > MAX_SESSION_BYTES) throw new Error(`session log is ${String(st.size)} bytes, over the safety cap`);
	const cached = historyCache.get(file);
	if (cached !== void 0 && cached.size === st.size && cached.mtimeMs === st.mtimeMs) {
		touchHistoryCache(file, cached);
		return cached;
	}
	let fd;
	try {
		fd = openSync(file, "r");
		if (cached !== void 0 && st.size >= cached.byteOffset && cached.headLen > 0 && st.size >= cached.headLen) {
			if (hashBuffer(readRange(fd, 0, cached.headLen)) === cached.firstChunkHash) {
				if (st.size === cached.byteOffset) {
					cached.size = st.size;
					cached.mtimeMs = st.mtimeMs;
					touchHistoryCache(file, cached);
					return cached;
				}
				const { lines, consumedBytes } = decodeZstdFrames(readRange(fd, cached.byteOffset, st.size - cached.byteOffset));
				for (const line of lines) foldEventLine(cached, line);
				cached.byteOffset += consumedBytes;
				cached.size = st.size;
				cached.mtimeMs = st.mtimeMs;
				touchHistoryCache(file, cached);
				return cached;
			}
		}
		const raw = readRange(fd, 0, st.size);
		const headLen = Math.min(raw.length, HEAD_HASH_BYTES);
		const firstChunkHash = headLen > 0 ? hashBuffer(raw.subarray(0, headLen)) : "";
		const entry = createEmptyFoldEntry(st.size, st.mtimeMs, headLen, firstChunkHash);
		const { lines, consumedBytes } = decodeZstdFrames(raw);
		for (const line of lines) foldEventLine(entry, line);
		entry.byteOffset = consumedBytes;
		touchHistoryCache(file, entry);
		return entry;
	} finally {
		if (fd !== void 0) try {
			closeSync(fd);
		} catch {}
	}
}
/** 从折叠状态组装统一的任务/步骤列表：优先返回原生 todoSteps，否则回退映射 AgentTeams 任务。 */
function resolveSessionTasks(entry) {
	if (entry.todoSteps.length > 0) return cloneTaskSteps(entry.todoSteps);
	if (entry.teamTasks.size === 0) return [];
	return Array.from(entry.teamTasks.values()).filter((task) => task.status !== "deleted").sort((a, b) => {
		const rank = (s) => s === "in_progress" ? 0 : s === "pending" ? 1 : s === "completed" ? 2 : 3;
		const delta = rank(a.status) - rank(b.status);
		return delta !== 0 ? delta : String(a.subject ?? "").localeCompare(String(b.subject ?? ""));
	}).map((task, idx) => {
		const title = String(task.subject ?? "").replace(/\s+/g, " ").trim().slice(0, 220);
		if (!title) return null;
		const id = String(task.id ?? "") || `team-${String(idx + 1)}`;
		const status = normalizeTaskStatus(task.status);
		const owner = String(task.ownerName ?? "").trim();
		const descLine = String(task.description ?? "").split(/\r?\n/)[0]?.trim() ?? "";
		const detail = owner ? `负责: ${owner}` : descLine && descLine !== title ? descLine.slice(0, 140) : void 0;
		const step = {
			id,
			title,
			status
		};
		if (detail) step.detail = detail;
		return step;
	}).filter((x) => x !== null);
}
function buildHistoryResult(entry) {
	const fallbackCtx = buildContextUsage(entry.lastPromptTokens, entry.lastContextModel, entry.windowBuckets, entry.lastContextWindow);
	return {
		messages: entry.messages,
		stats: entry.stats,
		lastTurn: entry.lastTurn,
		lastErr: entry.lastErr,
		byteOffset: entry.byteOffset,
		tasks: resolveSessionTasks(entry),
		context: fallbackCtx,
		contextBuckets: entry.windowBuckets,
		contextModel: entry.lastContextModel,
		contextWindow: entry.lastContextWindow
	};
}
function buildTeamSnapshot(entry) {
	const taskRows = Array.from(entry.teamTasks.values()).filter((task) => task.status !== "deleted").sort((a, b) => {
		const rank = (s) => s === "in_progress" ? 0 : s === "pending" ? 1 : s === "completed" ? 2 : 3;
		const delta = rank(a.status) - rank(b.status);
		return delta !== 0 ? delta : String(a.subject).localeCompare(String(b.subject));
	});
	return {
		enabled: entry.teamEnabled,
		sawMode: entry.teamSawMode,
		members: Array.from(entry.teamMembers.values()),
		tasks: taskRows
	};
}
/** 从 DSH `SessionEventsPage.records` 条目中解包真实事件对象。 */
function unwrapEventRecord(raw) {
	if (raw === null || typeof raw !== "object") return null;
	const rec = raw;
	if (rec.event !== null && typeof rec.event === "object") return rec.event;
	if (typeof rec.type === "string") return rec;
	return null;
}
function foldRawRecords(rawRecords) {
	const entry = createEmptyFoldEntry(0, 0, 0, "");
	const events = [];
	for (let idx = 0; idx < rawRecords.length; idx += 1) {
		const ev = unwrapEventRecord(rawRecords[idx]);
		if (ev === null) continue;
		const rawSeq = Number(ev.seq);
		const seq = Number.isFinite(rawSeq) ? rawSeq : idx;
		events.push({
			seq,
			idx,
			ev
		});
	}
	events.sort((a, b) => a.seq !== b.seq ? a.seq - b.seq : a.idx - b.idx);
	let maxSeq = 0;
	for (const item of events) {
		if (item.seq > maxSeq) maxSeq = item.seq;
		foldEventObject(entry, item.ev);
	}
	entry.byteOffset = maxSeq * 1024 + events.length;
	return entry;
}
/** 读取会话完整消息轨迹与统计（自动走增量 Zstd 缓存）。 */
function historyOf(file) {
	return buildHistoryResult(ensureDecoded(file));
}
/** 直接折叠来自 DSH `sessionController.events()` 的事件列表（适配 SQLite 持久化或无 zstd 环境）。 */
function historyOfEvents(rawRecords) {
	return buildHistoryResult(foldRawRecords(rawRecords));
}
/** 复用 `historyCache` 增量解压结果构造 AgentTeams 团队状态快照。 */
function teamOf(file) {
	return buildTeamSnapshot(ensureDecoded(file));
}
/** 直接从事件记录列表构造 AgentTeams 团队状态快照（适配 SQLite 持久化）。 */
function teamOfEvents(rawRecords) {
	return buildTeamSnapshot(foldRawRecords(rawRecords));
}
/** 将事件记录列表序列化为标准 JSONL（供 SQLite 持久化下的 ZIP 导出使用）。 */
function rawEventsJsonl(rawRecords) {
	const lines = [];
	for (const raw of rawRecords) {
		const ev = unwrapEventRecord(raw);
		if (ev !== null) lines.push(JSON.stringify(ev));
	}
	return lines.length > 0 ? `${lines.join("\n")}\n` : "";
}
/** 折叠单条历史消息中的超长 Markdown 代码块（保持围栏闭合）。 */
function foldLongCodeBlocks(text) {
	return text.replace(/```([^\n`]*)\n([\s\S]*?)```/g, (full, lang, body) => {
		const lines = body.split("\n");
		if (lines.length <= 8 && body.length <= 360) return full;
		const head = lines.slice(0, 4).join("\n");
		const omitted = Math.max(1, lines.length - 4);
		return `\`\`\`${lang}\n${head}\n⋯ (已折叠 ${String(omitted)} 行代码)\n\`\`\``;
	});
}
/**
* R4 会话精简模式（`?compact=1`）：
* 对早于最后 6 条的历史消息裁剪 `thinking`（最多 160 字）并折叠超长代码块，不改动缓存原对象。
*/
function applyCompactMode(all, page) {
	const keepFullFromSeq = all.length > 6 ? all[all.length - 6]?.seq ?? 0 : 0;
	return page.map((msg) => {
		if (msg.seq >= keepFullFromSeq) return msg;
		const nextText = msg.text.includes("```") ? foldLongCodeBlocks(msg.text) : msg.text;
		const nextThinking = msg.thinking !== void 0 && msg.thinking.length > COMPACT_THINKING_CHARS ? `${msg.thinking.slice(0, COMPACT_THINKING_CHARS - 1)}⋯` : msg.thinking;
		if (nextText === msg.text && nextThinking === msg.thinking) return msg;
		const copy = {
			...msg,
			text: nextText
		};
		if (nextThinking !== void 0) copy.thinking = nextThinking;
		return copy;
	});
}
/** 读取日志尾部 96 KB 窗口提取最后一条消息单行预览（无需全量解压）。 */
function previewOf(file) {
	const cached = historyCache.get(file);
	if (cached !== void 0 && cached.messages.length > 0) {
		const last = cached.messages[cached.messages.length - 1];
		return {
			preview: plainPreview(last?.text ?? ""),
			count: cached.messages.length
		};
	}
	if (zstdDecompressSync === void 0) return {
		preview: "",
		count: 0
	};
	let size = 0;
	try {
		size = statSync(file).size;
	} catch {
		return {
			preview: "",
			count: 0
		};
	}
	const window = Math.min(size, 96 * 1024);
	if (window < 16) return {
		preview: "",
		count: 0
	};
	let fd;
	let buf;
	try {
		fd = openSync(file, "r");
		buf = readRange(fd, size - window, window);
	} catch {
		return {
			preview: "",
			count: 0
		};
	} finally {
		if (fd !== void 0) try {
			closeSync(fd);
		} catch {}
	}
	const starts = [];
	let cursor = 0;
	while ((cursor = buf.indexOf(ZSTD_MAGIC, cursor)) !== -1) {
		starts.push(cursor);
		cursor += 4;
	}
	const startIdx = size > window ? 1 : 0;
	if (starts.length <= startIdx) return {
		preview: "",
		count: 0
	};
	const texts = [];
	let count = 0;
	for (let index = startIdx; index < starts.length; index += 1) {
		const from = starts[index];
		const to = index + 1 < starts.length ? starts[index + 1] : buf.length;
		let decoded = "";
		try {
			decoded = zstdDecompressSync(buf.subarray(from, to)).toString("utf8");
		} catch {
			continue;
		}
		for (const raw of decoded.split("\n")) {
			if (raw.length === 0) continue;
			let ev;
			try {
				ev = JSON.parse(raw);
			} catch {
				continue;
			}
			const kind = String(ev.type ?? "");
			if (kind !== "user/message" && kind !== "assistant/message") continue;
			count += 1;
			const text = textOf(kind === "user/message" ? ev.data?.content : ev.data?.message?.content);
			if (text === "" || text.startsWith("<system-reminder>")) continue;
			texts.push(text);
		}
	}
	return {
		preview: plainPreview(texts.length > 0 ? texts[texts.length - 1] : ""),
		count
	};
}
/** 读取完整会话日志的原始 JSONL 文本（用于 ZIP 导出）。 */
function rawSessionJsonl(file) {
	if (zstdDecompressSync === void 0) throw new Error("this Node build has no zstd support");
	const st = statSync(file);
	if (st.size > MAX_SESSION_BYTES) throw new Error(`session log is ${String(st.size)} bytes, over the safety cap`);
	let fd;
	try {
		fd = openSync(file, "r");
		const { lines } = decodeZstdFrames(readRange(fd, 0, st.size));
		return lines.length > 0 ? `${lines.join("\n")}\n` : "";
	} finally {
		if (fd !== void 0) try {
			closeSync(fd);
		} catch {}
	}
}
//#endregion
//#region src/notify-monitor.ts
const DEFAULT_PUSH_RELAY = "https://feedback.juo.de5.net";
const POLL_MS = 3500;
const MAX_DEDUPE = 512;
const MAX_TRACKED = 1024;
/** 计算与客户端 `Notifier.noteId` 一致的单会话稳定通知 ID。 */
function notifyIdOf(sessionId) {
	if (sessionId === "") return 1e3;
	let h = 0;
	for (let i = 0; i < sessionId.length; i++) h = (h * 31 + sessionId.charCodeAt(i)) % 1e5;
	return 1e3 + h;
}
function sanitizeRelayUrl(raw) {
	const s = (raw ?? "").trim();
	if (s === "") return DEFAULT_PUSH_RELAY;
	try {
		const u = new URL(s);
		if (u.protocol !== "https:" && u.protocol !== "http:") return DEFAULT_PUSH_RELAY;
		return u.toString().replace(/\/+$/, "");
	} catch {
		return DEFAULT_PUSH_RELAY;
	}
}
var NotifyMonitor = class {
	deps;
	tracked = /* @__PURE__ */ new Map();
	dedupe = /* @__PURE__ */ new Map();
	lastPushBySession = /* @__PURE__ */ new Map();
	lastNotifiedTurnKeyBySession = /* @__PURE__ */ new Map();
	gatewayStartedAt = Date.now();
	baselined = false;
	polling = false;
	timer = null;
	initTimer = null;
	presence = {
		online: false,
		activeSessionId: "",
		updatedAt: 0
	};
	constructor(deps) {
		this.deps = deps;
	}
	start() {
		this.deps.backendRegistry.setNotifyListener((ev) => this.onExternalEvent(ev));
		this.initTimer = setTimeout(() => {
			this.initTimer = null;
			this.pollOnce(true);
		}, 1500);
		this.timer = setInterval(() => {
			this.pollOnce(false);
		}, POLL_MS);
	}
	dispose() {
		if (this.initTimer !== null) {
			clearTimeout(this.initTimer);
			this.initTimer = null;
		}
		if (this.timer !== null) {
			clearInterval(this.timer);
			this.timer = null;
		}
		this.deps.backendRegistry.setNotifyListener(null);
		this.tracked.clear();
		this.dedupe.clear();
		this.lastPushBySession.clear();
		this.lastNotifiedTurnKeyBySession.clear();
	}
	updatePresence(online, activeSessionId) {
		this.presence = {
			online,
			activeSessionId: online ? activeSessionId.trim() : "",
			updatedAt: online ? Date.now() : 0
		};
	}
	hasAnyRunning() {
		for (const s of this.tracked.values()) if (s.running) return true;
		return false;
	}
	setTracked(id, entry) {
		this.tracked.delete(id);
		this.tracked.set(id, entry);
		while (this.tracked.size > MAX_TRACKED) {
			const oldest = this.tracked.keys().next().value;
			if (oldest === void 0) break;
			this.tracked.delete(oldest);
		}
	}
	markDedupe(key) {
		const now = Date.now();
		const prev = this.dedupe.get(key);
		if (prev !== void 0 && now - prev < 6e4) return false;
		this.dedupe.delete(key);
		this.dedupe.set(key, now);
		while (this.dedupe.size > MAX_DEDUPE) {
			const oldest = this.dedupe.keys().next().value;
			if (oldest === void 0) break;
			this.dedupe.delete(oldest);
		}
		return true;
	}
	inspectTurnFromHistory(hist) {
		const tail = hist.messages.length > 0 ? hist.messages[hist.messages.length - 1] : void 0;
		if (!tail || tail.role !== "assistant") return {
			turnKey: "",
			status: "",
			finishedAt: 0,
			structuralOk: false
		};
		if (tail.tools && tail.tools.some((t) => t.status === "run")) return {
			turnKey: "",
			status: "",
			finishedAt: 0,
			structuralOk: false
		};
		const status = hist.lastTurn || tail.turn?.status || "";
		if (!(status === "error" || status === "interrupted") && tail.text.trim() === "") return {
			turnKey: "",
			status: "",
			finishedAt: 0,
			structuralOk: false
		};
		const finishedAt = tail.turn?.finishedAt || tail.time || 0;
		const seq = tail.seq ?? 0;
		if (status === "" && seq === 0) return {
			turnKey: "",
			status: "",
			finishedAt: 0,
			structuralOk: false
		};
		return {
			turnKey: `${status || "done"}:${String(seq)}:${String(finishedAt)}`,
			status: status || "completed",
			finishedAt,
			structuralOk: true
		};
	}
	inspectDshTurn(sessionId) {
		const file = findSessionFile(sessionId);
		if (file === null) return null;
		try {
			return this.inspectTurnFromHistory(historyOf(file));
		} catch {
			return null;
		}
	}
	/** 无磁盘 JSONL 文件（如 DSH 0.3.0 启用 SQLite 持久化）时，通过 `ctl.events` 异步检查末尾回合状态。 */
	async inspectDshTurnViaController(sessionId, title, allowDispatch, stoppedRunning) {
		const ctl = this.deps.controller();
		const fetchFn = ctl && typeof ctl.events === "function" ? (req, signal) => ctl.events(req, signal) : ctl && typeof ctl.page === "function" ? (req, signal) => ctl.page(req, signal) : null;
		if (fetchFn === null) return;
		try {
			const page = await Promise.resolve(fetchFn({
				address: {
					kind: "session",
					sessionId
				},
				maxMessages: 6
			}, AbortSignal.timeout(5e3)));
			const records = Array.isArray(page?.records) ? page.records : [];
			if (records.length === 0) return;
			const info = this.inspectTurnFromHistory(historyOfEvents(records));
			if (!info.structuralOk) return;
			const tracked = this.tracked.get(sessionId);
			const prevTurnId = tracked?.lastTurnId ?? "";
			if ((stoppedRunning || info.finishedAt >= this.gatewayStartedAt) && info.turnKey !== prevTurnId && this.lastNotifiedTurnKeyBySession.get(sessionId) !== info.turnKey) {
				this.lastNotifiedTurnKeyBySession.set(sessionId, info.turnKey);
				if (tracked !== void 0) this.setTracked(sessionId, {
					...tracked,
					lastTurnId: info.turnKey,
					lastTurnStatus: info.status,
					lastDoneAt: Date.now()
				});
				if (allowDispatch) this.dispatchPush("done", sessionId, title, info.turnKey, info.status);
			} else if (prevTurnId === "" && tracked !== void 0) this.setTracked(sessionId, {
				...tracked,
				lastTurnId: info.turnKey,
				lastTurnStatus: info.status
			});
		} catch {}
	}
	observeRows(rows, allowDispatch) {
		if (!this.baselined) {
			this.baselined = true;
			for (const row of rows) this.setTracked(row.id, {
				running: row.running === true,
				asking: row.asking === true,
				updatedAt: row.updatedAt,
				title: row.title,
				lastTurnId: row.lastTurnId ?? "",
				lastTurnStatus: row.lastTurnStatus ?? "",
				lastDoneAt: row.lastDoneAt ?? 0
			});
			return;
		}
		for (const row of rows) {
			const prev = this.tracked.get(row.id);
			const isExternal = row.backend !== void 0 && row.backend !== "" && row.backend !== "dsh";
			const nowRunning = row.running === true;
			const nowAsking = row.asking === true;
			let lastTurnId = prev?.lastTurnId ?? "";
			let lastTurnStatus = prev?.lastTurnStatus ?? "";
			let lastDoneAt = prev?.lastDoneAt ?? 0;
			if (!isExternal) {
				const stoppedRunning = prev !== void 0 && prev.running && !nowRunning;
				const fastTurnUpdated = prev !== void 0 && !prev.running && !nowRunning && row.updatedAt > prev.updatedAt;
				if (stoppedRunning || fastTurnUpdated) {
					const info = this.inspectDshTurn(row.id);
					if (info === null) this.inspectDshTurnViaController(row.id, row.title, allowDispatch, stoppedRunning);
					else if (info.structuralOk) {
						if ((stoppedRunning || info.finishedAt >= this.gatewayStartedAt) && info.turnKey !== lastTurnId && this.lastNotifiedTurnKeyBySession.get(row.id) !== info.turnKey) {
							lastTurnId = info.turnKey;
							lastTurnStatus = info.status;
							lastDoneAt = Date.now();
							this.lastNotifiedTurnKeyBySession.set(row.id, info.turnKey);
							if (allowDispatch) this.dispatchPush("done", row.id, row.title, info.turnKey, info.status);
						} else if (lastTurnId === "") {
							lastTurnId = info.turnKey;
							lastTurnStatus = info.status;
						}
					}
				}
			} else if (prev !== void 0 && prev.running && !nowRunning) {
				const st = row.lastTurnStatus && row.lastTurnStatus.trim() !== "" ? row.lastTurnStatus.trim() : "completed";
				lastTurnStatus = st;
				lastDoneAt = Date.now();
				lastTurnId = `ext:${st}:${String(Math.floor(Date.now() / 2e4))}`;
			} else if (!nowRunning && row.lastTurnStatus && row.lastTurnStatus.trim() !== "" && lastTurnStatus === "") lastTurnStatus = row.lastTurnStatus.trim();
			if (nowAsking && !prev?.asking) {
				if (allowDispatch) this.dispatchPush("asking", row.id, row.title, `ask:${String(Math.floor(Date.now() / 15e3))}`);
			}
			this.setTracked(row.id, {
				running: nowRunning,
				asking: nowAsking,
				updatedAt: row.updatedAt,
				title: row.title,
				lastTurnId,
				lastTurnStatus,
				lastDoneAt
			});
		}
	}
	onExternalEvent(ev) {
		const prev = this.tracked.get(ev.sessionId);
		const title = ev.title || prev?.title || "会话";
		if (ev.kind === "done") {
			const status = ev.status || "completed";
			const bucket = Math.floor(Date.now() / 2e4);
			const turnKey = ev.turnKey && ev.turnKey.trim() !== "" ? ev.turnKey.trim() : `ext:${status}:${String(bucket)}`;
			if (ev.turnKey && this.lastNotifiedTurnKeyBySession.get(ev.sessionId) === turnKey) return;
			if (ev.turnKey) this.lastNotifiedTurnKeyBySession.set(ev.sessionId, turnKey);
			this.setTracked(ev.sessionId, {
				running: false,
				asking: prev?.asking ?? false,
				updatedAt: Date.now(),
				title,
				lastTurnId: turnKey,
				lastTurnStatus: status,
				lastDoneAt: Date.now()
			});
			this.dispatchPush("done", ev.sessionId, title, turnKey, status);
			return;
		}
		this.setTracked(ev.sessionId, {
			running: prev?.running ?? true,
			asking: true,
			updatedAt: Date.now(),
			title,
			lastTurnId: prev?.lastTurnId ?? "",
			lastTurnStatus: prev?.lastTurnStatus ?? "",
			lastDoneAt: prev?.lastDoneAt ?? 0
		});
		this.dispatchPush("asking", ev.sessionId, title, `ask:${String(Math.floor(Date.now() / 15e3))}`);
	}
	onDshAsk(sessionId, callId) {
		const tracked = this.tracked.get(sessionId);
		const title = tracked?.title || "会话";
		if (tracked !== void 0) tracked.asking = true;
		this.dispatchPush("asking", sessionId, title, callId);
	}
	enrichRows(rows) {
		return rows.map((row) => {
			if (row.running === true) return row;
			const s = this.tracked.get(row.id);
			if (s === void 0 || s.lastTurnId === "") return row;
			const fresherBackendStatus = row.lastTurnStatus && row.lastTurnStatus.trim() !== "" && s.lastDoneAt > 0 && row.updatedAt > s.lastDoneAt + 3e3;
			return {
				...row,
				lastTurnId: s.lastTurnId,
				lastTurnStatus: (fresherBackendStatus ? row.lastTurnStatus : s.lastTurnStatus) || void 0,
				lastDoneAt: s.lastDoneAt > 0 ? s.lastDoneAt : void 0
			};
		});
	}
	async pollOnce(initial) {
		if (this.polling) return;
		const targets = pushTargets().filter((t) => t.enabled);
		if (!initial && targets.length === 0 && !this.hasAnyRunning()) return;
		const ctl = this.deps.controller();
		if (!ctl || typeof ctl.list !== "function") return;
		this.polling = true;
		try {
			const listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(8e3)));
			const rows = this.deps.markPinned(this.deps.markArchived(projectSessions(listed, this.deps.askBridge.liveAsking()))).map((row) => ({
				...row,
				backend: "dsh"
			}));
			this.observeRows(rows, !initial);
		} catch {} finally {
			this.polling = false;
		}
	}
	async dispatchPush(event, sessionId, title, dedupeKey, status) {
		if (!this.markDedupe(`${event}:${sessionId}:${dedupeKey}`)) return;
		const sessionCooldownMs = event === "done" ? 25e3 : 15e3;
		const sessionKey = `${event}:${sessionId}`;
		const nowMs = Date.now();
		if (nowMs - (this.lastPushBySession.get(sessionKey) ?? 0) < sessionCooldownMs) return;
		this.lastPushBySession.set(sessionKey, nowMs);
		while (this.lastPushBySession.size > MAX_DEDUPE) {
			const oldest = this.lastPushBySession.keys().next().value;
			if (oldest === void 0) break;
			this.lastPushBySession.delete(oldest);
		}
		const rawTargets = pushTargets().filter((t) => t.enabled);
		if (rawTargets.length === 0) return;
		const phoneOnline = this.presence.online && Date.now() - this.presence.updatedAt < 15e3;
		if (phoneOnline && this.presence.activeSessionId === sessionId) return;
		const seenTokens = /* @__PURE__ */ new Set();
		const eligible = rawTargets.filter((target) => {
			if (phoneOnline && target.bgOnly) return false;
			if (seenTokens.has(target.pushToken)) return false;
			seenTokens.add(target.pushToken);
			return true;
		});
		if (eligible.length === 0) return;
		const safeTitle = (title.trim() || "会话").slice(0, 32);
		const pushTitle = event === "asking" ? "等你回答" : status === "error" || status === "interrupted" ? "回合已结束" : "任务完成";
		await Promise.allSettled(eligible.map((target) => {
			const pushBody = event === "asking" ? target.showTitle ? `「${safeTitle}」有一个问题需要你确认` : "智能体有一个问题需要你确认，点开查看" : target.showTitle ? `「${safeTitle}」已经回复，点开看看` : "有一条智能体回复已完成，点开查看";
			return this.postToRelay(target.relayUrl, target.relaySecret, {
				pushToken: target.pushToken,
				event,
				sessionId,
				notifyId: notifyIdOf(sessionId),
				title: pushTitle,
				body: pushBody,
				foregroundShow: false,
				badgeAdd: 1
			}, target.deviceId);
		}));
	}
	async postToRelay(relayUrl, relaySecret, payload, deviceId) {
		const devTag = deviceId && deviceId.trim() !== "" ? deviceId.trim().slice(0, 8) : typeof payload.pushToken === "string" ? payload.pushToken.slice(0, 8) : "-";
		const cleanSecret = relaySecret.trim();
		if (cleanSecret.length < 32) return {
			ok: false,
			code: "missing_relay_secret",
			message: "尚未同步推送凭据，请在手机「通知」页点击刷新状态"
		};
		const base = sanitizeRelayUrl(relayUrl);
		try {
			const res = await fetch(`${base}/v1/push/send`, {
				method: "POST",
				headers: {
					"content-type": "application/json",
					authorization: `Bearer ${cleanSecret}`
				},
				body: JSON.stringify(payload),
				signal: AbortSignal.timeout(8e3)
			});
			const data = await res.json().catch(() => null);
			const code = String(data?.code ?? "");
			const hwCode = data?.hwCode !== void 0 ? String(data.hwCode) : void 0;
			const msg = String(data?.message ?? (res.ok ? "ok" : `HTTP ${String(res.status)}`));
			if (res.ok && data?.ok === true) {
				record(this.deps.logFile, `push sent dev=${devTag} event=${String(payload.event)} id=${String(payload.notifyId)}`);
				return {
					ok: true,
					code,
					hwCode,
					requestId: data.requestId ? String(data.requestId) : void 0,
					message: "已发送后台测试推送"
				};
			}
			if ((code === "invalid_token" || code === "invalid_relay_secret" || code === "bad_token" || code === "missing_relay_secret" || res.status === 401 || res.status === 403 || res.status === 410) && typeof payload.pushToken === "string") {
				removePushTarget(payload.pushToken);
				record(this.deps.logFile, `push removed stale target dev=${devTag} code=${code || String(res.status)}`);
			} else record(this.deps.logFile, `push relay failed dev=${devTag} code=${code} hw=${hwCode ?? "-"} msg=${msg}`);
			return {
				ok: false,
				code,
				hwCode,
				message: msg
			};
		} catch (err) {
			const msg = err instanceof Error ? err.message : String(err);
			record(this.deps.logFile, `push relay error dev=${devTag}: ${msg}`);
			return {
				ok: false,
				code: "network_error",
				message: msg
			};
		}
	}
	async relayStatus(relayUrl) {
		const base = sanitizeRelayUrl(relayUrl ?? pushTargets()[0]?.relayUrl);
		try {
			const res = await fetch(`${base}/v1/push/status`, {
				method: "GET",
				signal: AbortSignal.timeout(5e3)
			});
			const data = await res.json().catch(() => null);
			if (!res.ok || data === null) return {
				ok: false,
				configured: false,
				error: `HTTP ${String(res.status)}`
			};
			return {
				ok: data.ok === true,
				configured: data.configured === true,
				category: typeof data.category === "string" ? data.category : "WORK",
				testMode: data.testMode === true
			};
		} catch (err) {
			return {
				ok: false,
				configured: false,
				error: err instanceof Error ? err.message : String(err)
			};
		}
	}
	async sendTestPush(deviceIdOrToken, relayUrl) {
		const all = pushTargets();
		const key = (deviceIdOrToken ?? "").trim();
		const target = key !== "" ? all.find((t) => t.deviceId === key || t.pushToken === key) : all[0];
		if (target === void 0) return {
			ok: false,
			code: key !== "" ? "device_not_registered" : "no_push_token",
			message: key !== "" ? "当前手机尚未拿到 Push Token，请查看上方华为系统推送通道的错误提示" : "尚未收到手机上传的 Push Token"
		};
		return await this.postToRelay(relayUrl || target.relayUrl, target.relaySecret, {
			pushToken: target.pushToken,
			event: "test",
			notifyId: 990002,
			title: "Agent Mobile 后台推送测试",
			body: target.showTitle ? "若能收到此通知，说明 Push Kit 与云端中继通道已打通" : "收到一条后台推送测试消息",
			foregroundShow: true,
			badgeAdd: 0
		}, target.deviceId);
	}
};
//#endregion
//#region src/self-update.ts
/**
* 桌面端 DSH 网关插件（dsh-mobile-connect）自检与面板内一键更新服务：
* - 检测本机 DSH profile 安装模式（npm / tarball / 本地开发软链），严格保护本地开发目录不被误覆盖；
* - 并行查询 npmmirror、npm 官方源与 GitHub Releases（支持正式版 stable / 开发版 dev 切换），取最高合法语义化版本；
* - 直接定位宿主 DeepSeek Harness CLI 入口（ELECTRON_RUN_AS_NODE=1，零 shell 注入、零黑窗），安全执行
*   `dsh plugin --profile <profile> add <allowlisted-spec>` 并在落盘后校验新版本，提示用户重启 DSH 生效。
*/
const PKG_PUBLIC = "dsh-mobile-connect";
const PKG_INTERNAL = "@deepseek-ai/dsh-mobile";
const NPM_REGISTRY_URL = `https://registry.npmjs.org/${PKG_PUBLIC}/latest`;
const NPM_MIRROR_URL = `https://registry.npmmirror.com/${PKG_PUBLIC}/latest`;
const GH_STABLE_API = "https://api.github.com/repos/hyfdracula/dsh-mobile-connect/releases/latest";
const GH_DEV_API = "https://api.github.com/repos/hyfdracula/dsh-mobile-connect-dev/releases/latest";
const GH_STABLE_URL = "https://github.com/hyfdracula/dsh-mobile-connect/releases";
const GH_DEV_URL = "https://github.com/hyfdracula/dsh-mobile-connect-dev/releases";
const SEMVER_RE = /^v?(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?$/;
const SAFE_PROFILE_RE = /^[a-zA-Z0-9._-]+$/;
const CHECK_CACHE_TTL_MS = 600 * 1e3;
const FETCH_TIMEOUT_MS = 6500;
const UPDATE_TIMEOUT_MS = 12e4;
const MAX_OUTPUT_CHARS = 4096;
function normalizeSemver(raw) {
	if (typeof raw !== "string") return null;
	const m = SEMVER_RE.exec(raw.trim());
	if (!m) return null;
	const base = `${Number(m[1])}.${Number(m[2])}.${Number(m[3])}`;
	return m[4] ? `${base}-${m[4]}` : base;
}
function compareSemver(aRaw, bRaw) {
	const a = normalizeSemver(aRaw);
	const b = normalizeSemver(bRaw);
	if (!a && !b) return 0;
	if (!a) return -1;
	if (!b) return 1;
	const ma = SEMVER_RE.exec(a);
	const mb = SEMVER_RE.exec(b);
	for (let i = 1; i <= 3; i++) {
		const diff = Number(ma[i]) - Number(mb[i]);
		if (diff !== 0) return diff > 0 ? 1 : -1;
	}
	const pa = ma[4] ?? "";
	const pb = mb[4] ?? "";
	if (pa === pb) return 0;
	if (!pa) return 1;
	if (!pb) return -1;
	return pa.localeCompare(pb);
}
function isDevSemver(ver) {
	const clean = normalizeSemver(ver);
	if (!clean) return false;
	const m = SEMVER_RE.exec(clean);
	if (!m) return false;
	return Number(m[3]) > 0;
}
function defaultChannelFor(ver) {
	return isDevSemver(ver) ? "dev" : "stable";
}
function sanitizeSummary(raw) {
	if (typeof raw !== "string" || raw.trim().length === 0) return "";
	const clean = raw.replace(/\r\n/g, "\n").split("\n").map((line) => line.replace(/^[\s#>*`-]+/, "").trim()).filter((line) => line.length > 0 && !/^v?\d+\.\d+\.\d+/.test(line) && !/^SHA-?256/i.test(line)).slice(0, 2).join("；").replace(/[\u2600-\u27BF]/g, "").replace(/[\uD800-\uDFFF]/g, "").replace(/\s+/g, " ").trim();
	return clean.length > 140 ? `${clean.slice(0, 140)}...` : clean;
}
function stripAnsi(text) {
	return text.replace(/\u001b\[[0-9;]*[A-Za-z]/g, "").trim();
}
function isLocalLinkTarget(profileDir, pkgName, spec) {
	const lower = spec.trim().toLowerCase();
	if (lower.startsWith("link:") || lower.startsWith("file:")) return true;
	const modPath = join(profileDir, "node_modules", ...pkgName.split("/"));
	try {
		if (lstatSync(modPath).isSymbolicLink()) {
			const real = realpathSync(modPath).replace(/\\/g, "/").toLowerCase();
			const pnpmPrefix = join(profileDir, "node_modules", ".pnpm").replace(/\\/g, "/").toLowerCase();
			if (!real.startsWith(pnpmPrefix)) return true;
		}
	} catch {}
	return false;
}
function inspectInstall() {
	const profilesRoot = join(dshHome(), "profiles");
	const envProfile = (process.env.DSH_PROFILE ?? "").trim();
	const ordered = [];
	if (envProfile && SAFE_PROFILE_RE.test(envProfile)) ordered.push(envProfile);
	if (!ordered.includes("desktop")) ordered.push("desktop");
	try {
		for (const entry of readdirSync(profilesRoot)) if (SAFE_PROFILE_RE.test(entry) && !ordered.includes(entry)) ordered.push(entry);
	} catch {}
	for (const profile of ordered) {
		const profileDir = join(profilesRoot, profile);
		const pkgFile = join(profileDir, "package.json");
		if (!existsSync(pkgFile)) continue;
		try {
			const deps = JSON.parse(readFileSync(pkgFile, "utf8"))?.dependencies ?? {};
			for (const pkgName of [PKG_PUBLIC, PKG_INTERNAL]) {
				const rawSpec = deps[pkgName];
				if (typeof rawSpec !== "string" || rawSpec.trim().length === 0) continue;
				const spec = rawSpec.trim();
				if (isLocalLinkTarget(profileDir, pkgName, spec)) return {
					installMode: "local_link",
					profile,
					packageName: pkgName,
					currentSpec: spec
				};
				if (/^(?:https?:\/\/|github:|git\+)/i.test(spec)) return {
					installMode: "tarball",
					profile,
					packageName: pkgName,
					currentSpec: spec
				};
				return {
					installMode: "npm",
					profile,
					packageName: pkgName,
					currentSpec: spec
				};
			}
		} catch {}
	}
	return {
		installMode: "unknown",
		profile: ordered[0] ?? "desktop",
		packageName: PKG_PUBLIC,
		currentSpec: ""
	};
}
function parseDshCmdWrapper(cmdFile) {
	try {
		const raw = readFileSync(cmdFile, "utf8");
		const dp0 = dirname(cmdFile);
		const match = /"%~dp0([^"]+\.exe)"\s+--expose-internals\s+"%~dp0([^"]+cli\.js)"/i.exec(raw);
		if (match) {
			const exePath = resolve(dp0, match[1]);
			const cliPath = resolve(dp0, match[2]);
			if (existsSync(exePath)) return {
				command: exePath,
				prefixArgs: ["--expose-internals", cliPath],
				env: { ELECTRON_RUN_AS_NODE: "1" },
				displayPath: exePath
			};
		}
	} catch {}
	return null;
}
function isDshOnPath() {
	const isWin = process.platform === "win32";
	const pathEnv = process.env.PATH || process.env.Path || "";
	for (const dir of pathEnv.split(delimiter)) {
		if (!dir) continue;
		if (isWin) {
			if (existsSync(join(dir, "dsh.cmd")) || existsSync(join(dir, "dsh.exe"))) return true;
		} else if (existsSync(join(dir, "dsh"))) return true;
	}
	return false;
}
function buildManualUpdateCommand(profile, targetSpec) {
	const safeProfile = profile || "desktop";
	if (isDshOnPath()) return `dsh plugin --profile ${safeProfile} add ${targetSpec}`;
	const resourcesPath = process.resourcesPath;
	const isWin = process.platform === "win32";
	if (typeof resourcesPath === "string" && resourcesPath.length > 0) {
		const cliFile = join(resourcesPath, "runtime", "cli", "bin", isWin ? "dsh.cmd" : "dsh");
		if (existsSync(cliFile)) return isWin ? `& "${cliFile}" plugin --profile ${safeProfile} add ${targetSpec}` : `"${cliFile}" plugin --profile ${safeProfile} add ${targetSpec}`;
	}
	return `dsh plugin --profile ${safeProfile} add ${targetSpec}`;
}
function resolveDshCli() {
	const resourcesPath = process.resourcesPath;
	if (typeof resourcesPath === "string" && resourcesPath.length > 0 && existsSync(process.execPath)) {
		const asarFile = join(resourcesPath, "app.asar");
		const cliInsideAsar = join(asarFile, "dsh", "node_modules", "@deepseek-ai", "dsh-desktop-host", "lib", "cli.js");
		if (existsSync(asarFile) || existsSync(cliInsideAsar)) return {
			command: process.execPath,
			prefixArgs: ["--expose-internals", cliInsideAsar],
			env: { ELECTRON_RUN_AS_NODE: "1" },
			displayPath: process.execPath
		};
	}
	const isWin = process.platform === "win32";
	const searchDirs = [];
	if (typeof resourcesPath === "string" && resourcesPath.length > 0) searchDirs.push(join(resourcesPath, "runtime", "cli", "bin"));
	const pathEnv = process.env.PATH || process.env.Path || "";
	for (const dir of pathEnv.split(delimiter)) if (dir && !searchDirs.includes(dir)) searchDirs.push(dir);
	for (const dir of searchDirs) if (isWin) {
		const cmdFile = join(dir, "dsh.cmd");
		if (existsSync(cmdFile)) {
			const parsed = parseDshCmdWrapper(cmdFile);
			if (parsed) return parsed;
		}
		const exeFile = join(dir, "dsh.exe");
		if (existsSync(exeFile)) return {
			command: exeFile,
			prefixArgs: [],
			env: {},
			displayPath: exeFile
		};
	} else {
		const binFile = join(dir, "dsh");
		if (existsSync(binFile)) return {
			command: binFile,
			prefixArgs: [],
			env: {},
			displayPath: binFile
		};
	}
	return null;
}
function readInstalledVersionFromDisk(profile, pkgName) {
	const candidates = [pkgName, PKG_PUBLIC];
	for (const name of candidates) {
		const file = join(dshHome(), "profiles", profile, "node_modules", ...name.split("/"), "package.json");
		try {
			if (!existsSync(file)) continue;
			const parsed = JSON.parse(readFileSync(file, "utf8"));
			const ver = normalizeSemver(typeof parsed.version === "string" ? parsed.version : "");
			if (ver) return ver;
		} catch {}
	}
	return null;
}
async function fetchJsonWithTimeout(url, headers) {
	try {
		const res = await fetch(url, {
			method: "GET",
			headers: {
				accept: "application/json",
				"user-agent": `dsh-mobile-connect/${VERSION}`,
				...headers ?? {}
			},
			signal: AbortSignal.timeout(FETCH_TIMEOUT_MS)
		});
		if (!res.ok) return null;
		const parsed = await res.json();
		if (parsed !== null && typeof parsed === "object" && !Array.isArray(parsed)) return parsed;
		return null;
	} catch {
		return null;
	}
}
async function fetchRemoteCandidates(channel) {
	const [mirrorRes, npmRes, ghStableRes, ghDevRes] = await Promise.all([
		fetchJsonWithTimeout(NPM_MIRROR_URL),
		fetchJsonWithTimeout(NPM_REGISTRY_URL),
		fetchJsonWithTimeout(GH_STABLE_API),
		channel === "dev" ? fetchJsonWithTimeout(GH_DEV_API) : Promise.resolve(null)
	]);
	const mirrorVer = normalizeSemver(typeof mirrorRes?.version === "string" ? mirrorRes.version : null);
	const npmVer = normalizeSemver(typeof npmRes?.version === "string" ? npmRes.version : null);
	const ghStableVer = normalizeSemver(typeof ghStableRes?.tag_name === "string" ? ghStableRes.tag_name : null);
	const ghDevVer = normalizeSemver(typeof ghDevRes?.tag_name === "string" ? ghDevRes.tag_name : null);
	let bestNpm = null;
	if (mirrorVer || npmVer) {
		const useMirror = compareSemver(mirrorVer, npmVer) >= 0 && mirrorVer !== null;
		const ver = useMirror ? mirrorVer : npmVer;
		bestNpm = {
			version: ver,
			source: useMirror ? "npmmirror" : "npm",
			targetSpec: `${PKG_PUBLIC}@${ver}`,
			releaseUrl: `https://www.npmjs.com/package/${PKG_PUBLIC}`,
			publishedAt: "",
			summary: "",
			mirrorAvailable: mirrorVer === ver
		};
	}
	let bestGhStable = null;
	if (ghStableVer) bestGhStable = {
		version: ghStableVer,
		source: "github",
		targetSpec: `https://codeload.github.com/hyfdracula/dsh-mobile-connect/tar.gz/refs/tags/v${ghStableVer}`,
		releaseUrl: typeof ghStableRes?.html_url === "string" ? ghStableRes.html_url : GH_STABLE_URL,
		publishedAt: typeof ghStableRes?.published_at === "string" ? ghStableRes.published_at : "",
		summary: sanitizeSummary(typeof ghStableRes?.body === "string" ? ghStableRes.body : ""),
		mirrorAvailable: false
	};
	let bestGhDev = null;
	if (channel === "dev" && ghDevVer) bestGhDev = {
		version: ghDevVer,
		source: "github-dev",
		targetSpec: `https://codeload.github.com/hyfdracula/dsh-mobile-connect-dev/tar.gz/refs/tags/v${ghDevVer}`,
		releaseUrl: typeof ghDevRes?.html_url === "string" ? ghDevRes.html_url : GH_DEV_URL,
		publishedAt: typeof ghDevRes?.published_at === "string" ? ghDevRes.published_at : "",
		summary: sanitizeSummary(typeof ghDevRes?.body === "string" ? ghDevRes.body : ""),
		mirrorAvailable: false
	};
	const all = [];
	if (bestNpm) all.push(bestNpm);
	if (bestGhStable) all.push(bestGhStable);
	if (bestGhDev) all.push(bestGhDev);
	if (all.length === 0) return {
		candidate: null,
		npmFallback: null,
		error: "暂时无法连接 npm 或 GitHub 检查最新版本，请确认网络后重试"
	};
	let winner = all[0];
	for (let i = 1; i < all.length; i++) {
		const cur = all[i];
		const cmp = compareSemver(cur.version, winner.version);
		if (cmp > 0) winner = cur;
		else if (cmp === 0 && (cur.source === "npm" || cur.source === "npmmirror") && (winner.source === "github" || winner.source === "github-dev")) winner = {
			...cur,
			releaseUrl: winner.releaseUrl || cur.releaseUrl,
			publishedAt: winner.publishedAt || cur.publishedAt,
			summary: winner.summary || cur.summary
		};
		else if (cmp === 0 && (winner.source === "npm" || winner.source === "npmmirror") && (cur.source === "github" || cur.source === "github-dev")) winner = {
			...winner,
			releaseUrl: cur.releaseUrl || winner.releaseUrl,
			publishedAt: cur.publishedAt || winner.publishedAt,
			summary: cur.summary || winner.summary
		};
	}
	return {
		candidate: winner,
		npmFallback: bestNpm,
		error: ""
	};
}
function runDshPluginAdd(cli, profile, targetSpec, extraArgs) {
	return new Promise((resolvePromise) => {
		const args = [
			...cli.prefixArgs,
			"plugin",
			"--profile",
			profile,
			"add",
			targetSpec,
			...extraArgs ?? []
		];
		const env = {
			...process.env,
			...cli.env
		};
		let output = "";
		let settled = false;
		let timedOut = false;
		const child = spawn(cli.command, args, {
			cwd: dshHome(),
			env,
			shell: false,
			windowsHide: true,
			stdio: [
				"ignore",
				"pipe",
				"pipe"
			]
		});
		const append = (chunk) => {
			const str = typeof chunk === "string" ? chunk : chunk.toString("utf8");
			output += str;
			if (output.length > MAX_OUTPUT_CHARS * 2) output = output.slice(-4096);
		};
		child.stdout?.on("data", append);
		child.stderr?.on("data", append);
		const timer = setTimeout(() => {
			timedOut = true;
			killProcessTree$1(child);
		}, UPDATE_TIMEOUT_MS);
		const finish = (code) => {
			if (settled) return;
			settled = true;
			clearTimeout(timer);
			const cleaned = stripAnsi(output).slice(-4096);
			if (timedOut) {
				resolvePromise({
					ok: false,
					code: -1,
					output: cleaned || "安装超时（超过 120 秒）"
				});
				return;
			}
			resolvePromise({
				ok: code === 0,
				code,
				output: cleaned
			});
		};
		child.on("error", (err) => {
			append(err.message);
			finish(-1);
		});
		child.on("close", (code) => {
			finish(code ?? -1);
		});
	});
}
var PluginSelfUpdater = class {
	cache = /* @__PURE__ */ new Map();
	updating = false;
	restartRequired = false;
	installedVersion = null;
	recordLog;
	constructor(recordLog) {
		this.recordLog = recordLog;
	}
	effectiveBaseVersion() {
		if (this.installedVersion && compareSemver(this.installedVersion, "3.6.1") > 0) return this.installedVersion;
		return VERSION;
	}
	buildStatus(channel, cached) {
		const info = inspectInstall();
		const cli = resolveDshCli();
		const defaultChannel = defaultChannelFor(VERSION);
		const candidate = cached?.candidate ?? null;
		const baseVer = this.effectiveBaseVersion();
		const hasUpdate = candidate !== null && compareSemver(candidate.version, baseVer) > 0;
		let canSelfUpdate = true;
		let cannotUpdateReason = "";
		if (info.installMode === "local_link") {
			canSelfUpdate = false;
			cannotUpdateReason = "当前通过本地开发目录软链加载，请在源码目录构建并重启，无需在线覆盖更新";
		} else if (!cli) {
			canSelfUpdate = false;
			cannotUpdateReason = "未检测到本机 dsh 命令行入口，请使用终端手动更新";
		} else if (!SAFE_PROFILE_RE.test(info.profile)) {
			canSelfUpdate = false;
			cannotUpdateReason = "无法识别有效的 DSH 配置集名称，请手动更新";
		}
		const manualSpec = candidate ? candidate.targetSpec : `${PKG_PUBLIC}@latest`;
		const manualCommand = buildManualUpdateCommand(info.profile || "desktop", manualSpec);
		return {
			currentVersion: VERSION,
			channel,
			defaultChannel,
			latestVersion: candidate?.version ?? null,
			hasUpdate,
			source: candidate?.source ?? null,
			releaseUrl: candidate?.releaseUrl ?? (channel === "dev" ? GH_DEV_URL : GH_STABLE_URL),
			publishedAt: candidate?.publishedAt ?? "",
			summary: candidate?.summary ?? "",
			checkedAt: cached?.checkedAt ?? 0,
			installMode: info.installMode,
			profile: info.profile,
			packageName: info.packageName,
			currentSpec: info.currentSpec,
			canSelfUpdate,
			cannotUpdateReason,
			manualCommand,
			updating: this.updating,
			restartRequired: this.restartRequired,
			installedVersion: this.installedVersion,
			error: cached?.error ?? ""
		};
	}
	async check(opts) {
		const channel = opts?.channel === "dev" || opts?.channel === "stable" ? opts.channel : defaultChannelFor(VERSION);
		const now = Date.now();
		const prev = this.cache.get(channel);
		if (!opts?.force && prev && now - prev.checkedAt < CHECK_CACHE_TTL_MS && prev.error.length === 0) return this.buildStatus(channel, prev);
		const res = await fetchRemoteCandidates(channel);
		const next = {
			checkedAt: Date.now(),
			candidate: res.candidate,
			npmFallback: res.npmFallback,
			error: res.error
		};
		this.cache.set(channel, next);
		return this.buildStatus(channel, next);
	}
	async update(opts) {
		const channel = opts?.channel === "dev" || opts?.channel === "stable" ? opts.channel : defaultChannelFor(VERSION);
		if (this.updating) return {
			ok: false,
			error: "插件更新正在进行中，请稍候",
			status: this.buildStatus(channel, this.cache.get(channel))
		};
		const info = inspectInstall();
		if (info.installMode === "local_link") {
			const status = await this.check({
				force: false,
				channel
			});
			return {
				ok: false,
				error: status.cannotUpdateReason,
				status
			};
		}
		const cli = resolveDshCli();
		if (!cli || !SAFE_PROFILE_RE.test(info.profile)) {
			const status = await this.check({
				force: false,
				channel
			});
			return {
				ok: false,
				error: status.cannotUpdateReason || "未找到本机 dsh 命令行入口",
				status
			};
		}
		this.updating = true;
		try {
			await this.check({
				force: true,
				channel
			});
			const cached = this.cache.get(channel);
			const candidate = cached?.candidate ?? null;
			const statusNow = this.buildStatus(channel, cached);
			if (!candidate) return {
				ok: false,
				error: cached?.error || "未能获取到最新版本号，请稍后重试",
				status: statusNow
			};
			if (!statusNow.hasUpdate) return {
				ok: true,
				updated: false,
				alreadyLatest: true,
				installedVersion: this.installedVersion ?? "3.6.1",
				restartRequired: this.restartRequired,
				status: statusNow
			};
			await this.recordLog(`200 PANEL self-update start profile=${info.profile} target=${candidate.version} source=${candidate.source}`);
			let run = await runDshPluginAdd(cli, info.profile, candidate.targetSpec);
			if (!run.ok && (candidate.source === "npm" || candidate.source === "npmmirror") && candidate.mirrorAvailable) {
				await this.recordLog(`200 PANEL self-update retry npmmirror target=${candidate.version}`);
				run = await runDshPluginAdd(cli, info.profile, candidate.targetSpec, ["--registry=https://registry.npmmirror.com"]);
			}
			if (!run.ok) {
				const snippet = run.output.split("\n").filter((l) => l.trim().length > 0).slice(-3).join(" | ");
				await this.recordLog(`500 PANEL self-update failed code=${String(run.code)} err=${snippet.slice(0, 180)}`);
				return {
					ok: false,
					error: snippet ? `自动更新失败：${snippet}` : `自动更新失败（退出码 ${String(run.code)}）`,
					status: this.buildStatus(channel, cached)
				};
			}
			const diskVer = readInstalledVersionFromDisk(info.profile, info.packageName) ?? candidate.version;
			this.installedVersion = diskVer;
			this.restartRequired = true;
			await this.recordLog(`200 PANEL self-update ok installed=${diskVer}`);
			return {
				ok: true,
				updated: true,
				installedVersion: diskVer,
				restartRequired: true,
				status: this.buildStatus(channel, cached)
			};
		} finally {
			this.updating = false;
		}
	}
};
//#endregion
//#region src/panel.ts
const PANEL_PREFIX = "/api/dsh-mobile/panel";
const panelJson = (status, payload) => new Response(JSON.stringify(payload), {
	status,
	headers: {
		"content-type": "application/json; charset=utf-8",
		"cache-control": "no-store"
	}
});
const qrSvg = async (text) => {
	try {
		const mod = await import("qrcode");
		const svg = await (mod?.default ?? mod).toString(text, {
			type: "svg",
			margin: 1,
			width: 240,
			errorCorrectionLevel: "M"
		});
		return typeof svg === "string" ? svg : null;
	} catch {
		return null;
	}
};
const panelBody = async (request) => {
	try {
		const text = await request.text();
		if (text.trim().length === 0) return {
			ok: true,
			data: {}
		};
		const parsed = JSON.parse(text);
		if (parsed !== null && typeof parsed === "object" && !Array.isArray(parsed)) return {
			ok: true,
			data: parsed
		};
		return {
			ok: false,
			error: "请求体必须是 JSON 对象"
		};
	} catch {
		return {
			ok: false,
			error: "请求体 JSON 格式不合法"
		};
	}
};
const createPanel = (ctx) => {
	const selfUpdater = new PluginSelfUpdater((line) => ctx.record(line));
	const parseUpdateChannel = (raw) => {
		if (raw === "stable" || raw === "dev") return raw;
	};
	const panelSelfUpdateCheck = async (request) => {
		let force = false;
		let channel;
		try {
			const url = new URL(request.url, "http://localhost");
			force = url.searchParams.get("force") === "1" || url.searchParams.get("force") === "true";
			channel = parseUpdateChannel(url.searchParams.get("channel"));
		} catch {
			force = false;
		}
		const status = await selfUpdater.check({
			force,
			channel
		});
		return panelJson(200, {
			ok: true,
			...status
		});
	};
	const panelSelfUpdateRun = async (request) => {
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, {
			ok: false,
			error: parsedBody.error
		});
		const channel = parseUpdateChannel(parsedBody.data.channel);
		const result = await selfUpdater.update({ channel });
		if (!result.ok) return panelJson(result.status.updating ? 409 : 400, {
			ok: false,
			...result.status,
			error: result.error || "更新失败"
		});
		return panelJson(200, {
			ok: true,
			updated: result.updated === true,
			alreadyLatest: result.alreadyLatest === true,
			...result.status
		});
	};
	const panelSnapshot = () => {
		const snapshot = ctx.pairState();
		const base = String(snapshot.base ?? "");
		const alts = Array.isArray(snapshot.alts) ? snapshot.alts : [];
		const payload = base.length > 0 ? ctx.pairPayload(base, String(snapshot.code ?? ""), alts) : "";
		return {
			...snapshot,
			payload,
			pendingAsks: ctx.pendingAsks(),
			pendingPairRequests: ctx.pendingPairRequests()
		};
	};
	const panelConfig = async (request) => {
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const current = ctx.pairState();
		let publicUrl = String(current.publicUrl ?? "");
		if (body.publicUrl !== void 0) {
			if (typeof body.publicUrl !== "string") return panelJson(400, { error: "公网地址必须是字符串" });
			const checked = validatePublicUrl(body.publicUrl);
			if (!checked.ok) return panelJson(400, { error: checked.error });
			publicUrl = checked.url;
		}
		let nextAnswerMode = current.answerMode === "desktop" ? "desktop" : "phone";
		if (body.answerMode !== void 0) {
			if (body.answerMode !== "phone" && body.answerMode !== "desktop") return panelJson(400, { error: "回答模式只能是 phone 或 desktop" });
			nextAnswerMode = body.answerMode;
		}
		let nextAllowTerminal = current.allowTerminal !== false;
		if (body.allowTerminal !== void 0) {
			if (typeof body.allowTerminal !== "boolean") return panelJson(400, { error: "允许远程终端开关必须是布尔值" });
			nextAllowTerminal = body.allowTerminal;
		}
		let nextAllowRemoteDesktop = current.allowRemoteDesktop === true;
		if (body.allowRemoteDesktop !== void 0) {
			if (typeof body.allowRemoteDesktop !== "boolean") return panelJson(400, { error: "允许远程桌面开关必须是布尔值" });
			nextAllowRemoteDesktop = body.allowRemoteDesktop;
		}
		let nextPreviewPorts = Array.isArray(current.previewPorts) ? current.previewPorts : [];
		if (body.previewPorts !== void 0) {
			const checkedPorts = parsePreviewPorts(body.previewPorts);
			if (!checkedPorts.ok) return panelJson(400, { error: checkedPorts.error });
			nextPreviewPorts = checkedPorts.ports;
		}
		const next = {
			allowLan: typeof body.allowLan === "boolean" ? body.allowLan : Boolean(current.allowLan),
			allowRemote: typeof body.allowRemote === "boolean" ? body.allowRemote : Boolean(current.allowRemote),
			publicUrl,
			cloudRelayEnabled: typeof body.cloudRelayEnabled === "boolean" ? body.cloudRelayEnabled : current.cloudRelayEnabled !== false,
			answerMode: nextAnswerMode,
			allowTerminal: nextAllowTerminal,
			allowRemoteDesktop: nextAllowRemoteDesktop,
			previewPorts: nextPreviewPorts
		};
		ctx.writePrefs(next);
		await ctx.record(`200 PANEL config lan=${String(next.allowLan)} remote=${String(next.allowRemote)} relay=${String(next.cloudRelayEnabled)} answer=${next.answerMode} term=${String(next.allowTerminal)} rd=${String(next.allowRemoteDesktop)} ports=${next.previewPorts.join(",")}`);
		return panelJson(200, panelSnapshot());
	};
	const panelQr = async (request) => {
		const asked = new URL(request.url).searchParams.get("payload");
		const snapshot = ctx.pairState();
		const base = String(snapshot.base ?? "");
		const alts = Array.isArray(snapshot.alts) ? snapshot.alts : [];
		const text = asked !== null && asked.length > 0 ? asked : base.length > 0 ? ctx.pairPayload(base, String(snapshot.code ?? ""), alts) : "";
		if (text.length === 0) return panelJson(409, { error: "当前没有可用的连接地址，请开启「局域网直连」或填写公网地址" });
		const svg = await qrSvg(text);
		if (svg === null) return panelJson(503, { error: "二维码组件未就绪，请使用下方 6 位配对码连接" });
		return new Response(svg, {
			status: 200,
			headers: {
				"content-type": "image/svg+xml; charset=utf-8",
				"cache-control": "no-store"
			}
		});
	};
	const panelDeviceRevoke = async (request) => {
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const deviceId = typeof body.deviceId === "string" ? body.deviceId.trim() : "";
		if (deviceId === "" || typeof body.revoked !== "boolean") return panelJson(400, { error: "deviceId 不能为空且 revoked 必须为布尔值" });
		const result = ctx.revokeDevice(deviceId, body.revoked);
		if (!result.ok) return panelJson(404, { error: result.error });
		await ctx.record(`200 PANEL device-revoke device=${deviceId} revoked=${String(body.revoked)}`);
		return panelJson(200, panelSnapshot());
	};
	const panelAsksState = () => {
		const snapshot = ctx.pairState();
		return panelJson(200, {
			pending: ctx.pendingAsks(),
			pairRequests: ctx.pendingPairRequests(),
			answerMode: snapshot.answerMode === "desktop" ? "desktop" : "phone",
			phoneOnline: snapshot.phoneOnline === true
		});
	};
	const panelPairRequestDecide = async (request) => {
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const id = typeof body.id === "string" ? body.id.trim() : "";
		if (id === "" || typeof body.approve !== "boolean") return panelJson(400, { error: "id 不能为空且 approve 必须为布尔值" });
		const result = ctx.decidePairRequest(id, body.approve);
		if (!result.ok) return panelJson(404, { error: result.error });
		await ctx.record(`200 PANEL pair-request-decide id=${id.slice(0, 8)} approve=${String(body.approve)}`);
		return panelJson(200, {
			ok: true,
			pairRequests: ctx.pendingPairRequests(),
			state: panelSnapshot()
		});
	};
	const panelAsksTakeover = async (request) => {
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const callId = typeof body.callId === "string" && body.callId.trim().length > 0 ? body.callId.trim() : void 0;
		const switchToDesktop = body.switchToDesktop === true;
		const result = ctx.takeoverAsk(callId, switchToDesktop);
		await ctx.record(`200 PANEL asks-takeover delegated=${String(result.delegated)} switchDesktop=${String(switchToDesktop)}`);
		return panelJson(200, {
			ok: true,
			delegated: result.delegated,
			pending: result.pending,
			state: panelSnapshot()
		});
	};
	const panelBackendsList = async (request) => {
		if (!ctx.backendRegistry) return panelJson(503, { error: "多引擎注册中心未初始化" });
		const refresh = new URL(request.url).searchParams.get("refresh") === "1";
		const backends = await ctx.backendRegistry.listBackendInfos(refresh);
		return panelJson(200, {
			ok: true,
			backends,
			templates: ctx.backendRegistry.listTemplates()
		});
	};
	const panelBackendToggle = async (request) => {
		if (!ctx.backendRegistry) return panelJson(503, { error: "多引擎注册中心未初始化" });
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const id = typeof body.id === "string" ? body.id.trim().toLowerCase() : "";
		if (!id || typeof body.enabled !== "boolean") return panelJson(400, { error: "参数 id 与 enabled 不合法" });
		try {
			const backend = await ctx.backendRegistry.toggle(id, body.enabled);
			await ctx.record(`200 PANEL backend-toggle id=${id} enabled=${String(body.enabled)}`);
			const backends = await ctx.backendRegistry.listBackendInfos(false);
			return panelJson(200, {
				ok: true,
				backend,
				backends,
				templates: ctx.backendRegistry.listTemplates()
			});
		} catch (err) {
			return panelJson(400, { error: err instanceof Error ? err.message : String(err) });
		}
	};
	const panelBackendCustomSave = async (request) => {
		if (!ctx.backendRegistry) return panelJson(503, { error: "多引擎注册中心未初始化" });
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		try {
			const args = Array.isArray(body.args) ? parseCliArgsInput(body.args) : parseCliArgsInput(body.argsText);
			const backend = await ctx.backendRegistry.upsertCustomBackend({
				id: typeof body.id === "string" ? body.id : "",
				label: typeof body.label === "string" ? body.label : "",
				command: typeof body.command === "string" ? body.command : "",
				args,
				autoApprove: body.autoApprove === true,
				templateId: typeof body.templateId === "string" ? body.templateId : void 0,
				enableNow: body.enableNow !== false
			});
			await ctx.record(`200 PANEL backend-custom-upsert id=${backend.id}`);
			const backends = await ctx.backendRegistry.listBackendInfos(false);
			return panelJson(200, {
				ok: true,
				backend,
				backends,
				templates: ctx.backendRegistry.listTemplates()
			});
		} catch (err) {
			return panelJson(400, { error: err instanceof Error ? err.message : String(err) });
		}
	};
	const panelBackendCustomDelete = async (request) => {
		if (!ctx.backendRegistry) return panelJson(503, { error: "多引擎注册中心未初始化" });
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const id = typeof parsedBody.data.id === "string" ? parsedBody.data.id.trim().toLowerCase() : "";
		if (!id) return panelJson(400, { error: "引擎 ID 不能为空" });
		if (!ctx.backendRegistry.removeCustomBackend(id)) return panelJson(404, { error: `未找到自定义引擎: ${id}` });
		await ctx.record(`200 PANEL backend-custom-delete id=${id}`);
		const backends = await ctx.backendRegistry.listBackendInfos(false);
		return panelJson(200, {
			ok: true,
			backends,
			templates: ctx.backendRegistry.listTemplates()
		});
	};
	const panelBackendPluginAction = async (request) => {
		if (!ctx.backendRegistry || !ctx.pluginManager) return panelJson(503, { error: "配套插件管理器未初始化" });
		const parsedBody = await panelBody(request);
		if (!parsedBody.ok) return panelJson(400, { error: parsedBody.error });
		const body = parsedBody.data;
		const id = typeof body.id === "string" ? body.id.trim().toLowerCase() : "";
		const action = typeof body.action === "string" ? body.action.trim() : "";
		if (!id || !action) return panelJson(400, { error: "缺少 id 或 action" });
		try {
			const plugin = action === "install" ? ctx.pluginManager.installPlugin(id) : action === "uninstall" ? ctx.pluginManager.uninstallPlugin(id) : ctx.pluginManager.configurePlugin(id, {
				remoteApproval: typeof body.remoteApproval === "boolean" ? body.remoteApproval : void 0,
				enabled: typeof body.enabled === "boolean" ? body.enabled : void 0
			});
			await ctx.record(`200 PANEL plugin-${action} id=${id}`);
			const backend = await ctx.backendRegistry.infoOf(id, false);
			const backends = await ctx.backendRegistry.listBackendInfos(false);
			return panelJson(200, {
				ok: true,
				plugin,
				backend,
				backends,
				templates: ctx.backendRegistry.listTemplates()
			});
		} catch (err) {
			return panelJson(400, { error: err instanceof Error ? err.message : String(err) });
		}
	};
	return { routes: [
		{
			path: `${PANEL_PREFIX}/state`,
			methods: ["GET"],
			requestBody: "buffered",
			fetch: async () => panelJson(200, panelSnapshot())
		},
		{
			path: `${PANEL_PREFIX}/backends`,
			methods: ["GET"],
			requestBody: "buffered",
			fetch: async (request) => panelBackendsList(request)
		},
		{
			path: `${PANEL_PREFIX}/backends/toggle`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelBackendToggle(request)
		},
		{
			path: `${PANEL_PREFIX}/backends/custom`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelBackendCustomSave(request)
		},
		{
			path: `${PANEL_PREFIX}/backends/custom/delete`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelBackendCustomDelete(request)
		},
		{
			path: `${PANEL_PREFIX}/backends/plugin`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelBackendPluginAction(request)
		},
		{
			path: `${PANEL_PREFIX}/asks`,
			methods: ["GET"],
			requestBody: "buffered",
			fetch: async () => panelAsksState()
		},
		{
			path: `${PANEL_PREFIX}/asks/takeover`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelAsksTakeover(request)
		},
		{
			path: `${PANEL_PREFIX}/pair-requests/decide`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelPairRequestDecide(request)
		},
		{
			path: `${PANEL_PREFIX}/newcode`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async () => {
				ctx.rotatePair();
				return panelJson(200, panelSnapshot());
			}
		},
		{
			path: `${PANEL_PREFIX}/config`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelConfig(request)
		},
		{
			path: `${PANEL_PREFIX}/devices/revoke`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelDeviceRevoke(request)
		},
		{
			path: `${PANEL_PREFIX}/qr.svg`,
			methods: ["GET"],
			requestBody: "buffered",
			fetch: async (request) => panelQr(request)
		},
		{
			path: `${PANEL_PREFIX}/self-update`,
			methods: ["GET"],
			requestBody: "buffered",
			fetch: async (request) => panelSelfUpdateCheck(request)
		},
		{
			path: `${PANEL_PREFIX}/self-update/run`,
			methods: ["POST"],
			requestBody: "buffered",
			fetch: async (request) => panelSelfUpdateRun(request)
		}
	] };
};
//#endregion
//#region src/routes/e2ee.ts
/**
* L6 端到端加密信封（`Noise_IK_25519_ChaChaPoly_SHA256`）与已配对设备管理路由：
* - `POST /api/e2ee/handshake`：核验设备撤销与公钥绑定，执行 Noise_IK 握手并建立加密会话 `sid`；
* - `POST /api/e2ee/rpc`：按单会话串行互斥锁解密 RPC 信封、经内部分发器执行并加密返回；
* - `GET /api/e2ee/devices`、`POST /api/e2ee/devices/revoke`：查看已配对设备与立即撤销/恢复授权。
*/
const SESSION_CAP$1 = 32;
const SESSION_IDLE_MS = 1800 * 1e3;
const LAST_SEEN_THROTTLE_MS = 60 * 1e3;
const MAX_RPC_BODY_BYTES = 36 << 20;
const ALLOWED_INNER_METHODS = /* @__PURE__ */ new Set([
	"GET",
	"HEAD",
	"POST",
	"PATCH",
	"PUT",
	"DELETE"
]);
function createE2eeRoutes(deps) {
	const sessions = /* @__PURE__ */ new Map();
	const evictSession = (sid) => {
		const existing = sessions.get(sid);
		if (existing !== void 0) {
			sessions.delete(sid);
			existing.recvCipher.destroy();
			existing.sendCipher.destroy();
		}
	};
	const pruneSessions = (now) => {
		for (const [sid, entry] of sessions) if (now - entry.updatedAt > SESSION_IDLE_MS) evictSession(sid);
		while (sessions.size > SESSION_CAP$1) {
			const oldest = sessions.keys().next().value;
			if (oldest === void 0) break;
			evictSession(oldest);
		}
	};
	const evictDeviceSessions = (deviceId) => {
		let removed = 0;
		for (const [sid, entry] of [...sessions]) if (entry.deviceId === deviceId) {
			evictSession(sid);
			removed += 1;
		}
		return removed;
	};
	const isDeviceRevoked = (deviceId) => {
		return pairedDevices().find((d) => d.deviceId === deviceId)?.revoked === true;
	};
	const revokeDevice = (deviceId, revoked) => {
		const cleanId = deviceId.trim();
		if (cleanId === "") return {
			ok: false,
			error: "deviceId 不能为空"
		};
		const updated = setDeviceRevoked(cleanId, revoked);
		if (!updated.ok) return {
			ok: false,
			error: "未找到指定设备"
		};
		if (revoked) evictDeviceSessions(cleanId);
		return {
			ok: true,
			devices: updated.devices
		};
	};
	/** 单会话串行互斥锁：防止并发 RPC 乱序导致 Noise Nonce 失步。 */
	const withSessionMutex = async (entry, fn) => {
		let release;
		const prev = entry.chain;
		entry.chain = new Promise((resolve) => {
			release = resolve;
		});
		await prev;
		try {
			return await fn();
		} finally {
			release();
		}
	};
	const tryHandle = async (req, res, _url, path, method) => {
		if (path === "/api/e2ee/handshake" && method === "POST") {
			const body = await readJson(req, 64 * 1024);
			const deviceId = typeof body.deviceId === "string" ? body.deviceId.trim() : "";
			const deviceName = typeof body.deviceName === "string" ? body.deviceName.trim().slice(0, 64) : "";
			const pubKeyStr = typeof body.pubKey === "string" ? body.pubKey.trim() : "";
			const msg1Str = typeof body.msg1 === "string" ? body.msg1.trim() : "";
			if (deviceId === "" || deviceId.length > 128) {
				send(res, 400, { error: "deviceId 不合法" });
				return true;
			}
			let pubKeyBuf;
			let msg1Buf;
			try {
				pubKeyBuf = decodeBase64Flexible(pubKeyStr);
				msg1Buf = decodeBase64Flexible(msg1Str);
			} catch {
				send(res, 400, { error: "pubKey 或 msg1 不是有效的 Base64 编码" });
				return true;
			}
			if (pubKeyBuf.length !== 32 || msg1Buf.length < 96) {
				send(res, 400, { error: "pubKey 必须为 32 字节且 msg1 长度合法" });
				return true;
			}
			const canonicalPub = pubKeyBuf.toString("base64");
			const existing = pairedDevices().find((d) => d.deviceId === deviceId);
			if (existing !== void 0) {
				if (existing.revoked === true) {
					await record(deps.logFile, `403 E2EE handshake revoked device=${deviceId}`);
					send(res, 403, {
						error: "此设备已被电脑端撤销授权",
						code: "DEVICE_REVOKED"
					});
					return true;
				}
				let existingPubBuf = null;
				try {
					existingPubBuf = decodeBase64Flexible(existing.pubKey);
				} catch {
					existingPubBuf = null;
				}
				if (existingPubBuf === null || !keysEqual(existingPubBuf, pubKeyBuf)) {
					await record(deps.logFile, `403 E2EE handshake key-mismatch device=${deviceId}`);
					send(res, 403, {
						error: "设备公钥变更，请重新配对或先在电脑端移除旧设备",
						code: "DEVICE_KEY_MISMATCH"
					});
					return true;
				}
			}
			const hostId = resolveHostId();
			const { priv, pub } = resolveE2eeKeypair();
			const prologue = Buffer.from(`dsh-mobile-e2ee-v1:${hostId}:${deviceId}`, "utf8");
			let accepted;
			try {
				accepted = new NoiseResponder({
					localStaticPriv: priv,
					localStaticPub: pub,
					prologue
				}).accept(msg1Buf);
			} catch (err) {
				await record(deps.logFile, `401 E2EE handshake failed device=${deviceId}: ${err instanceof Error ? err.message : String(err)}`);
				send(res, 401, {
					error: "端到端加密握手失败",
					code: "E2EE_HANDSHAKE_FAILED"
				});
				return true;
			}
			if (!keysEqual(accepted.remoteStatic, pubKeyBuf)) {
				accepted.recvCipher.destroy();
				accepted.sendCipher.destroy();
				await record(deps.logFile, `403 E2EE handshake static-key-mismatch device=${deviceId}`);
				send(res, 403, {
					error: "设备公钥变更，请重新配对或先在电脑端移除旧设备",
					code: "DEVICE_KEY_MISMATCH"
				});
				return true;
			}
			const now = Date.now();
			upsertPairedDevice({
				deviceId,
				pubKey: canonicalPub,
				name: deviceName !== "" ? deviceName : existing?.name ?? "未命名设备",
				createdAt: existing?.createdAt ?? now,
				lastSeenAt: now,
				revoked: false
			});
			pruneSessions(now);
			while (sessions.size >= SESSION_CAP$1) {
				const oldest = sessions.keys().next().value;
				if (oldest === void 0) break;
				evictSession(oldest);
			}
			const sid = randomBytes(18).toString("base64url");
			sessions.set(sid, {
				sid,
				deviceId,
				recvCipher: accepted.recvCipher,
				sendCipher: accepted.sendCipher,
				updatedAt: now,
				lastPersistedSeenAt: now,
				chain: Promise.resolve()
			});
			await record(deps.logFile, `200 E2EE handshake device=${deviceId}`);
			send(res, 200, {
				ok: true,
				sid,
				hostId,
				msg2: accepted.msg2.toString("base64")
			});
			return true;
		}
		if (path === "/api/e2ee/rpc" && method === "POST") {
			const body = await readJson(req, MAX_RPC_BODY_BYTES);
			const sid = typeof body.sid === "string" ? body.sid.trim() : "";
			const ctStr = typeof body.ct === "string" ? body.ct.trim() : "";
			if (sid === "" || ctStr === "") {
				send(res, 400, { error: "sid 与 ct 不能为空" });
				return true;
			}
			pruneSessions(Date.now());
			const session = sessions.get(sid);
			if (session === void 0 || isDeviceRevoked(session.deviceId)) {
				if (session !== void 0) evictSession(sid);
				send(res, 401, {
					error: "加密会话已过期",
					code: "E2EE_SESSION_EXPIRED"
				});
				return true;
			}
			let ctBuf;
			try {
				ctBuf = decodeBase64Flexible(ctStr);
			} catch {
				send(res, 400, { error: "ct 不是有效的 Base64 编码" });
				return true;
			}
			await withSessionMutex(session, async () => {
				if (!sessions.has(sid) || isDeviceRevoked(session.deviceId)) {
					evictSession(sid);
					send(res, 401, {
						error: "加密会话已过期",
						code: "E2EE_SESSION_EXPIRED"
					});
					return;
				}
				let plainBuf;
				try {
					plainBuf = session.recvCipher.decrypt(ctBuf);
				} catch {
					evictSession(sid);
					await record(deps.logFile, `401 E2EE rpc decrypt failed device=${session.deviceId}`);
					send(res, 401, {
						error: "加密会话校验失败，请重新握手",
						code: "E2EE_SESSION_EXPIRED"
					});
					return;
				}
				let inner;
				try {
					const parsed = JSON.parse(plainBuf.toString("utf8"));
					if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) throw new Error("not an object");
					inner = parsed;
				} catch {
					send(res, 200, {
						ok: true,
						ct: session.sendCipher.encrypt(Buffer.from(JSON.stringify({
							status: 400,
							body: { error: "内部 RPC 负载必须是 JSON 对象" }
						}), "utf8")).toString("base64")
					});
					return;
				}
				const innerMethod = typeof inner.method === "string" ? inner.method.trim().toUpperCase() : "GET";
				const innerPath = typeof inner.path === "string" ? inner.path.trim() : "";
				const innerIdem = typeof inner.idem === "string" ? inner.idem.trim() : void 0;
				let result;
				if (!ALLOWED_INNER_METHODS.has(innerMethod) || !innerPath.startsWith("/")) result = {
					status: 400,
					body: { error: "内部请求 method 或 path 不合法" }
				};
				else if (innerPath === "/api/e2ee" || innerPath.startsWith("/api/e2ee/")) result = {
					status: 403,
					body: { error: "禁止递归调用 /api/e2ee/* 接口" }
				};
				else try {
					result = await deps.dispatchInternal({
						method: innerMethod,
						path: innerPath,
						body: inner.body,
						idem: innerIdem,
						outerReq: req
					});
				} catch (err) {
					result = {
						status: 500,
						body: { error: err instanceof Error ? err.message : String(err) }
					};
				}
				const doneNow = Date.now();
				session.updatedAt = doneNow;
				sessions.delete(sid);
				sessions.set(sid, session);
				if (doneNow - session.lastPersistedSeenAt >= LAST_SEEN_THROTTLE_MS) {
					session.lastPersistedSeenAt = doneNow;
					const currentDev = pairedDevices().find((d) => d.deviceId === session.deviceId);
					if (currentDev !== void 0 && currentDev.revoked !== true) upsertPairedDevice({
						...currentDev,
						lastSeenAt: doneNow
					});
				}
				const outPlain = Buffer.from(JSON.stringify({
					status: result.status,
					body: result.body
				}), "utf8");
				send(res, 200, {
					ok: true,
					ct: session.sendCipher.encrypt(outPlain).toString("base64")
				});
			});
			return true;
		}
		if (path === "/api/e2ee/devices" && method === "GET") {
			send(res, 200, {
				ok: true,
				hostId: resolveHostId(),
				e2eePub: resolveE2eeKeypair().pub,
				devices: pairedDevices()
			});
			return true;
		}
		if (path === "/api/e2ee/devices/revoke" && method === "POST") {
			const body = await readJson(req);
			const deviceId = typeof body.deviceId === "string" ? body.deviceId.trim() : "";
			if (deviceId === "" || typeof body.revoked !== "boolean") {
				send(res, 400, { error: "deviceId 必须非空且 revoked 必须为布尔值" });
				return true;
			}
			const resRevoke = revokeDevice(deviceId, body.revoked);
			if (!resRevoke.ok) {
				send(res, 404, { error: resRevoke.error });
				return true;
			}
			await record(deps.logFile, `200 E2EE device revoke device=${deviceId} revoked=${String(body.revoked)}`);
			send(res, 200, {
				ok: true,
				deviceId,
				revoked: body.revoked,
				devices: resRevoke.devices
			});
			return true;
		}
		return false;
	};
	const dispose = () => {
		for (const sid of [...sessions.keys()]) evictSession(sid);
	};
	return {
		tryHandle,
		revokeDevice,
		dispose
	};
}
//#endregion
//#region src/routes/backends.ts
/**
* 多 Agent 后端路由（Codex / Claude Code / OpenCode / Antigravity）：
* - `GET /api/backends` & `POST /api/backends/:id/toggle`：探测与开关；
* - `POST /api/sessions`（当 `backend !== 'dsh'`）：创建外部后端会话；
* - 所有带 `codex:` / `claude:` / `opencode:` / `antigravity:` 前缀的 `/api/sessions/:id/*` 请求：
*   统一转交对应驱动，复用相同 JSON 与 SSE `event: update` 契约，自动继承 E2EE 端到端加密。
*/
function parseImagesFromBody(body) {
	const raw = Array.isArray(body.images) ? body.images : [];
	const out = [];
	for (const item of raw) {
		if (!item || typeof item !== "object") continue;
		const o = item;
		const data = typeof o.data === "string" ? o.data : typeof o.base64 === "string" ? o.base64 : "";
		const mime = typeof o.mime === "string" ? o.mime : typeof o.mediaType === "string" ? o.mediaType : "image/jpeg";
		if (data.length > 0) out.push({
			mime,
			data,
			name: typeof o.name === "string" ? o.name : void 0
		});
	}
	return out;
}
function buildAskPayload(driver, rawId) {
	const ask = driver.getAsk(rawId).pending;
	if (!ask) return {
		active: [],
		mode: "phone"
	};
	return {
		mode: "phone",
		active: [{
			callId: ask.askId,
			id: ask.askId,
			state: "pending",
			synthetic: true,
			sessionId: ask.sessionId,
			createdAt: ask.createdAt,
			questions: ask.questions.map((q, idx) => ({
				id: `q${String(idx)}`,
				header: q.header,
				prompt: q.question,
				question: q.question,
				multiSelect: q.multiSelect === true,
				options: q.options.map((o) => ({
					label: o.label,
					description: o.description ?? ""
				}))
			}))
		}]
	};
}
function createBackendRoutes(deps) {
	const activeStreamClosers = /* @__PURE__ */ new Set();
	const externalQueues = /* @__PURE__ */ new Map();
	const queueSubscribers = /* @__PURE__ */ new Map();
	const drainingSessions = /* @__PURE__ */ new Set();
	const recentIdemKeys = /* @__PURE__ */ new Map();
	const inflightIdemPromises = /* @__PURE__ */ new Map();
	let queueDrainTimer = null;
	const publicQueueView = (sessionId) => {
		return (externalQueues.get(sessionId) ?? []).map((it, idx) => ({
			id: it.id,
			text: it.text,
			at: it.at,
			index: idx,
			images: it.images.length > 0 ? it.images.map((im, i) => {
				const mediaType = im.mime || "image/jpeg";
				const thumb = i < 4 && im.data && im.data.length <= 22e4 ? `data:${mediaType};base64,${im.data}` : void 0;
				return {
					mediaType,
					name: im.name || `image-${String(i + 1)}`,
					...thumb ? { thumb } : {}
				};
			}) : void 0
		}));
	};
	const queueFingerprint = (sessionId) => {
		const list = externalQueues.get(sessionId) ?? [];
		if (list.length === 0) return "";
		return list.map((it) => `${it.id}:${it.text}:${String(it.images.length)}`).join(",");
	};
	const notifyQueueChanged = (sessionId) => {
		const subs = queueSubscribers.get(sessionId);
		if (!subs) return;
		for (const fn of subs) try {
			fn();
		} catch {}
	};
	const pruneQueueTimerIfIdle = () => {
		if (externalQueues.size === 0 && queueDrainTimer !== null) {
			clearInterval(queueDrainTimer);
			queueDrainTimer = null;
		}
	};
	const drainQueueFor = async (sessionId) => {
		if (drainingSessions.has(sessionId)) return;
		const list = externalQueues.get(sessionId);
		if (!list || list.length === 0) {
			externalQueues.delete(sessionId);
			pruneQueueTimerIfIdle();
			return;
		}
		const resolved = deps.registry.resolveBySessionId(sessionId);
		if (resolved.backend === "dsh" || !resolved.driver || !deps.registry.isEnabled(resolved.backend)) return;
		if (resolved.driver.isRunning(resolved.rawId)) return;
		drainingSessions.add(sessionId);
		try {
			await withSessionLock(sessionId, async () => {
				const cur = externalQueues.get(sessionId);
				if (!cur || cur.length === 0) return;
				if (resolved.driver.isRunning(resolved.rawId)) return;
				const next = cur.shift();
				if (cur.length === 0) externalQueues.delete(sessionId);
				notifyQueueChanged(sessionId);
				try {
					await resolved.driver.sendMessage(resolved.rawId, next.text, {
						images: next.images,
						model: next.model,
						cwd: next.cwd
					});
					await record(deps.logFile, `200 QUEUE drain external session=${sessionId} id=${next.id}`);
				} catch (err) {
					const msg = err instanceof Error ? err.message : String(err);
					await record(deps.logFile, `500 QUEUE drain failed session=${sessionId} id=${next.id} :: ${msg}`);
					if (/正在运行|running/i.test(msg)) {
						const back = externalQueues.get(sessionId) ?? [];
						back.unshift(next);
						externalQueues.set(sessionId, back);
						notifyQueueChanged(sessionId);
					}
				}
			});
		} finally {
			drainingSessions.delete(sessionId);
			pruneQueueTimerIfIdle();
		}
	};
	const ensureQueueDrainTimer = () => {
		if (queueDrainTimer !== null) return;
		queueDrainTimer = setInterval(() => {
			if (externalQueues.size === 0) {
				pruneQueueTimerIfIdle();
				return;
			}
			for (const sid of Array.from(externalQueues.keys())) drainQueueFor(sid);
		}, 900);
		queueDrainTimer.unref?.();
	};
	const enqueueExternal = (sessionId, item) => {
		const list = externalQueues.get(sessionId) ?? [];
		if (item.idemKey) {
			const existing = list.find((x) => x.idemKey === item.idemKey);
			if (existing) return existing;
		}
		const created = {
			id: `extq-${randomUUID().slice(0, 8)}`,
			at: Date.now(),
			text: item.text,
			images: item.images,
			model: item.model,
			cwd: item.cwd,
			idemKey: item.idemKey
		};
		list.push(created);
		externalQueues.set(sessionId, list);
		ensureQueueDrainTimer();
		notifyQueueChanged(sessionId);
		return created;
	};
	const subscribeQueue = (sessionId, fn) => {
		let set = queueSubscribers.get(sessionId);
		if (!set) {
			set = /* @__PURE__ */ new Set();
			queueSubscribers.set(sessionId, set);
		}
		set.add(fn);
		return () => {
			const s = queueSubscribers.get(sessionId);
			if (!s) return;
			s.delete(fn);
			if (s.size === 0) queueSubscribers.delete(sessionId);
		};
	};
	const streamExternalSession = async (res, sessionId, rawId, driver, limit) => {
		res.writeHead(200, {
			"content-type": "text/event-stream; charset=utf-8",
			"cache-control": "no-cache, no-transform",
			connection: "keep-alive",
			"x-accel-buffering": "no"
		});
		let closed = false;
		const writeSse = (chunk) => {
			if (closed || res.writableEnded || res.destroyed) return;
			try {
				res.write(chunk);
			} catch {
				cleanup();
			}
		};
		let baseMessages = [];
		let liveAssistant = null;
		let tasks = [];
		let context = null;
		let stats = null;
		let running = driver.isRunning(rawId);
		let lastErr = null;
		let lastPushedFp = "";
		let pollBusy = false;
		const buildSnapshotFingerprint = (merged, isRunning) => {
			const tail = merged.length > 0 ? merged[merged.length - 1] : void 0;
			const toolsSig = tail?.tools ? tail.tools.map((t) => t.status === "run" ? `${t.id}:${t.name}:${t.status}:${t.summary.slice(-36)}` : `${t.id}:${t.name}:${t.status}:${String(t.summary.length)}`).join(",") : "";
			const turnSig = tail?.turn ? `${tail.turn.status}:${String(tail.turn.tokensOut)}` : "";
			const ask = driver.getAsk(rawId).pending;
			return [
				String(merged.length),
				isRunning ? "1" : "0",
				String(tail?.seq ?? 0),
				tail?.role ?? "",
				String(tail?.text.length ?? 0),
				tail?.text.slice(-48) ?? "",
				String(tail?.thinking?.length ?? 0),
				tail?.thinking?.slice(-48) ?? "",
				toolsSig,
				turnSig,
				ask?.askId ?? "",
				lastErr?.text ?? "",
				taskStepsFingerprint(tasks),
				queueFingerprint(sessionId),
				contextUsageFingerprint(context),
				stats ? `${String(stats.turns)}:${String(stats.steps)}:${String(stats.tokens.outputTokens)}` : ""
			].join("|");
		};
		const loadBase = async () => {
			try {
				const resMsg = await driver.getMessages(rawId, { limit });
				const nextMsgs = resMsg.messages.map((m, idx) => ({
					...m,
					seq: m.seq || idx + 1
				}));
				const prevTail = baseMessages.length > 0 ? baseMessages[baseMessages.length - 1] : void 0;
				const nextTail = nextMsgs.length > 0 ? nextMsgs[nextMsgs.length - 1] : void 0;
				if (!((resMsg.running || running) && prevTail !== void 0 && nextTail !== void 0 && (nextTail.seq < prevTail.seq || nextTail.seq === prevTail.seq && nextTail.role === prevTail.role && prevTail.text.length > 0 && nextTail.text.length === 0))) baseMessages = nextMsgs;
				running = resMsg.running;
				if (Array.isArray(resMsg.tasks)) tasks = resMsg.tasks;
				if (resMsg.context !== void 0) context = resMsg.context ?? null;
				if (resMsg.stats !== void 0) stats = resMsg.stats ?? null;
				if (!running && (externalQueues.get(sessionId)?.length ?? 0) > 0) drainQueueFor(sessionId);
			} catch {}
		};
		const pushSnapshot = (force = false) => {
			let merged;
			if (liveAssistant) {
				const lastBase = baseMessages.length > 0 ? baseMessages[baseMessages.length - 1] : void 0;
				if (lastBase && lastBase.role === "assistant" && liveAssistant.seq <= lastBase.seq + 1 && (lastBase.text !== "" && (liveAssistant.text.startsWith(lastBase.text) || lastBase.text.startsWith(liveAssistant.text)) || lastBase.text === "" && (lastBase.thinking || lastBase.tools && lastBase.tools.length > 0))) {
					const combined = {
						...lastBase,
						text: liveAssistant.text.length >= lastBase.text.length ? liveAssistant.text : lastBase.text,
						thinking: (liveAssistant.thinking?.length ?? 0) >= (lastBase.thinking?.length ?? 0) ? liveAssistant.thinking : lastBase.thinking,
						tools: (liveAssistant.tools?.length ?? 0) >= (lastBase.tools?.length ?? 0) ? liveAssistant.tools : lastBase.tools
					};
					merged = [...baseMessages.slice(0, -1), combined];
				} else merged = [...baseMessages, liveAssistant];
			} else merged = [...baseMessages];
			const fp = buildSnapshotFingerprint(merged, running);
			if (!force && fp === lastPushedFp) return;
			lastPushedFp = fp;
			const total = merged.length > 0 ? Math.max(merged.length, merged[merged.length - 1]?.seq ?? merged.length) : 0;
			const windowMsgs = merged.slice(-40);
			const payload = {
				ok: true,
				sessionId,
				total,
				firstSeq: windowMsgs.length > 0 ? windowMsgs[0]?.seq ?? 1 : 1,
				lastSeq: merged.length > 0 ? merged[merged.length - 1]?.seq ?? merged.length : 0,
				messages: windowMsgs,
				lastTurn: running ? null : lastErr ? "error" : driver.getLastTurnStatus?.(rawId) ?? "completed",
				lastErr,
				running,
				context,
				stats,
				plan: {
					active: false,
					pending: false
				},
				queue: publicQueueView(sessionId),
				questions: buildAskPayload(driver, rawId),
				tasks
			};
			writeSse(`event: update\ndata: ${JSON.stringify(payload)}\n\n`);
		};
		const ensureLive = () => {
			if (!liveAssistant) liveAssistant = {
				seq: (baseMessages.length > 0 ? baseMessages[baseMessages.length - 1].seq : 0) + 1,
				role: "assistant",
				text: "",
				thinking: "",
				tools: [],
				time: Date.now()
			};
			return liveAssistant;
		};
		let flushTimer = null;
		const scheduleFlush = () => {
			if (flushTimer || closed) return;
			flushTimer = setTimeout(() => {
				flushTimer = null;
				pushSnapshot();
			}, 120);
		};
		const onEvent = (ev) => {
			if (closed) return;
			if (ev.type === "status") {
				running = ev.running === true;
				if (running) {
					lastErr = null;
					loadBase().then(() => pushSnapshot());
				} else pushSnapshot();
				return;
			}
			if (ev.type === "delta" && ev.text) {
				running = true;
				const a = ensureLive();
				a.text += ev.text;
				scheduleFlush();
				return;
			}
			if (ev.type === "thinking" && ev.thinking) {
				running = true;
				const a = ensureLive();
				a.thinking = (a.thinking ?? "") + ev.thinking;
				scheduleFlush();
				return;
			}
			if (ev.type === "tool") {
				running = true;
				const a = ensureLive();
				if (!a.tools) a.tools = [];
				const tid = ev.toolId || `t-${a.tools.length}`;
				const st = ev.toolStatus === "error" ? "err" : ev.toolStatus === "done" ? "ok" : "run";
				const summary = (ev.toolInput || ev.toolOutput || ev.toolName || "tool").slice(0, 200);
				const existing = a.tools.find((t) => t.id === tid);
				if (existing) {
					if (ev.toolName) existing.name = ev.toolName;
					if (summary) existing.summary = summary;
					existing.status = st;
				} else a.tools.push({
					id: tid,
					name: ev.toolName || "tool",
					summary,
					status: st
				});
				pushSnapshot();
				return;
			}
			if (ev.type === "tasks" && Array.isArray(ev.tasks)) {
				tasks = ev.tasks;
				pushSnapshot();
				return;
			}
			if (ev.type === "ask") {
				pushSnapshot();
				return;
			}
			if (ev.type === "error" && ev.error) {
				lastErr = {
					code: "backend_error",
					text: ev.error,
					time: Date.now()
				};
				pushSnapshot();
				return;
			}
			if (ev.type === "done") {
				running = false;
				const finalLive = liveAssistant;
				liveAssistant = null;
				loadBase().then(() => {
					if (finalLive && finalLive.text.trim() !== "" && (baseMessages.length === 0 || baseMessages[baseMessages.length - 1]?.role !== "assistant")) baseMessages = [...baseMessages, {
						...finalLive,
						seq: baseMessages.length + 1
					}];
					pushSnapshot();
					if ((externalQueues.get(sessionId)?.length ?? 0) > 0) drainQueueFor(sessionId);
				});
			}
		};
		const unsubscribe = driver.subscribe(rawId, onEvent);
		const unsubscribeQueue = subscribeQueue(sessionId, () => {
			if (!closed) pushSnapshot(false);
		});
		const pollIntervalMs = driver.id === "antigravity" ? 650 : driver.id === "openclaw" || driver.id === "zcode" ? 1500 : driver.id === "claude" ? 2500 : 0;
		const pollTimer = pollIntervalMs > 0 ? setInterval(() => {
			if (closed || pollBusy || liveAssistant !== null) return;
			pollBusy = true;
			loadBase().then(() => pushSnapshot(false)).finally(() => {
				pollBusy = false;
			});
		}, pollIntervalMs) : null;
		const pingTimer = setInterval(() => {
			writeSse(": ping\n\n");
		}, 15e3);
		const cleanup = () => {
			if (closed) return;
			closed = true;
			if (flushTimer) {
				clearTimeout(flushTimer);
				flushTimer = null;
			}
			if (pollTimer) clearInterval(pollTimer);
			clearInterval(pingTimer);
			unsubscribe();
			unsubscribeQueue();
			activeStreamClosers.delete(cleanup);
			try {
				if (!res.writableEnded) res.end();
			} catch {}
		};
		activeStreamClosers.add(cleanup);
		res.on("close", cleanup);
		res.on("error", cleanup);
		await loadBase();
		pushSnapshot(true);
	};
	const tryHandle = async (req, res, url, path, method) => {
		if (path === "/api/backends" && method === "GET") {
			const refresh = url.searchParams.get("refresh") === "1";
			send(res, 200, {
				ok: true,
				backends: await deps.registry.listBackendInfos(refresh),
				templates: deps.registry.listTemplates()
			});
			return true;
		}
		if (path === "/api/backends/templates" && method === "GET") {
			send(res, 200, {
				ok: true,
				templates: deps.registry.listTemplates()
			});
			return true;
		}
		if (path === "/api/backends/custom" && method === "POST") {
			const body = await readJson(req);
			const id = typeof body.id === "string" ? body.id : "";
			const label = typeof body.label === "string" ? body.label : "";
			const command = typeof body.command === "string" ? body.command : "";
			const args = Array.isArray(body.args) ? parseCliArgsInput(body.args) : parseCliArgsInput(body.argsText);
			const autoApprove = body.autoApprove === true;
			const templateId = typeof body.templateId === "string" ? body.templateId.trim() : void 0;
			const backend = await deps.registry.upsertCustomBackend({
				id,
				label,
				command,
				args,
				autoApprove,
				templateId,
				enableNow: body.enableNow !== false
			});
			await record(deps.logFile, `200 BACKEND upsert custom id=${backend.id} cmd=${command}`);
			send(res, 200, {
				ok: true,
				backend
			});
			return true;
		}
		const delCustomMatch = /^\/api\/backends\/custom\/([a-z][a-z0-9_-]{1,31})(?:\/delete)?$/.exec(path);
		if (delCustomMatch && (method === "DELETE" || method === "POST")) {
			const id = delCustomMatch[1];
			if (!deps.registry.removeCustomBackend(id)) {
				send(res, 404, { error: `未找到自定义引擎: ${id}` });
				return true;
			}
			await record(deps.logFile, `200 BACKEND delete custom id=${id}`);
			send(res, 200, {
				ok: true,
				id
			});
			return true;
		}
		const toggleMatch = /^\/api\/backends\/([a-z][a-z0-9_-]{1,31})\/toggle$/.exec(path);
		if (toggleMatch && method === "POST") {
			const id = toggleMatch[1];
			const want = (await readJson(req)).enabled === true;
			const backend = await deps.registry.toggle(id, want);
			await record(deps.logFile, `200 BACKEND toggle ${id}=${String(want)}`);
			send(res, 200, {
				ok: true,
				backend
			});
			return true;
		}
		const pluginMatch = /^\/api\/backends\/([a-z][a-z0-9_-]{1,31})\/plugin(?:\/(install|uninstall|config))?$/.exec(path);
		if (pluginMatch) {
			if (!deps.pluginManager) {
				send(res, 501, { error: "配套插件管理模块尚未就绪" });
				return true;
			}
			const id = pluginMatch[1];
			const act = pluginMatch[2] ?? "";
			if (act === "" && method === "GET") {
				send(res, 200, {
					ok: true,
					plugin: deps.pluginManager.getPluginInfo(id)
				});
				return true;
			}
			if (act === "install" && method === "POST") {
				const plugin = deps.pluginManager.installPlugin(id);
				const backend = await deps.registry.infoOf(id, false);
				await record(deps.logFile, `200 PLUGIN install backend=${id}`);
				send(res, 200, {
					ok: true,
					plugin,
					backend
				});
				return true;
			}
			if (act === "uninstall" && method === "POST") {
				const plugin = deps.pluginManager.uninstallPlugin(id);
				const backend = await deps.registry.infoOf(id, false);
				await record(deps.logFile, `200 PLUGIN uninstall backend=${id}`);
				send(res, 200, {
					ok: true,
					plugin,
					backend
				});
				return true;
			}
			if (act === "config" && method === "POST") {
				const body = await readJson(req);
				const plugin = deps.pluginManager.configurePlugin(id, {
					remoteApproval: typeof body.remoteApproval === "boolean" ? body.remoteApproval : void 0,
					enabled: typeof body.enabled === "boolean" ? body.enabled : void 0
				});
				const backend = await deps.registry.infoOf(id, false);
				await record(deps.logFile, `200 PLUGIN config backend=${id} remoteApproval=${String(plugin.remoteApproval)}`);
				send(res, 200, {
					ok: true,
					plugin,
					backend
				});
				return true;
			}
		}
		if (path === "/api/sessions" && method === "POST") {
			const body = await readJson(req);
			const backendRaw = typeof body.backend === "string" ? body.backend.trim().toLowerCase() : "dsh";
			if (backendRaw === "" || backendRaw === "dsh") {
				req.__parsedBody = body;
				return false;
			}
			const id = backendRaw;
			const driver = deps.registry.getExternal(id);
			if (!driver) {
				send(res, 400, { error: `不支持的后端类型: ${backendRaw}` });
				return true;
			}
			if (!deps.registry.isEnabled(id)) {
				send(res, 403, { error: `${driver.label} 后端尚未开启，请先在「设置 -> Agent 引擎与协作」中开启` });
				return true;
			}
			const cwd = typeof body.cwd === "string" ? body.cwd.trim() : "";
			const title = typeof body.title === "string" ? body.title.trim() : void 0;
			const model = typeof body.model === "string" ? body.model.trim() : void 0;
			const created = await driver.createSession(cwd, {
				title,
				model
			});
			await record(deps.logFile, `200 POST create external session=${created.id}`);
			send(res, 200, {
				ok: true,
				sessionId: created.id,
				backend: id,
				session: created
			});
			return true;
		}
		if (path === "/api/models" && method === "GET") {
			const sidParam = (url.searchParams.get("sessionId") ?? "").trim();
			if (sidParam !== "") {
				const resolvedM = deps.registry.resolveBySessionId(sidParam);
				if (resolvedM.backend !== "dsh" && resolvedM.driver) {
					const list = await resolvedM.driver.listModels();
					const msgInfo = await resolvedM.driver.getMessages(resolvedM.rawId, { limit: 1 }).catch(() => null);
					const curModel = msgInfo?.model ?? "";
					const curEffort = msgInfo?.reasoningEffort ?? "";
					send(res, 200, {
						ok: true,
						sessionId: sidParam,
						catalog: {
							current: curModel ? {
								provider: resolvedM.backend,
								model: curModel,
								reasoningEffort: curEffort
							} : null,
							routable: true,
							groups: list.length > 0 ? [{
								id: resolvedM.backend,
								name: resolvedM.driver.label,
								models: list.map((m) => ({
									id: m.id,
									name: m.name,
									description: m.description ?? "",
									efforts: m.efforts ?? [],
									defaultEffort: m.defaultEffort ?? ""
								}))
							}] : [],
							failures: []
						}
					});
					return true;
				}
			}
			return false;
		}
		if (path === "/api/permissions" && method === "GET") {
			const sidParam = (url.searchParams.get("sessionId") ?? "").trim();
			if (sidParam !== "") {
				const resolvedP = deps.registry.resolveBySessionId(sidParam);
				if (resolvedP.backend !== "dsh" && resolvedP.driver) {
					send(res, 200, {
						ok: true,
						current: "",
						presets: []
					});
					return true;
				}
			}
			return false;
		}
		const sessMatch = /^\/api\/sessions\/([^/]+)(?:\/(.+))?$/.exec(path);
		if (!sessMatch) return false;
		const sessionId = decodeURIComponent(sessMatch[1]);
		const sub = sessMatch[2] ?? "";
		const resolved = deps.registry.resolveBySessionId(sessionId);
		if (resolved.backend === "dsh" || !resolved.driver) return false;
		const driver = resolved.driver;
		const rawId = resolved.rawId;
		if (!deps.registry.isEnabled(resolved.backend)) {
			send(res, 403, { error: `${driver.label} 后端已关闭` });
			return true;
		}
		if (sub === "messages" && method === "GET") {
			const limitRaw = Number(url.searchParams.get("limit") ?? "50");
			const limit = Number.isFinite(limitRaw) && limitRaw > 0 ? Math.min(limitRaw, 500) : 50;
			const sinceRaw = url.searchParams.get("since");
			const since = sinceRaw !== null && sinceRaw !== "" ? Number(sinceRaw) : NaN;
			const beforeRaw = url.searchParams.get("before");
			const before = beforeRaw !== null && beforeRaw !== "" ? Number(beforeRaw) : NaN;
			const compact = url.searchParams.get("compact") === "1";
			const needAll = Number.isFinite(before) && before > 0;
			const data = await driver.getMessages(rawId, {
				limit: needAll ? 0 : limit,
				compact
			});
			const allMsgs = data.messages.map((m, idx) => ({
				...m,
				seq: m.seq || idx + 1
			}));
			let msgs;
			let hasMore = data.hasMore;
			if (Number.isFinite(since) && since >= 0) msgs = allMsgs.filter((m) => m.seq > since);
			else if (needAll) {
				const older = allMsgs.filter((m) => m.seq < before);
				msgs = older.slice(-limit);
				hasMore = older.length > msgs.length;
			} else msgs = allMsgs;
			const firstSeq = msgs.length > 0 ? msgs[0]?.seq ?? 1 : allMsgs.length > 0 ? allMsgs[0]?.seq ?? 1 : 1;
			const lastSeq = allMsgs.length > 0 ? allMsgs[allMsgs.length - 1]?.seq ?? allMsgs.length : 0;
			send(res, 200, {
				ok: true,
				sessionId,
				backend: resolved.backend,
				capabilities: driver.capabilities,
				total: data.total,
				firstSeq,
				lastSeq,
				hasMore,
				messages: msgs,
				running: data.running,
				model: data.model ? {
					provider: resolved.backend,
					model: data.model,
					reasoningEffort: data.reasoningEffort ?? ""
				} : null,
				cwd: data.cwd ?? "",
				context: data.context ?? null,
				stats: data.stats ?? null,
				plan: {
					active: false,
					pending: false
				},
				queue: publicQueueView(sessionId),
				questions: buildAskPayload(driver, rawId),
				tasks: data.tasks ?? [],
				lastTurn: data.running ? null : driver.getLastTurnStatus?.(rawId) ?? "completed",
				lastErr: null
			});
			return true;
		}
		if ((sub === "messages" || sub === "send" || sub === "outbox") && method === "POST") {
			const body = await readJson(req, MAX_UPLOAD_BYTES);
			const rawText = typeof body.text === "string" ? body.text : typeof body.content === "string" ? body.content : "";
			const images = parseImagesFromBody(body);
			const rawFiles = Array.isArray(body.files) ? body.files : [];
			if (isFreeCloudRelayRequest(req) && (images.length > 0 || rawFiles.length > 0)) {
				send(res, 403, freeRelayMediaBlockedPayload());
				return true;
			}
			const savedFiles = rawFiles.length > 0 ? await saveMobileFiles(rawFiles, false) : {
				saved: [],
				bytes: 0,
				text: ""
			};
			const text = savedFiles.text !== "" ? rawText.trim() !== "" ? `${rawText.trim()}\n\n${savedFiles.text}` : savedFiles.text : rawText;
			if (text.trim() === "" && images.length === 0) {
				send(res, 400, { error: "消息内容不能为空" });
				return true;
			}
			const model = typeof body.model === "string" ? body.model.trim() : void 0;
			const cwd = typeof body.cwd === "string" ? body.cwd.trim() : void 0;
			const mode = body.mode === "steer" ? "steer" : "queue";
			const idemKey = String(req.headers["idempotency-key"] ?? "").trim();
			const partsCount = (text.trim() !== "" ? 1 : 0) + images.length + savedFiles.saved.length;
			const fullIdemKey = idemKey !== "" ? `${sessionId}|${idemKey}` : "";
			if (fullIdemKey !== "") {
				const now = Date.now();
				for (const [k, ts] of recentIdemKeys.entries()) if (now - ts > 5 * 6e4) recentIdemKeys.delete(k);
				if (recentIdemKeys.has(fullIdemKey)) {
					send(res, 200, {
						ok: true,
						deduplicated: true,
						queue: publicQueueView(sessionId),
						parts: partsCount
					});
					return true;
				}
				const existingInflight = inflightIdemPromises.get(fullIdemKey);
				if (existingInflight) {
					send(res, 200, {
						...await existingInflight,
						deduplicated: true
					});
					return true;
				}
			}
			const workPromise = withSessionLock(sessionId, async () => {
				if (fullIdemKey !== "" && recentIdemKeys.has(fullIdemKey)) return {
					ok: true,
					deduplicated: true,
					queue: publicQueueView(sessionId),
					parts: partsCount
				};
				const runningNow = driver.isRunning(rawId);
				if (runningNow && mode !== "steer") {
					const item = enqueueExternal(sessionId, {
						text,
						images,
						model,
						cwd,
						idemKey: idemKey || void 0
					});
					if (fullIdemKey !== "") recentIdemKeys.set(fullIdemKey, Date.now());
					return {
						ok: true,
						queued: true,
						mode: "queue",
						item: item.id,
						queue: publicQueueView(sessionId),
						parts: partsCount
					};
				}
				if (runningNow && mode === "steer") {
					await driver.abort(rawId).catch(() => false);
					await new Promise((r) => setTimeout(r, 220));
				}
				const result = await driver.sendMessage(rawId, text, {
					images,
					model,
					cwd
				});
				if (fullIdemKey !== "") recentIdemKeys.set(fullIdemKey, Date.now());
				return {
					...result,
					mode,
					queue: publicQueueView(sessionId),
					parts: partsCount
				};
			});
			if (fullIdemKey !== "") inflightIdemPromises.set(fullIdemKey, workPromise);
			let outcome;
			try {
				outcome = await workPromise;
			} finally {
				if (fullIdemKey !== "" && inflightIdemPromises.get(fullIdemKey) === workPromise) inflightIdemPromises.delete(fullIdemKey);
			}
			await record(deps.logFile, `200 POST ${sub} external session=${sessionId} queued=${String("queued" in outcome && outcome.queued === true)} imgs=${String(images.length)}`);
			send(res, 200, outcome);
			return true;
		}
		if (sub === "queue" && method === "GET") {
			send(res, 200, {
				ok: true,
				sessionId,
				queue: publicQueueView(sessionId)
			});
			return true;
		}
		if (sub === "queue" && method === "POST") {
			const body = await readJson(req, MAX_UPLOAD_BYTES);
			const text = typeof body.text === "string" ? body.text.trim() : "";
			const images = parseImagesFromBody(body);
			if (text === "" && images.length === 0) {
				send(res, 400, { error: "text is empty" });
				return true;
			}
			const item = enqueueExternal(sessionId, {
				text,
				images
			});
			if (!driver.isRunning(rawId)) drainQueueFor(sessionId);
			send(res, 200, {
				ok: true,
				sessionId,
				item: item.id,
				queue: publicQueueView(sessionId)
			});
			return true;
		}
		if (sub === "queue/reorder" && method === "POST") {
			const body = await readJson(req);
			const wanted = Array.isArray(body.ids) ? body.ids.map((x) => String(x)) : [];
			await withSessionLock(sessionId, async () => {
				const list = externalQueues.get(sessionId) ?? [];
				const byId = /* @__PURE__ */ new Map();
				for (const it of list) byId.set(it.id, it);
				const reordered = [];
				const seen = /* @__PURE__ */ new Set();
				for (const id of wanted) {
					const hit = byId.get(id);
					if (hit && !seen.has(id)) {
						reordered.push(hit);
						seen.add(id);
					}
				}
				for (const it of list) if (!seen.has(it.id)) reordered.push(it);
				if (reordered.length > 0) externalQueues.set(sessionId, reordered);
				else externalQueues.delete(sessionId);
				notifyQueueChanged(sessionId);
			});
			send(res, 200, {
				ok: true,
				sessionId,
				queue: publicQueueView(sessionId)
			});
			return true;
		}
		const extQueueItemMatch = /^queue\/([^/]+)(?:\/(drop|fire|edit))?$/.exec(sub);
		if (extQueueItemMatch) {
			const itemId = decodeURIComponent(extQueueItemMatch[1]);
			const suffix = extQueueItemMatch[2] ?? "";
			const action = suffix === "drop" || suffix === "" && method === "DELETE" ? "drop" : suffix === "edit" || suffix === "" && method === "PATCH" ? "edit" : suffix === "fire" && method === "POST" ? "fire" : "";
			if (action !== "") {
				let editText = "";
				if (action === "edit") {
					const body = await readJson(req);
					editText = typeof body.text === "string" ? body.text.trim() : "";
					if (editText === "") {
						send(res, 400, { error: "text is empty" });
						return true;
					}
				}
				const resObj = await withSessionLock(sessionId, async () => {
					const list = externalQueues.get(sessionId) ?? [];
					const idx = list.findIndex((it) => it.id === itemId);
					if (idx < 0) return { found: false };
					if (action === "drop") {
						list.splice(idx, 1);
						if (list.length === 0) externalQueues.delete(sessionId);
						notifyQueueChanged(sessionId);
						pruneQueueTimerIfIdle();
						return {
							found: true,
							dropped: true
						};
					}
					if (action === "edit") {
						list[idx].text = editText;
						notifyQueueChanged(sessionId);
						return {
							found: true,
							edited: true
						};
					}
					const picked = list.splice(idx, 1)[0];
					if (list.length === 0) externalQueues.delete(sessionId);
					notifyQueueChanged(sessionId);
					pruneQueueTimerIfIdle();
					if (driver.isRunning(rawId)) {
						await driver.abort(rawId).catch(() => false);
						await new Promise((r) => setTimeout(r, 220));
					}
					await driver.sendMessage(rawId, picked.text, {
						images: picked.images,
						model: picked.model,
						cwd: picked.cwd
					});
					return {
						found: true,
						fired: true
					};
				});
				if (!resObj.found) {
					send(res, 409, {
						error: "queue item is no longer pending",
						queue: publicQueueView(sessionId)
					});
					return true;
				}
				await record(deps.logFile, `200 QUEUE ${action} external session=${sessionId} id=${itemId}`);
				send(res, 200, {
					ok: true,
					sessionId,
					item: itemId,
					...resObj,
					queue: publicQueueView(sessionId)
				});
				return true;
			}
		}
		if (sub === "stream/sign" && method === "POST") {
			const exp = String(Math.floor(Date.now() / 1e3) + deps.sigTtlSec);
			send(res, 200, {
				ok: true,
				e: exp,
				sig: deps.sigOf("stream", sessionId, exp)
			});
			return true;
		}
		if (sub === "stream" && method === "GET") {
			const limit = Number(url.searchParams.get("limit") ?? "50");
			await streamExternalSession(res, sessionId, rawId, driver, Number.isFinite(limit) && limit > 0 ? limit : 50);
			return true;
		}
		if ((sub === "abort" || sub === "stop") && method === "POST") {
			await driver.abort(rawId);
			send(res, 200, {
				ok: true,
				accepted: true
			});
			return true;
		}
		if (sub === "ask" && method === "GET") {
			send(res, 200, {
				ok: true,
				...buildAskPayload(driver, rawId)
			});
			return true;
		}
		if ((sub === "ask" || sub === "questions/answer") && method === "POST") {
			const body = await readJson(req);
			const askId = typeof body.callId === "string" ? body.callId : typeof body.askId === "string" ? body.askId : typeof body.id === "string" ? body.id : "";
			const answers = {};
			if (Array.isArray(body.answers)) for (const item of body.answers) {
				if (!item || typeof item !== "object") continue;
				const a = item;
				const qid = typeof a.id === "string" ? a.id : "q0";
				const sel = Array.isArray(a.selected) && a.selected.length > 0 ? String(a.selected[0]) : "";
				const txt = typeof a.text === "string" ? a.text : "";
				answers[qid] = sel || txt;
			}
			else if (body.answers && typeof body.answers === "object") for (const [k, v] of Object.entries(body.answers)) answers[k] = typeof v === "string" ? v : Array.isArray(v) ? String(v[0] ?? "") : String(v ?? "");
			const ok = await driver.answerAsk(rawId, askId, answers);
			send(res, ok ? 200 : 404, ok ? { ok: true } : { error: "未找到待处理的审批请求" });
			return true;
		}
		if (sub === "models" && method === "GET") {
			const list = await driver.listModels();
			const msgInfo = await driver.getMessages(rawId, { limit: 1 }).catch(() => null);
			const curModel = msgInfo?.model ?? "";
			const curEffort = msgInfo?.reasoningEffort ?? "";
			send(res, 200, {
				ok: true,
				current: curModel ? {
					provider: resolved.backend,
					model: curModel,
					reasoningEffort: curEffort
				} : null,
				catalog: list.length > 0 ? [{
					id: resolved.backend,
					name: driver.label,
					models: list.map((m) => ({
						id: m.id,
						name: m.name,
						provider: m.provider,
						description: m.description ?? "",
						efforts: m.efforts ?? [],
						defaultEffort: m.defaultEffort ?? ""
					}))
				}] : []
			});
			return true;
		}
		if (sub === "model" && method === "POST") {
			const body = await readJson(req);
			const model = typeof body.model === "string" ? body.model.trim() : "";
			const reasoningEffort = typeof body.reasoningEffort === "string" ? body.reasoningEffort.trim() : "";
			if (!driver.setModel || !model) {
				send(res, 400, { error: `${driver.label} 暂不支持运行时切换模型` });
				return true;
			}
			await driver.listModels().catch(() => []);
			if (!await driver.setModel(rawId, model, reasoningEffort || void 0)) {
				send(res, 400, { error: `${driver.label} 暂不支持运行时切换模型` });
				return true;
			}
			await record(deps.logFile, `200 POST model external session=${sessionId} model=${model} effort=${reasoningEffort || "-"}`);
			send(res, 200, {
				ok: true,
				model: {
					provider: resolved.backend,
					model,
					reasoningEffort
				}
			});
			return true;
		}
		if (sub === "commands" && method === "GET") {
			send(res, 200, {
				ok: true,
				commands: driver.capabilities.compact ? [{
					name: "compact",
					description: "压缩当前会话上下文窗口",
					section: "commands"
				}] : []
			});
			return true;
		}
		if (sub === "commands/execute" && method === "POST") {
			const body = await readJson(req);
			const line = typeof body.line === "string" ? body.line.trim() : "";
			if ((line === "/compact" || line.startsWith("/compact ")) && driver.compactSession) {
				const ok = await driver.compactSession(rawId);
				send(res, ok ? 200 : 500, ok ? {
					ok: true,
					commandId: "compact",
					kind: "info",
					text: "已触发上下文压缩"
				} : { error: `${driver.label} 上下文压缩执行失败` });
				return true;
			}
			send(res, 400, { error: `${driver.label} 暂不支持该斜杠指令` });
			return true;
		}
		if (sub === "compact" && method === "POST") {
			if (!driver.compactSession) {
				send(res, 400, { error: `${driver.label} 暂不支持上下文压缩` });
				return true;
			}
			const ok = await driver.compactSession(rawId);
			await record(deps.logFile, `200 POST compact external session=${sessionId}`);
			send(res, ok ? 200 : 500, ok ? {
				ok: true,
				sessionId
			} : { error: "压缩失败" });
			return true;
		}
		if (sub === "fork" && method === "POST") {
			if (!driver.forkSession) {
				send(res, 400, { error: `${driver.label} 暂不支持分支新会话` });
				return true;
			}
			const body = await readJson(req).catch(() => ({}));
			const atSeq = typeof body.atSeq === "number" && Number.isFinite(body.atSeq) ? body.atSeq : void 0;
			const forkedSessionId = await driver.forkSession(rawId, { atSeq });
			if (!forkedSessionId) {
				send(res, 500, { error: `${driver.label} 分支创建失败` });
				return true;
			}
			await record(deps.logFile, `200 POST fork external session=${sessionId} child=${forkedSessionId}`);
			send(res, 200, {
				ok: true,
				sessionId: forkedSessionId,
				atSeq: atSeq ?? null
			});
			return true;
		}
		if (sub === "stats" && method === "GET") {
			const data = await driver.getMessages(rawId, { limit: 200 }).catch(() => null);
			if (data?.stats) {
				send(res, 200, {
					ok: true,
					stats: data.stats,
					context: data.context ?? null
				});
				return true;
			}
			const msgs = data?.messages ?? [];
			let userMsgs = 0;
			let assistantMsgs = 0;
			let toolCalls = 0;
			for (const m of msgs) if (m.role === "user") userMsgs++;
			else {
				assistantMsgs++;
				toolCalls += m.tools?.length ?? 0;
			}
			send(res, 200, {
				ok: true,
				context: data?.context ?? null,
				stats: {
					turns: assistantMsgs,
					steps: assistantMsgs,
					userMsgs,
					assistantMsgs,
					toolCalls,
					tokens: {
						uncachedInputTokens: 0,
						outputTokens: 0,
						cacheReadTokens: 0,
						cacheWriteTokens: 0
					}
				}
			});
			return true;
		}
		if (sub === "team" && method === "GET") {
			send(res, 200, {
				ok: true,
				enabled: false,
				sawMode: false,
				members: [],
				tasks: []
			});
			return true;
		}
		if (sub === "goal" && method === "GET") {
			send(res, 200, {
				ok: true,
				goal: null
			});
			return true;
		}
		if (sub === "" && method === "PATCH") {
			const body = await readJson(req);
			const title = typeof body.title === "string" ? body.title.trim() : "";
			if (!title) {
				send(res, 400, { error: "会话标题不能为空" });
				return true;
			}
			if (!driver.renameSession) {
				send(res, 400, { error: `${driver.label} 暂不支持重命名会话` });
				return true;
			}
			if (!await driver.renameSession(rawId, title)) {
				send(res, 500, { error: `${driver.label} 重命名会话失败` });
				return true;
			}
			await record(deps.logFile, `200 PATCH rename external session=${sessionId}`);
			send(res, 200, {
				ok: true,
				sessionId,
				title
			});
			return true;
		}
		if (sub === "archive" && method === "POST") {
			if (!driver.archiveSession) {
				send(res, 400, { error: `${driver.label} 暂不支持归档会话` });
				return true;
			}
			const ok = await driver.archiveSession(rawId, true);
			await record(deps.logFile, `200 POST archive external session=${sessionId}`);
			send(res, ok ? 200 : 500, ok ? {
				ok: true,
				sessionId,
				archived: true
			} : { error: "归档失败" });
			return true;
		}
		if (sub === "unarchive" && method === "POST") {
			if (!driver.archiveSession) {
				send(res, 400, { error: `${driver.label} 暂不支持恢复归档会话` });
				return true;
			}
			const ok = await driver.archiveSession(rawId, false);
			await record(deps.logFile, `200 POST unarchive external session=${sessionId}`);
			send(res, ok ? 200 : 500, ok ? {
				ok: true,
				sessionId,
				archived: false
			} : { error: "恢复失败" });
			return true;
		}
		if (sub === "pin" && method === "POST") {
			if (!driver.pinSession) {
				send(res, 400, { error: `${driver.label} 暂不支持置顶会话` });
				return true;
			}
			const pinned = (await readJson(req)).pinned === true;
			const ok = await driver.pinSession(rawId, pinned);
			await record(deps.logFile, `200 POST pin external session=${sessionId} pinned=${String(pinned)}`);
			send(res, ok ? 200 : 500, ok ? {
				ok: true,
				sessionId,
				pinned
			} : { error: "置顶操作失败" });
			return true;
		}
		if (sub === "" && method === "DELETE" || sub === "delete" && method === "POST") {
			if (!driver.deleteSession) {
				send(res, 400, { error: `${driver.label} 暂不支持删除会话` });
				return true;
			}
			const ok = await driver.deleteSession(rawId);
			await record(deps.logFile, `200 DELETE external session=${sessionId}`);
			send(res, ok ? 200 : 500, ok ? {
				ok: true,
				sessionId
			} : { error: "删除会话失败" });
			return true;
		}
		if (sub === "fs" || sub.startsWith("fs/") || sub === "git" || sub.startsWith("git/") || sub === "terminal" || sub.startsWith("terminal/")) return false;
		send(res, 400, { error: `${driver.label} 暂不支持该操作 (${sub || method})` });
		return true;
	};
	return {
		tryHandle,
		disposeStreams: () => {
			if (queueDrainTimer !== null) {
				clearInterval(queueDrainTimer);
				queueDrainTimer = null;
			}
			externalQueues.clear();
			queueSubscribers.clear();
			for (const close of Array.from(activeStreamClosers)) close();
		}
	};
}
//#endregion
//#region src/routes/git.ts
/**
* Git 状态与 Unified Diff 路由（G5）：
* - `GET /api/sessions/:id/git/status`
* - `GET /api/sessions/:id/git/diff?path=<rel>&staged=0|1`
* 所有子进程调用强制 `windowsHide: true`。
*/
const MAX_DIFF_BYTES = 200 * 1024;
function runGit(cwd, args, timeout = 5e3) {
	return new Promise((resolvePromise) => {
		execFile("git", args, {
			cwd,
			windowsHide: true,
			timeout,
			maxBuffer: 2 * 1024 * 1024,
			encoding: "utf8"
		}, (error, stdout, stderr) => {
			if (error !== null) {
				resolvePromise({
					code: typeof error.code === "number" ? error.code : 1,
					stdout: String(stdout ?? ""),
					stderr: String(stderr ?? error.message)
				});
				return;
			}
			resolvePromise({
				code: 0,
				stdout: String(stdout ?? ""),
				stderr: String(stderr ?? "")
			});
		});
	});
}
/** 解码 Git porcelain C 风格转义路径（如八进制 UTF-8 字节与引号）。 */
function unquoteGitPath(raw) {
	const s = raw.trim();
	if (!s.startsWith("\"") || !s.endsWith("\"") || s.length < 2) return s;
	const inner = s.slice(1, -1);
	const bytes = [];
	for (let i = 0; i < inner.length; i += 1) {
		const ch = inner[i];
		if (ch === "\\" && i + 1 < inner.length) {
			const next = inner[i + 1];
			if (next >= "0" && next <= "7" && i + 3 < inner.length) {
				const oct = inner.slice(i + 1, i + 4);
				if (/^[0-7]{3}$/.test(oct)) {
					bytes.push(Number.parseInt(oct, 8));
					i += 3;
					continue;
				}
			}
			i += 1;
			bytes.push({
				n: 10,
				r: 13,
				t: 9,
				"\\": 92,
				"\"": 34
			}[next] ?? next.charCodeAt(0));
			continue;
		}
		const encoded = Buffer.from(ch, "utf8");
		for (const b of encoded) bytes.push(b);
	}
	return Buffer.from(bytes).toString("utf8");
}
function parsePorcelainStatus(output) {
	let branch = "";
	let ahead = 0;
	let behind = 0;
	const files = [];
	for (const rawLine of output.split(/\r?\n/)) {
		if (rawLine.length === 0) continue;
		if (rawLine.startsWith("## ")) {
			let head = rawLine.slice(3).trim();
			const bracketMatch = /\[([^\]]+)\]$/.exec(head);
			if (bracketMatch !== null) {
				const meta = bracketMatch[1] ?? "";
				const aMatch = /ahead\s+(\d+)/.exec(meta);
				const bMatch = /behind\s+(\d+)/.exec(meta);
				if (aMatch !== null) ahead = Number.parseInt(aMatch[1] ?? "0", 10) || 0;
				if (bMatch !== null) behind = Number.parseInt(bMatch[1] ?? "0", 10) || 0;
				head = head.slice(0, bracketMatch.index).trim();
			}
			const initMatch = /^(?:No commits yet on|Initial commit on)\s+(.+)$/.exec(head);
			if (initMatch !== null) branch = (initMatch[1] ?? "").trim();
			else branch = (head.split("...")[0] ?? "").trim();
			continue;
		}
		if (rawLine.length < 4) continue;
		const x = rawLine[0] ?? " ";
		const y = rawLine[1] ?? " ";
		const xy = `${x}${y}`.trim() || "?";
		let targetPath = rawLine.slice(3);
		if ((x === "R" || x === "C" || y === "R" || y === "C") && targetPath.includes(" -> ")) {
			const parts = targetPath.split(" -> ");
			targetPath = parts[parts.length - 1] ?? targetPath;
		}
		const cleanPath = unquoteGitPath(targetPath);
		const staged = x !== " " && x !== "?" && x !== "!";
		files.push({
			path: cleanPath,
			status: xy,
			staged
		});
	}
	return {
		branch,
		ahead,
		behind,
		files
	};
}
/** 为未跟踪文本文件拼装标准新文件 Unified Diff。 */
function buildUntrackedDiff(filePath, displayRel) {
	const norm = displayRel.replace(/\\/g, "/");
	let size = 0;
	try {
		const st = statSync(filePath);
		if (!st.isFile()) return "";
		size = st.size;
	} catch {
		return "";
	}
	const readLen = Math.min(size, 208896);
	const buf = Buffer.allocUnsafe(readLen);
	let fd;
	let actual = 0;
	try {
		fd = openSync(filePath, "r");
		actual = readSync(fd, buf, 0, readLen, 0);
	} catch {
		return "";
	} finally {
		if (fd !== void 0) try {
			closeSync(fd);
		} catch {}
	}
	const slice = buf.subarray(0, actual);
	if (slice.indexOf(0) >= 0) return `diff --git a/${norm} b/${norm}\nnew file mode 100644\nBinary files /dev/null and b/${norm} differ\n`;
	const text = slice.toString("utf8");
	if (text.length === 0) return `diff --git a/${norm} b/${norm}\nnew file mode 100644\n--- /dev/null\n+++ b/${norm}\n`;
	const rawLines = text.replace(/\r\n/g, "\n").split("\n");
	if (rawLines.length > 0 && rawLines[rawLines.length - 1] === "") rawLines.pop();
	const added = rawLines.map((l) => `+${l}`).join("\n");
	return [
		`diff --git a/${norm} b/${norm}`,
		"new file mode 100644",
		"--- /dev/null",
		`+++ b/${norm}`,
		`@@ -0,0 +1,${String(rawLines.length)} @@`,
		added,
		""
	].join("\n");
}
/** 按 UTF-8 安全字节边界截断到最多 200 KB。 */
function truncateUtf8(text, maxBytes) {
	const buf = Buffer.from(text, "utf8");
	if (buf.length <= maxBytes) return {
		text,
		truncated: false
	};
	let sliced = buf.subarray(0, maxBytes).toString("utf8");
	if (sliced.endsWith("�")) sliced = sliced.slice(0, -1);
	return {
		text: sliced,
		truncated: true
	};
}
function createGitRoutes(fsHelper) {
	const tryHandle = async (_req, res, url, path, method) => {
		const statusMatch = /^\/api\/sessions\/([^/]+)\/git\/status$/.exec(path);
		if (statusMatch !== null && method === "GET") {
			const sid = decodeURIComponent(statusMatch[1]);
			const picked = await fsHelper.rootOf(sid);
			if (picked.root === "" || !existsSync(picked.root)) {
				send(res, 200, {
					ok: true,
					isRepo: false,
					branch: "",
					ahead: 0,
					behind: 0,
					files: []
				});
				return true;
			}
			const out = await runGit(picked.root, [
				"status",
				"--porcelain=v1",
				"-b"
			], 5e3);
			if (out.code !== 0) {
				send(res, 200, {
					ok: true,
					isRepo: false,
					branch: "",
					ahead: 0,
					behind: 0,
					files: []
				});
				return true;
			}
			const parsed = parsePorcelainStatus(out.stdout);
			send(res, 200, {
				ok: true,
				isRepo: true,
				branch: parsed.branch,
				ahead: parsed.ahead,
				behind: parsed.behind,
				files: parsed.files
			});
			return true;
		}
		const diffMatch = /^\/api\/sessions\/([^/]+)\/git\/diff$/.exec(path);
		if (diffMatch !== null && method === "GET") {
			const sid = decodeURIComponent(diffMatch[1]);
			const rel = String(url.searchParams.get("path") ?? "").trim();
			if (rel === "") {
				send(res, 400, { error: "path is required" });
				return true;
			}
			const staged = url.searchParams.get("staged") === "1" || url.searchParams.get("staged") === "true";
			const picked = await fsHelper.rootOf(sid);
			if (picked.root === "") {
				send(res, 404, { error: "session has no working directory" });
				return true;
			}
			const target = fsHelper.underRoot(picked.root, rel);
			if (target === null) {
				send(res, 400, { error: "path escapes the working directory" });
				return true;
			}
			const args = staged ? [
				"diff",
				"--cached",
				"--no-ext-diff",
				"--no-color",
				"--",
				rel
			] : [
				"diff",
				"--no-ext-diff",
				"--no-color",
				"--",
				rel
			];
			const resDiff = await runGit(picked.root, args, 5e3);
			let diffText = resDiff.code === 0 ? resDiff.stdout : "";
			if (!staged && diffText.length === 0 && existsSync(target)) {
				const stOut = await runGit(picked.root, [
					"status",
					"--porcelain=v1",
					"--",
					rel
				], 4e3);
				if (stOut.code === 0 && stOut.stdout.trimStart().startsWith("??")) diffText = buildUntrackedDiff(target, rel);
			}
			const capped = truncateUtf8(diffText, MAX_DIFF_BYTES);
			send(res, 200, {
				ok: true,
				path: rel,
				diff: capped.text,
				truncated: capped.truncated
			});
			return true;
		}
		return false;
	};
	return { tryHandle };
}
//#endregion
//#region src/routes/host-extras.ts
/**
* 宿主扩展能力路由：
* - `GET /api/host/plugins`、`POST /api/host/plugins/toggle`
* - `GET / POST /api/host/plugins/settings`（R5 插件配置读写，屏蔽 dsh-mobile 与敏感字段）
* - `GET /api/host/schedules`、`POST /api/host/schedules/:id/action`
* - `GET /api/loopback/ports`、`POST /api/loopback/sign`、`GET|HEAD /api/loopback/:port/...`（R9 本机开发服预览代理）
*/
const PROFILE_DIR_NAME = /^[A-Za-z0-9._-]{1,64}$/;
const BUNDLE_NAME = /^(@[A-Za-z0-9._-]{1,64}\/)?[A-Za-z0-9._-]{1,120}$/;
const CONFIG_KEY_RE = /^[A-Za-z0-9._-]{1,64}$/;
const SENSITIVE_KEY_RE = /token|key|secret|password/i;
function isSelfMobilePlugin(name, rowId = "") {
	const lower = name.toLowerCase();
	const rowLower = rowId.toLowerCase();
	return lower === "@deepseek-ai/dsh-mobile" || lower === "dsh-mobile" || lower === "dsh-mobile-connect" || lower === "agent-mobile-gateway" || lower.endsWith("/dsh-mobile") || lower.endsWith("/dsh-mobile-connect") || rowLower === "mobile" || rowLower === "mobile-connect";
}
/** 解析单行 YAML 标量值（仅接受安全扁平 boolean / number / string，拒绝 `!!js` 与复杂容器）。 */
function parseYamlScalar(rawVal) {
	let v = rawVal.trim();
	if (v === "") return {
		kind: "string",
		value: ""
	};
	if (v.startsWith("!!") || v.startsWith("[") || v.startsWith("{") || v === "|" || v === ">" || v === ">-" || v === "|-") return null;
	if (!v.startsWith("\"") && !v.startsWith("'")) {
		const hashAt = v.indexOf(" #");
		if (hashAt >= 0) v = v.slice(0, hashAt).trim();
	}
	if (v === "true" || v === "false") return {
		kind: "boolean",
		value: v
	};
	if (/^-?(?:0|[1-9]\d*)(?:\.\d+)?$/.test(v)) {
		const n = Number(v);
		if (Number.isFinite(n)) return {
			kind: "number",
			value: String(n)
		};
	}
	if (v.startsWith("'") && v.endsWith("'") && v.length >= 2) return {
		kind: "string",
		value: v.slice(1, -1).replace(/''/g, "'")
	};
	if (v.startsWith("\"") && v.endsWith("\"") && v.length >= 2) try {
		const parsed = JSON.parse(v);
		if (typeof parsed === "string") return {
			kind: "string",
			value: parsed
		};
	} catch {
		return {
			kind: "string",
			value: v.slice(1, -1)
		};
	}
	return {
		kind: "string",
		value: v
	};
}
function formatYamlScalar(kind, rawValue) {
	if (kind === "boolean") {
		if (typeof rawValue === "boolean") return String(rawValue);
		const s = String(rawValue).trim().toLowerCase();
		if (s !== "true" && s !== "false") throw new Error("布尔配置项的值只能为 true 或 false");
		return s;
	}
	if (kind === "number") {
		const n = typeof rawValue === "number" ? rawValue : Number(String(rawValue).trim());
		if (!Number.isFinite(n)) throw new Error("数值配置项必须是有效数字");
		return String(n);
	}
	const str = String(rawValue ?? "");
	if (/[\r\n]/.test(str)) throw new Error("字符串配置项不支持多行换行");
	return `'${str.replace(/'/g, "''")}'`;
}
/**
* 解析 `cordis.patch.yml` 中的条目及其 `config:` 块（同时支持顶层 `- id: xxx` 与 `- insert:` 内嵌条目）。
*/
function parseCordisPatchRows(text) {
	const lines = text.replace(/\r\n/g, "\n").split("\n");
	const rows = [];
	const unquoteSimple = (s) => {
		const t = s.trim().replace(/\s+#.*$/, "");
		if (t.startsWith("'") && t.endsWith("'") || t.startsWith("\"") && t.endsWith("\"")) return t.slice(1, -1);
		return t;
	};
	let i = 0;
	while (i < lines.length) {
		const line = lines[i];
		const dashMatch = /^(\s*)-\s+(.*)$/.exec(line);
		if (dashMatch === null) {
			i += 1;
			continue;
		}
		const itemIndent = (dashMatch[1] ?? "").length;
		const firstRest = (dashMatch[2] ?? "").trim();
		if (/^insert\s*:\s*(?:#.*)?$/.test(firstRest)) {
			i += 1;
			continue;
		}
		let endLine = i + 1;
		while (endLine < lines.length) {
			const probe = lines[endLine];
			const trimmed = probe.trim();
			if (trimmed === "" || trimmed.startsWith("#")) {
				endLine += 1;
				continue;
			}
			if ((probe.match(/^\s*/)?.[0] ?? "").length <= itemIndent) break;
			endLine += 1;
		}
		let id = "";
		let name = "";
		let configLine = -1;
		let configIndent = itemIndent + 2;
		const scalars = /* @__PURE__ */ new Map();
		const rawKeys = /* @__PURE__ */ new Set();
		const firstKv = /^([A-Za-z0-9._-]+)\s*:\s*(.*)$/.exec(firstRest);
		if (firstKv !== null) {
			const k = firstKv[1] ?? "";
			const v = firstKv[2] ?? "";
			if (k === "id") id = unquoteSimple(v);
			else if (k === "name") name = unquoteSimple(v);
		}
		const propIndent = itemIndent + 2;
		for (let j = i + 1; j < endLine; j += 1) {
			const sub = lines[j];
			const trimmed = sub.trim();
			if (trimmed === "" || trimmed.startsWith("#")) continue;
			if ((sub.match(/^\s*/)?.[0] ?? "").length === propIndent) {
				const kv = /^([A-Za-z0-9._-]+)\s*:\s*(.*)$/.exec(trimmed);
				if (kv !== null) {
					const k = kv[1] ?? "";
					const v = kv[2] ?? "";
					if (k === "id") id = unquoteSimple(v);
					else if (k === "name") name = unquoteSimple(v);
					else if (k === "config" && (v.trim() === "" || v.trim().startsWith("#"))) configLine = j;
				}
			}
		}
		if (configLine >= 0) {
			let detectedIndent = -1;
			for (let j = configLine + 1; j < endLine; j += 1) {
				const sub = lines[j];
				const trimmed = sub.trim();
				if (trimmed === "" || trimmed.startsWith("#")) continue;
				const indent = (sub.match(/^\s*/)?.[0] ?? "").length;
				if (indent <= propIndent) break;
				if (detectedIndent < 0) detectedIndent = indent;
				if (indent !== detectedIndent) continue;
				const kv = /^([A-Za-z0-9._-]+)\s*:\s*(.*)$/.exec(trimmed);
				if (kv === null) continue;
				const key = kv[1] ?? "";
				const valText = kv[2] ?? "";
				rawKeys.add(key);
				const parsed = parseYamlScalar(valText);
				if (parsed !== null) scalars.set(key, {
					...parsed,
					lineIndex: j
				});
			}
			configIndent = detectedIndent > propIndent ? detectedIndent : propIndent + 2;
		}
		if (id !== "" || name !== "") rows.push({
			id,
			name,
			startLine: i,
			endLine,
			itemIndent,
			configLine,
			configIndent,
			scalars,
			rawKeys
		});
		i = endLine;
	}
	return {
		lines,
		rows
	};
}
/** 定位已安装插件包自身的 `cordis.patch.yml` 并提取其默认 row `id` 与初始标量配置。 */
function inspectInstalledPluginMeta(profileDir, pkgName, depSpec) {
	const defaults = /* @__PURE__ */ new Map();
	const candidates = [];
	if (depSpec.startsWith("link:")) candidates.push(resolve(profileDir, depSpec.slice(5)));
	candidates.push(join(profileDir, "node_modules", ...pkgName.split("/")));
	for (const dir of candidates) {
		const patchFile = join(dir, "cordis.patch.yml");
		if (!existsSync(patchFile)) continue;
		try {
			const { rows } = parseCordisPatchRows(readFileSync(patchFile, "utf8"));
			const matched = rows.find((r) => r.name === pkgName) ?? rows[0];
			if (matched !== void 0) {
				for (const [k, v] of matched.scalars) defaults.set(k, {
					kind: v.kind,
					value: v.value
				});
				return {
					rowId: matched.id,
					defaults
				};
			}
		} catch {}
	}
	const short = pkgName.includes("/") ? pkgName.split("/").pop() ?? pkgName : pkgName;
	return {
		rowId: short.startsWith("dsh-") ? short.slice(4) : short,
		defaults
	};
}
function createHostExtrasRoutes(deps) {
	/** 校验 `/api/loopback/:port/...` 是否携带有效的 5 分钟短签名（查询参数或同路径限定 Cookie）。 */
	const verifyLoopbackSig = (portStr, exp, sig) => {
		if (exp === "" || sig === "") return false;
		const expN = Number(exp);
		if (!Number.isFinite(expN) || expN < Math.floor(Date.now() / 1e3)) return false;
		return tokenMatches(deps.sigOf("loopback", portStr, exp), sig.toLowerCase());
	};
	const parseCookies = (cookieHeader) => {
		if (typeof cookieHeader !== "string" || cookieHeader === "") return {};
		const out = {};
		for (const seg of cookieHeader.split(";")) {
			const eq = seg.indexOf("=");
			if (eq <= 0) continue;
			const k = seg.slice(0, eq).trim();
			const v = seg.slice(eq + 1).trim();
			if (k !== "") out[k] = v;
		}
		return out;
	};
	const isLoopbackAuthorized = (req, url, path, method) => {
		if (method !== "GET" && method !== "HEAD") return false;
		const m = /^\/api\/loopback\/(\d+)(?:\/|$)/.exec(path);
		if (m === null) return false;
		const portStr = m[1];
		const portNum = Number.parseInt(portStr, 10);
		if (!previewPorts().includes(portNum)) return false;
		const qExp = url.searchParams.get("e") ?? "";
		const qSig = url.searchParams.get("sig") ?? "";
		if (verifyLoopbackSig(portStr, qExp, qSig)) return true;
		const tokenCookie = parseCookies(req.headers.cookie)[`dsh_lb_${portStr}`] ?? "";
		const dot = tokenCookie.indexOf(".");
		if (dot > 0) {
			const cExp = tokenCookie.slice(0, dot);
			const cSig = tokenCookie.slice(dot + 1);
			if (verifyLoopbackSig(portStr, cExp, cSig)) return true;
		}
		return false;
	};
	const setLoopbackCookieIfSigned = (res, url, path) => {
		const m = /^\/api\/loopback\/(\d+)(?:\/|$)/.exec(path);
		if (m === null) return;
		const portStr = m[1];
		const qExp = url.searchParams.get("e") ?? "";
		const qSig = (url.searchParams.get("sig") ?? "").toLowerCase();
		if (verifyLoopbackSig(portStr, qExp, qSig)) res.setHeader("set-cookie", `dsh_lb_${portStr}=${qExp}.${qSig}; Path=/api/loopback/${portStr}; Max-Age=${String(deps.sigTtlSec)}; HttpOnly; SameSite=Lax`);
	};
	const tryHandle = async (req, res, url, path, method) => {
		if (path === "/api/loopback/ports" && method === "GET") {
			send(res, 200, {
				ok: true,
				ports: previewPorts()
			});
			return true;
		}
		if (path === "/api/loopback/sign" && method === "POST") {
			const body = await readJson(req);
			const portNum = Number(body.port);
			if (!Number.isInteger(portNum) || portNum < 1 || portNum > 65535) {
				send(res, 400, { error: "port 必须是 1..65535 的整数" });
				return true;
			}
			if (!previewPorts().includes(portNum)) {
				send(res, 403, { error: `端口 ${String(portNum)} 未在电脑端授权预览白名单中` });
				return true;
			}
			const exp = String(Math.floor(Date.now() / 1e3) + deps.sigTtlSec);
			send(res, 200, {
				ok: true,
				port: portNum,
				e: exp,
				sig: deps.sigOf("loopback", String(portNum), exp)
			});
			return true;
		}
		const loopbackMatch = /^\/api\/loopback\/(\d+)(\/.*)?$/.exec(path);
		if (loopbackMatch !== null) {
			if (method !== "GET" && method !== "HEAD") {
				send(res, 405, { error: "本机预览代理仅允许 GET 与 HEAD 请求" });
				return true;
			}
			const portNum = Number.parseInt(loopbackMatch[1], 10);
			if (!Number.isInteger(portNum) || portNum < 1 || portNum > 65535 || !previewPorts().includes(portNum)) {
				send(res, 403, { error: `端口 ${String(portNum)} 未在电脑端授权预览白名单中` });
				return true;
			}
			setLoopbackCookieIfSigned(res, url, path);
			const subPath = loopbackMatch[2] && loopbackMatch[2].length > 0 ? loopbackMatch[2] : "/";
			const cleanParams = new URLSearchParams(url.searchParams);
			cleanParams.delete("t");
			cleanParams.delete("e");
			cleanParams.delete("sig");
			const qs = cleanParams.toString();
			const upstreamPath = qs === "" ? subPath : `${subPath}?${qs}`;
			const forwardHeaders = {};
			for (const [k, v] of Object.entries(req.headers)) {
				if (v === void 0) continue;
				const lower = k.toLowerCase();
				if (lower === "host" || lower === "authorization" || lower === "connection" || lower === "cookie") continue;
				forwardHeaders[k] = v;
			}
			forwardHeaders.host = `127.0.0.1:${String(portNum)}`;
			await new Promise((resolveDone) => {
				const proxyReq = request({
					host: "127.0.0.1",
					port: portNum,
					method,
					path: upstreamPath,
					headers: forwardHeaders,
					timeout: 15e3
				}, (proxyRes) => {
					const status = proxyRes.statusCode ?? 502;
					const rawLoc = proxyRes.headers.location;
					const outHeaders = {};
					for (const [hk, hv] of Object.entries(proxyRes.headers)) {
						if (hv === void 0) continue;
						const lower = hk.toLowerCase();
						if (lower === "transfer-encoding" || lower === "connection" || lower === "location") continue;
						outHeaders[hk] = hv;
					}
					if (typeof rawLoc === "string" && rawLoc.length > 0 && status >= 300 && status < 400) try {
						const resolved = new URL(rawLoc, `http://127.0.0.1:${String(portNum)}${upstreamPath}`);
						const rHost = resolved.hostname.toLowerCase();
						const rPort = resolved.port === "" ? resolved.protocol === "https:" ? 443 : 80 : Number(resolved.port);
						if (resolved.protocol !== "http:" || rHost !== "127.0.0.1" && rHost !== "localhost" || rPort !== portNum) {
							proxyRes.resume();
							send(res, 502, { error: "已拦截本机开发服向外部主机或非授权端口的重定向" });
							resolveDone();
							return;
						}
						outHeaders.location = `/api/loopback/${String(portNum)}${resolved.pathname}${resolved.search}`;
					} catch {
						proxyRes.resume();
						send(res, 502, { error: "无效的上游重定向地址" });
						resolveDone();
						return;
					}
					res.writeHead(status, outHeaders);
					if (method === "HEAD") {
						proxyRes.resume();
						res.end();
						resolveDone();
						return;
					}
					proxyRes.on("error", () => {
						res.destroy();
						resolveDone();
					});
					res.on("close", () => {
						proxyRes.destroy();
						resolveDone();
					});
					proxyRes.pipe(res);
					proxyRes.on("end", () => resolveDone());
				});
				proxyReq.on("timeout", () => {
					proxyReq.destroy(/* @__PURE__ */ new Error("upstream timeout"));
				});
				proxyReq.on("error", (err) => {
					send(res, 502, { error: `无法连接本机端口 ${String(portNum)}：${err.message}` });
					resolveDone();
				});
				res.on("close", () => {
					if (!res.writableEnded) proxyReq.destroy();
				});
				proxyReq.end();
			});
			return true;
		}
		if (path === "/api/host/plugins" && method === "GET") {
			const profilesDir = join(dshHome(), "profiles");
			const groups = [];
			let profiles = [];
			try {
				profiles = readdirSync(profilesDir);
			} catch {
				profiles = [];
			}
			for (const profile of profiles) {
				let raw = "";
				try {
					raw = readFileSync(join(profilesDir, profile, "package.json"), "utf8");
				} catch {
					continue;
				}
				let bag;
				try {
					bag = JSON.parse(raw);
				} catch {
					continue;
				}
				const depsMap = typeof bag.dependencies === "object" && bag.dependencies !== null ? bag.dependencies : {};
				const dsh = typeof bag.dsh === "object" && bag.dsh !== null ? bag.dsh : {};
				const prof = typeof dsh.profile === "object" && dsh.profile !== null ? dsh.profile : {};
				const bundles = Array.isArray(prof.bundles) ? prof.bundles.map((x) => String(x)) : [];
				const items = Object.keys(depsMap).map((dep) => {
					const version = String(depsMap[dep] ?? "");
					return {
						name: dep,
						version,
						enabled: bundles.indexOf(dep) >= 0,
						local: version.startsWith("link:")
					};
				});
				items.sort((a, b) => a.enabled === b.enabled ? a.name.localeCompare(b.name) : a.enabled ? -1 : 1);
				groups.push({
					profile,
					items
				});
			}
			send(res, 200, {
				ok: true,
				groups
			});
			return true;
		}
		if (path === "/api/host/plugins/toggle" && method === "POST") {
			let body;
			try {
				body = await readJson(req);
			} catch (error) {
				send(res, typeof error.status === "number" ? error.status : 400, { error: `请求体不是合法 JSON：${error instanceof Error ? error.message : String(error)}` });
				return true;
			}
			const profile = String(body.profile ?? "").trim();
			const name = String(body.name ?? "").trim();
			if (!PROFILE_DIR_NAME.test(profile)) {
				send(res, 400, { error: "profile 名字不合法" });
				return true;
			}
			if (!BUNDLE_NAME.test(name)) {
				send(res, 400, { error: "插件名不合法" });
				return true;
			}
			if (typeof body.enabled !== "boolean") {
				send(res, 400, { error: "enabled 必须是布尔值" });
				return true;
			}
			const enabled = body.enabled;
			const file = join(dshHome(), "profiles", profile, "package.json");
			let raw = "";
			try {
				raw = readFileSync(file, "utf8");
			} catch {
				send(res, 404, { error: `找不到 profile ${profile} 的 package.json` });
				return true;
			}
			let bag;
			try {
				bag = JSON.parse(raw);
			} catch {
				send(res, 500, { error: `profile ${profile} 的 package.json 不是合法 JSON，先手动修好再开开关` });
				return true;
			}
			if (typeof (typeof bag.dependencies === "object" && bag.dependencies !== null ? bag.dependencies : {})[name] !== "string") {
				send(res, 400, { error: `${name} 不在 profile ${profile} 的依赖里，这里只能开关已安装的插件` });
				return true;
			}
			const dsh = typeof bag.dsh === "object" && bag.dsh !== null ? bag.dsh : {};
			const prof = typeof dsh.profile === "object" && dsh.profile !== null ? dsh.profile : {};
			const current = Array.isArray(prof.bundles) ? prof.bundles.map((x) => String(x)) : [];
			if (current.indexOf(name) >= 0 === enabled) {
				await record(deps.logFile, `200 POST plugin-toggle ${profile}/${name} enabled=${String(enabled)} changed=false`);
				send(res, 200, {
					ok: true,
					profile,
					name,
					enabled,
					changed: false,
					restartRequired: false
				});
				return true;
			}
			const nextBundles = enabled ? current.concat([name]) : current.filter((x) => x !== name);
			bag.dsh = {
				...dsh,
				profile: {
					...prof,
					bundles: nextBundles
				}
			};
			const text = `${JSON.stringify(bag, null, 2)}\n`;
			try {
				writeFileSync(`${file}.bak`, raw, "utf8");
				atomicWriteSync(file, text);
			} catch (error) {
				const message = error instanceof Error ? error.message : String(error);
				await record(deps.logFile, `500 POST plugin-toggle ${profile}/${name} write failed: ${message}`);
				send(res, 500, { error: `写 profile 清单失败：${message}` });
				return true;
			}
			await record(deps.logFile, `200 POST plugin-toggle ${profile}/${name} enabled=${String(enabled)} changed=true`);
			send(res, 200, {
				ok: true,
				profile,
				name,
				enabled,
				changed: true,
				restartRequired: true
			});
			return true;
		}
		if (path === "/api/host/plugins/settings" && (method === "GET" || method === "POST")) {
			const body = method === "POST" ? await readJson(req) : {};
			const profile = String(method === "GET" ? url.searchParams.get("profile") ?? "" : body.profile ?? "").trim();
			const pkgName = String(method === "GET" ? url.searchParams.get("name") ?? "" : body.name ?? "").trim();
			if (!PROFILE_DIR_NAME.test(profile)) {
				send(res, 400, { error: "profile 名字不合法" });
				return true;
			}
			if (!BUNDLE_NAME.test(pkgName)) {
				send(res, 400, { error: "插件包名不合法" });
				return true;
			}
			if (isSelfMobilePlugin(pkgName)) {
				if (method === "POST") {
					send(res, 403, { error: "禁止修改 dsh-mobile 自身配置" });
					return true;
				}
				send(res, 200, {
					ok: true,
					writable: false,
					fields: []
				});
				return true;
			}
			const profileDir = join(dshHome(), "profiles", profile);
			const pkgJsonFile = join(profileDir, "package.json");
			if (!existsSync(pkgJsonFile)) {
				send(res, 404, { error: `找不到 profile ${profile}` });
				return true;
			}
			let depSpec = "";
			try {
				const depsMap = JSON.parse(readFileSync(pkgJsonFile, "utf8")).dependencies ?? {};
				if (typeof depsMap[pkgName] === "string") depSpec = depsMap[pkgName];
			} catch {
				send(res, 500, { error: `读取 profile ${profile} 的 package.json 失败` });
				return true;
			}
			if (depSpec === "") {
				send(res, 404, { error: `插件 ${pkgName} 未安装在 profile ${profile} 中` });
				return true;
			}
			const meta = inspectInstalledPluginMeta(profileDir, pkgName, depSpec);
			if (isSelfMobilePlugin(pkgName, meta.rowId)) {
				if (method === "POST") {
					send(res, 403, { error: "禁止修改 dsh-mobile 自身配置" });
					return true;
				}
				send(res, 200, {
					ok: true,
					writable: false,
					fields: []
				});
				return true;
			}
			const patchFile = join(profileDir, "cordis.patch.yml");
			const patchRaw = existsSync(patchFile) ? readFileSync(patchFile, "utf8") : "";
			const parsedPatch = parseCordisPatchRows(patchRaw);
			const matchedRow = parsedPatch.rows.find((r) => r.name !== "" && r.name === pkgName || meta.rowId !== "" && r.id === meta.rowId);
			if (matchedRow !== void 0 && isSelfMobilePlugin(matchedRow.name, matchedRow.id)) {
				if (method === "POST") {
					send(res, 403, { error: "禁止修改 dsh-mobile 自身配置" });
					return true;
				}
				send(res, 200, {
					ok: true,
					writable: false,
					fields: []
				});
				return true;
			}
			const buildMergedFields = (row) => {
				const merged = /* @__PURE__ */ new Map();
				for (const [k, v] of meta.defaults) {
					if (SENSITIVE_KEY_RE.test(k)) continue;
					merged.set(k, {
						key: k,
						kind: v.kind,
						value: v.value
					});
				}
				if (row !== void 0) for (const [k, v] of row.scalars) {
					if (SENSITIVE_KEY_RE.test(k)) continue;
					merged.set(k, {
						key: k,
						kind: v.kind,
						value: v.value
					});
				}
				return Array.from(merged.values());
			};
			const writable = meta.rowId !== "" || matchedRow !== void 0;
			if (method === "GET") {
				send(res, 200, {
					ok: true,
					writable,
					fields: buildMergedFields(matchedRow)
				});
				return true;
			}
			if (!writable) {
				send(res, 400, { error: "无法确定该插件在 cordis.patch.yml 中的条目 id，暂不支持自动写入" });
				return true;
			}
			const incomingUpdates = [];
			if (Array.isArray(body.fields)) for (const item of body.fields) {
				if (item === null || typeof item !== "object") continue;
				const f = item;
				const k = String(f.key ?? "").trim();
				const kh = f.kind === "boolean" || f.kind === "number" || f.kind === "string" ? f.kind : void 0;
				incomingUpdates.push({
					key: k,
					kindHint: kh,
					rawValue: f.value
				});
			}
			else {
				const mapSource = body.values ?? body.config ?? body.patch;
				if (mapSource !== null && typeof mapSource === "object" && !Array.isArray(mapSource)) for (const [k, v] of Object.entries(mapSource)) incomingUpdates.push({
					key: k.trim(),
					rawValue: v
				});
			}
			const currentFields = buildMergedFields(matchedRow);
			const currentByKey = new Map(currentFields.map((f) => [f.key, f]));
			const formattedUpdates = /* @__PURE__ */ new Map();
			for (const up of incomingUpdates) {
				if (!CONFIG_KEY_RE.test(up.key)) {
					send(res, 400, { error: `配置键名不合法：${up.key}` });
					return true;
				}
				if (SENSITIVE_KEY_RE.test(up.key)) {
					send(res, 403, { error: `禁止读取或修改敏感密钥字段：${up.key}` });
					return true;
				}
				if (matchedRow !== void 0 && matchedRow.rawKeys.has(up.key) && !matchedRow.scalars.has(up.key)) {
					send(res, 400, { error: `字段 ${up.key} 为动态表达式或复杂结构，不支持扁平覆盖` });
					return true;
				}
				const inferredKind = up.kindHint ?? currentByKey.get(up.key)?.kind ?? (typeof up.rawValue === "boolean" ? "boolean" : typeof up.rawValue === "number" ? "number" : "string");
				try {
					formattedUpdates.set(up.key, formatYamlScalar(inferredKind, up.rawValue));
				} catch (err) {
					send(res, 400, { error: err instanceof Error ? err.message : String(err) });
					return true;
				}
			}
			if (formattedUpdates.size > 0) {
				let nextLines;
				if (matchedRow === void 0) {
					const baseLines = patchRaw.trim().length === 0 ? [] : parsedPatch.lines.slice();
					if (baseLines.length > 0 && baseLines[baseLines.length - 1] !== "") baseLines.push("");
					baseLines.push(`- id: ${meta.rowId}`);
					baseLines.push("  config:");
					for (const [dk, dv] of meta.defaults) if (!formattedUpdates.has(dk) && !SENSITIVE_KEY_RE.test(dk)) baseLines.push(`    ${dk}: ${formatYamlScalar(dv.kind, dv.value)}`);
					for (const [uk, uv] of formattedUpdates) baseLines.push(`    ${uk}: ${uv}`);
					nextLines = baseLines;
				} else if (matchedRow.configLine < 0) {
					nextLines = parsedPatch.lines.slice();
					const propPad = " ".repeat(matchedRow.itemIndent + 2);
					const cfgPad = " ".repeat(matchedRow.itemIndent + 4);
					const inserted = [`${propPad}config:`];
					for (const [dk, dv] of meta.defaults) if (!formattedUpdates.has(dk) && !SENSITIVE_KEY_RE.test(dk)) inserted.push(`${cfgPad}${dk}: ${formatYamlScalar(dv.kind, dv.value)}`);
					for (const [uk, uv] of formattedUpdates) inserted.push(`${cfgPad}${uk}: ${uv}`);
					nextLines.splice(matchedRow.endLine, 0, ...inserted);
				} else {
					nextLines = parsedPatch.lines.slice();
					const cfgPad = " ".repeat(matchedRow.configIndent);
					const toAppend = [];
					for (const [uk, uv] of formattedUpdates) {
						const existingScalar = matchedRow.scalars.get(uk);
						if (existingScalar !== void 0) nextLines[existingScalar.lineIndex] = `${cfgPad}${uk}: ${uv}`;
						else toAppend.push(`${cfgPad}${uk}: ${uv}`);
					}
					if (toAppend.length > 0) {
						let insertAt = matchedRow.configLine + 1;
						for (const s of matchedRow.scalars.values()) if (s.lineIndex + 1 > insertAt) insertAt = s.lineIndex + 1;
						nextLines.splice(insertAt, 0, ...toAppend);
					}
				}
				const outYaml = `${nextLines.join("\n").replace(/\n+$/, "")}\n`;
				try {
					if (existsSync(patchFile)) writeFileSync(`${patchFile}.bak`, patchRaw, "utf8");
					atomicWriteSync(patchFile, outYaml);
				} catch (err) {
					send(res, 500, { error: `写入 cordis.patch.yml 失败：${err instanceof Error ? err.message : String(err)}` });
					return true;
				}
			}
			const updatedRow = parseCordisPatchRows(existsSync(patchFile) ? readFileSync(patchFile, "utf8") : "").rows.find((r) => r.name !== "" && r.name === pkgName || meta.rowId !== "" && r.id === meta.rowId);
			await record(deps.logFile, `200 POST plugins/settings ${profile}/${pkgName} keys=${String(formattedUpdates.size)}`);
			send(res, 200, {
				ok: true,
				writable: true,
				restartRequired: formattedUpdates.size > 0,
				fields: buildMergedFields(updatedRow)
			});
			return true;
		}
		if (path === "/api/host/schedules" && method === "GET") {
			const svc = deps.service("schedule");
			if (svc !== null && typeof svc.list === "function") {
				const page = await Promise.resolve(svc.list({ limit: 100 }));
				const bag = page !== null && typeof page === "object" ? page : {};
				send(res, 200, {
					ok: true,
					source: "service",
					items: (Array.isArray(bag.items) ? bag.items : []).map(normalizeScheduleTask)
				});
				return true;
			}
			let raw = "";
			try {
				raw = readFileSync(join(dshHome(), "storages", "schedule.json"), "utf8");
			} catch (err) {
				send(res, 503, { error: `scheduled tasks unavailable: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			let items = [];
			try {
				const bag = JSON.parse(raw);
				const table = bag.tables !== void 0 && bag.tables.tasks !== void 0 ? bag.tables.tasks : {};
				items = Object.keys(table).map((key) => normalizeScheduleTask(table[key]));
			} catch (err) {
				send(res, 500, { error: `cannot read scheduled tasks: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			send(res, 200, {
				ok: true,
				source: "file",
				items
			});
			return true;
		}
		const scheduleActionMatch = /^\/api\/host\/schedules\/([^/]+)\/action$/.exec(path);
		if (scheduleActionMatch !== null && method === "POST") {
			let body;
			try {
				body = await readJson(req);
			} catch (error) {
				send(res, typeof error.status === "number" ? error.status : 400, { error: `请求体不是合法 JSON：${error instanceof Error ? error.message : String(error)}` });
				return true;
			}
			const action = String(body.action ?? "").trim();
			if (action !== "pause" && action !== "resume" && action !== "run" && action !== "delete") {
				send(res, 400, { error: "action 只能是 pause、resume、run 或 delete" });
				return true;
			}
			let id = "";
			try {
				id = decodeURIComponent(scheduleActionMatch[1]);
			} catch {
				send(res, 400, { error: "任务 id 编码不合法" });
				return true;
			}
			if (id === "") {
				send(res, 400, { error: "任务 id 不能为空" });
				return true;
			}
			const svc = deps.service("schedule");
			if (svc === null) {
				send(res, 503, { error: "这台电脑没有挂载自动化任务（schedule 服务不可用）" });
				return true;
			}
			const canEdit = typeof svc.edit === "function";
			const canRun = typeof svc.run === "function";
			const attempts = [];
			if (action === "run") {
				if (canRun) attempts.push({
					label: "run",
					call: () => Promise.resolve(svc.run({ id }))
				});
				if (canEdit) attempts.push({
					label: "edit.run",
					call: () => Promise.resolve(svc.edit({
						id,
						action: "run"
					}))
				});
			} else if (action === "delete") {
				if (canEdit) attempts.push({
					label: "edit.delete",
					call: () => Promise.resolve(svc.edit({
						id,
						action: "delete"
					}))
				});
			} else {
				const wantResume = action === "resume";
				if (canEdit) {
					attempts.push({
						label: "edit.update",
						call: () => Promise.resolve(svc.edit({
							id,
							action: "update",
							patch: { active: wantResume }
						}))
					});
					attempts.push({
						label: `edit.${action}`,
						call: () => Promise.resolve(svc.edit({
							id,
							action
						}))
					});
				}
			}
			if (attempts.length === 0) {
				await record(deps.logFile, `501 POST schedule-action id=${id} action=${action} unsupported`);
				send(res, 501, {
					error: "这台电脑的定时任务服务不支持这个操作（缺少 edit / run 方法），升级 DSH 后再试",
					action,
					unsupported: true
				});
				return true;
			}
			let result = void 0;
			let used = "";
			const failures = [];
			for (const attempt of attempts) try {
				result = await attempt.call();
				used = attempt.label;
				break;
			} catch (error) {
				const coded = typeof error.code === "string" ? String(error.code) : "";
				const message = error instanceof Error ? error.message : String(error);
				failures.push(`${attempt.label}: ${message}`);
				if (!(coded === "schedule/input-invalid" || /unknown action|invalid|not supported|unsupported/i.test(message))) {
					const archived = coded === "schedule/target-archived" || message.indexOf("schedule/target-archived") >= 0;
					const status = archived ? 409 : 500;
					const readable = archived ? "这个任务的目标会话已归档，先在电脑上恢复那个会话再试" : `电脑端拒绝了这个操作：${message}`;
					await record(deps.logFile, `${String(status)} POST schedule-action id=${id} action=${action} code=${coded} err=${message}`);
					send(res, status, {
						error: readable,
						action
					});
					return true;
				}
			}
			if (used === "") {
				const detail = failures.length > 0 ? failures[failures.length - 1] : "没有可用的方法";
				await record(deps.logFile, `501 POST schedule-action id=${id} action=${action} none-of: ${failures.join(" | ")}`);
				send(res, 501, {
					error: `这台电脑的定时任务服务没有接受这个操作，升级 DSH 后再试（${String(detail)}）`,
					action,
					unsupported: true,
					tried: failures
				});
				return true;
			}
			const bag = result !== null && typeof result === "object" ? result : {};
			const code = typeof bag.code === "string" ? bag.code : "";
			if (code === "schedule_not_found") {
				await record(deps.logFile, `404 POST schedule-action id=${id} action=${action} not-found`);
				send(res, 404, {
					error: "这个任务在电脑上已经不存在了，刷新列表看看",
					action
				});
				return true;
			}
			if (code === "schedule_conflict") {
				await record(deps.logFile, `409 POST schedule-action id=${id} action=${action} conflict`);
				send(res, 409, {
					error: "任务刚被别处改过，刷新列表再试一次",
					action
				});
				return true;
			}
			if (code === "schedule_execution_pending") {
				await record(deps.logFile, `409 POST schedule-action id=${id} action=${action} pending`);
				send(res, 409, {
					error: "这个任务正在执行，稍等一会儿再点「立即」",
					action,
					pending: true
				});
				return true;
			}
			if (bag.deleted === true) {
				await record(deps.logFile, `200 POST schedule-action id=${id} action=${action} via=${used} deleted`);
				send(res, 200, {
					ok: true,
					action,
					id,
					via: used,
					deleted: true
				});
				return true;
			}
			await record(deps.logFile, `200 POST schedule-action id=${id} action=${action} via=${used}`);
			send(res, 200, {
				ok: true,
				action,
				id,
				via: used,
				item: normalizeScheduleTask(result)
			});
			return true;
		}
		return false;
	};
	return {
		tryHandle,
		isLoopbackAuthorized,
		setLoopbackCookieIfSigned
	};
}
//#endregion
//#region src/routes/remote-desktop.ts
/**
* 远程桌面控制路由（Stage 1 零依赖 E2EE 增强版）：
* - 默认严格关闭（`allowRemoteDesktop() === true` 时才放行），不暴露重启电脑或强杀进程等高危系统命令；
* - 首次启动按源码哈希将轻量化 C# .NET 4.x 助手编译缓存至 `~/.dsh/cache/rd-helper-<hash>.exe`（<1s，一次编译永久秒启），
*   彻底规避 PowerShell `-EncodedCommand` 现场编译冷启慢与杀软误报问题；
* - 助手内部采用双线程解耦（独立抓帧线程 + 独立 STA 键鼠/剪贴板/窗口控制线程）配合请求 `id` 并发复用，
*   鼠标点击、滚轮与快捷键零阻塞插队，不再被截屏编码卡住；
* - 支持 Per-Monitor DPI v2 多显示器枚举切换、64 位像素采样哈希静帧跳过（`unchanged: true` 零编解码零流量）、
*   锁屏/UAC 安全桌面精准检测、双向剪贴板同步与顶层可见窗口快速切换前台。
*
* 路由清单（全部原生兼容 LAN 直连与 Noise_IK 端到端加密 RPC）：
* - GET  /api/rd/info            屏幕与多显示器信息
* - GET  /api/rd/frame           自适应 JPEG 帧（支持 display/scale/q/hash）
* - POST /api/rd/input           鼠标 / 组合键 / 文本输入注入
* - GET  /api/rd/clipboard       读取电脑剪贴板文本
* - POST /api/rd/clipboard       写入电脑剪贴板文本（可选立即 Ctrl+V 粘贴）
* - GET  /api/rd/windows         枚举顶层可见应用窗口
* - POST /api/rd/windows/focus   将目标窗口恢复并置顶到前台
* - POST /api/rd/stop            主动回收远控采集助手进程
*/
const IDLE_TTL_MS$1 = 120 * 1e3;
const STARTUP_TIMEOUT_MS = 18e3;
const OP_TIMEOUT_MS = 1e4;
const COMPILE_TIMEOUT_MS = 2e4;
/**
* 原生 Windows .NET 4.x 远控助手源码（零第三方依赖，Apache-2.0 原创）：
* - Per-Monitor DPI v2；
* - 双工作队列：抓帧队列（GDI BitBlt + 采样哈希 + 双线性缩放 + JPEG 编码）与
*   控制队列（STA 线程处理 SendInput / 剪贴板 / 窗口切换 / 显示器枚举），互不阻塞；
* - stdin/stdout UTF-8 行协议，响应行统一以 `#RD#` 开头并携带请求 `id`。
*/
const HELPER_CS_SOURCE = String.raw`
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.IO;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Web.Script.Serialization;
using System.Windows.Forms;

namespace AgentMobileRd {
  internal static class Native {
    [DllImport("user32.dll")] public static extern bool SetProcessDPIAware();
    [DllImport("user32.dll")] public static extern bool SetProcessDpiAwarenessContext(IntPtr value);
    [DllImport("user32.dll")] public static extern bool SetCursorPos(int x, int y);
    [DllImport("user32.dll")] public static extern bool GetCursorPos(out POINT p);
    [DllImport("user32.dll", SetLastError = true)] public static extern uint SendInput(uint n, INPUT[] inputs, int cbSize);
    [DllImport("user32.dll")] public static extern IntPtr OpenInputDesktop(uint dwFlags, bool fInherit, uint dwDesiredAccess);
    [DllImport("user32.dll")] public static extern bool CloseDesktop(IntPtr hDesktop);

    public delegate bool EnumWindowsProc(IntPtr hWnd, IntPtr lParam);
    [DllImport("user32.dll")] public static extern bool EnumWindows(EnumWindowsProc lpEnumFunc, IntPtr lParam);
    [DllImport("user32.dll")] public static extern bool IsWindowVisible(IntPtr hWnd);
    [DllImport("user32.dll")] public static extern bool IsIconic(IntPtr hWnd);
    [DllImport("user32.dll", CharSet = CharSet.Unicode)] public static extern int GetWindowText(IntPtr hWnd, StringBuilder sb, int maxCount);
    [DllImport("user32.dll")] public static extern int GetWindowTextLength(IntPtr hWnd);
    [DllImport("user32.dll")] public static extern int GetWindowLong(IntPtr hWnd, int nIndex);
    [DllImport("user32.dll")] public static extern IntPtr GetForegroundWindow();
    [DllImport("user32.dll")] public static extern uint GetWindowThreadProcessId(IntPtr hWnd, out uint pid);
    [DllImport("user32.dll")] public static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);
    [DllImport("user32.dll")] public static extern bool SetForegroundWindow(IntPtr hWnd);
    [DllImport("user32.dll")] public static extern bool BringWindowToTop(IntPtr hWnd);
    [DllImport("user32.dll")] public static extern bool AttachThreadInput(uint idAttach, uint idAttachTo, bool fAttach);
    [DllImport("kernel32.dll")] public static extern uint GetCurrentThreadId();
    [DllImport("dwmapi.dll")] public static extern int DwmGetWindowAttribute(IntPtr hwnd, int dwAttribute, out int pvAttribute, int cbAttribute);

    public const int GWL_EXSTYLE = -20;
    public const int WS_EX_TOOLWINDOW = 0x00000080;
    public const int DWMWA_CLOAKED = 14;
    public const int SW_RESTORE = 9;
    public const int SW_SHOW = 5;
    public const uint DESKTOP_READOBJECTS = 0x0001;

    [StructLayout(LayoutKind.Sequential)]
    public struct POINT { public int X; public int Y; }

    [StructLayout(LayoutKind.Sequential)]
    public struct MOUSEINPUT {
      public int dx;
      public int dy;
      public uint mouseData;
      public uint dwFlags;
      public uint time;
      public IntPtr dwExtraInfo;
    }

    [StructLayout(LayoutKind.Sequential)]
    public struct KEYBDINPUT {
      public ushort wVk;
      public ushort wScan;
      public uint dwFlags;
      public uint time;
      public IntPtr dwExtraInfo;
    }

    [StructLayout(LayoutKind.Explicit)]
    public struct INPUTUNION {
      [FieldOffset(0)] public MOUSEINPUT mi;
      [FieldOffset(0)] public KEYBDINPUT ki;
    }

    [StructLayout(LayoutKind.Sequential)]
    public struct INPUT {
      public uint type;
      public INPUTUNION u;
    }

    public static void EnableDpiAwareness() {
      try {
        // DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2 = (HANDLE)-4
        if (SetProcessDpiAwarenessContext(new IntPtr(-4))) return;
      } catch {}
      try { SetProcessDPIAware(); } catch {}
    }

    public static bool IsSecureDesktop() {
      IntPtr desk = IntPtr.Zero;
      try {
        desk = OpenInputDesktop(0, false, DESKTOP_READOBJECTS);
        if (desk == IntPtr.Zero) return true;
        return false;
      } catch {
        return false;
      } finally {
        if (desk != IntPtr.Zero) CloseDesktop(desk);
      }
    }

    public static void SendMouse(uint flags, int dx, int dy, uint data) {
      INPUT[] arr = new INPUT[1];
      arr[0].type = 0;
      arr[0].u.mi.dwFlags = flags;
      arr[0].u.mi.dx = dx;
      arr[0].u.mi.dy = dy;
      arr[0].u.mi.mouseData = data;
      SendInput(1, arr, Marshal.SizeOf(typeof(INPUT)));
    }

    public static void SendKey(ushort vk, bool up) {
      INPUT[] arr = new INPUT[1];
      arr[0].type = 1;
      arr[0].u.ki.wVk = vk;
      arr[0].u.ki.dwFlags = up ? 2u : 0u;
      SendInput(1, arr, Marshal.SizeOf(typeof(INPUT)));
    }

    public static void SendUnicodeChar(char ch, bool up) {
      INPUT[] arr = new INPUT[1];
      arr[0].type = 1;
      arr[0].u.ki.wVk = 0;
      arr[0].u.ki.wScan = ch;
      arr[0].u.ki.dwFlags = 4u | (up ? 2u : 0u);
      SendInput(1, arr, Marshal.SizeOf(typeof(INPUT)));
    }

    public static void SendCombo(ushort[] vks) {
      int n = vks.Length;
      if (n == 0) return;
      INPUT[] arr = new INPUT[n * 2];
      int k = 0;
      for (int i = 0; i < n; i++) {
        arr[k].type = 1;
        arr[k].u.ki.wVk = vks[i];
        arr[k].u.ki.dwFlags = 0;
        k++;
      }
      for (int i = n - 1; i >= 0; i--) {
        arr[k].type = 1;
        arr[k].u.ki.wVk = vks[i];
        arr[k].u.ki.dwFlags = 2;
        k++;
      }
      SendInput((uint)k, arr, Marshal.SizeOf(typeof(INPUT)));
    }
  }

  internal sealed class MonitorInfo {
    public int index;
    public string label;
    public bool primary;
    public int x;
    public int y;
    public int w;
    public int h;
  }

  internal sealed class TaskItem {
    public int Id;
    public string Op;
    public Dictionary<string, object> Req;
  }

  public static class Program {
    private static readonly object OutLock = new object();
    private static readonly JavaScriptSerializer Json = new JavaScriptSerializer { MaxJsonLength = 32 * 1024 * 1024 };
    private static readonly BlockingCollection<TaskItem> FrameQueue = new BlockingCollection<TaskItem>(8);
    private static readonly BlockingCollection<TaskItem> CtrlQueue = new BlockingCollection<TaskItem>(64);
    private static readonly Dictionary<string, ushort> VkMap = BuildVkMap();
    private static readonly ImageCodecInfo JpegCodec = FindJpegCodec();
    private static volatile bool Quitting = false;

    private static ImageCodecInfo FindJpegCodec() {
      foreach (ImageCodecInfo c in ImageCodecInfo.GetImageEncoders()) {
        if (string.Equals(c.MimeType, "image/jpeg", StringComparison.OrdinalIgnoreCase)) return c;
      }
      return null;
    }

    private static Dictionary<string, ushort> BuildVkMap() {
      var m = new Dictionary<string, ushort>(StringComparer.OrdinalIgnoreCase);
      m["lwin"] = 91; m["win"] = 91; m["rwin"] = 92;
      m["ctrl"] = 17; m["alt"] = 18; m["shift"] = 16;
      m["enter"] = 13; m["esc"] = 27; m["tab"] = 9;
      m["back"] = 8; m["backspace"] = 8; m["del"] = 46; m["ins"] = 45;
      m["space"] = 32;
      m["up"] = 38; m["down"] = 40; m["left"] = 37; m["right"] = 39;
      m["home"] = 36; m["end"] = 35; m["pgup"] = 33; m["pgdn"] = 34;
      m["caps"] = 20; m["num"] = 144; m["scroll"] = 145; m["prtsc"] = 44; m["apps"] = 93;
      m["-"] = 189; m["="] = 187; m["["] = 219; m["]"] = 221; m["\\"] = 220;
      m[";"] = 186; m["'"] = 222; m[","] = 188; m["."] = 190; m["/"] = 191; m["grave"] = 192; m[((char)96).ToString()] = 192;
      for (int i = 1; i <= 12; i++) m["f" + i] = (ushort)(111 + i);
      return m;
    }

    private static void Emit(Dictionary<string, object> obj) {
      string line = "#RD#" + Json.Serialize(obj);
      lock (OutLock) {
        Console.Out.WriteLine(line);
        Console.Out.Flush();
      }
    }

    private static int GetInt(Dictionary<string, object> d, string key, int defVal) {
      object v;
      if (d == null || !d.TryGetValue(key, out v) || v == null) return defVal;
      try { return Convert.ToInt32(v); } catch { return defVal; }
    }

    private static double GetDouble(Dictionary<string, object> d, string key, double defVal) {
      object v;
      if (d == null || !d.TryGetValue(key, out v) || v == null) return defVal;
      try { return Convert.ToDouble(v); } catch { return defVal; }
    }

    private static string GetString(Dictionary<string, object> d, string key, string defVal) {
      object v;
      if (d == null || !d.TryGetValue(key, out v) || v == null) return defVal;
      return Convert.ToString(v) ?? defVal;
    }

    private static bool GetBool(Dictionary<string, object> d, string key, bool defVal) {
      object v;
      if (d == null || !d.TryGetValue(key, out v) || v == null) return defVal;
      try { return Convert.ToBoolean(v); } catch { return defVal; }
    }

    private static List<MonitorInfo> GetMonitors() {
      Screen[] all = Screen.AllScreens;
      var list = new List<MonitorInfo>(all.Length);
      int idx = 0;
      foreach (Screen sc in all) {
        Rectangle b = sc.Bounds;
        list.Add(new MonitorInfo {
          index = idx,
          label = sc.Primary ? ("主屏 " + (idx + 1)) : ("屏幕 " + (idx + 1)),
          primary = sc.Primary,
          x = b.X,
          y = b.Y,
          w = b.Width,
          h = b.Height
        });
        idx++;
      }
      return list;
    }

    private static Rectangle ResolveCaptureRect(int displayIdx, out int resolvedIdx) {
      List<MonitorInfo> mons = GetMonitors();
      if (mons.Count == 0) {
        resolvedIdx = 0;
        return Rectangle.Empty;
      }
      if (displayIdx == -1 && mons.Count > 1) {
        resolvedIdx = -1;
        Rectangle r = new Rectangle(mons[0].x, mons[0].y, mons[0].w, mons[0].h);
        for (int i = 1; i < mons.Count; i++) {
          r = Rectangle.Union(r, new Rectangle(mons[i].x, mons[i].y, mons[i].w, mons[i].h));
        }
        return r;
      }
      if (displayIdx >= 0 && displayIdx < mons.Count) {
        resolvedIdx = displayIdx;
        MonitorInfo m = mons[displayIdx];
        return new Rectangle(m.x, m.y, m.w, m.h);
      }
      for (int i = 0; i < mons.Count; i++) {
        if (mons[i].primary) {
          resolvedIdx = i;
          return new Rectangle(mons[i].x, mons[i].y, mons[i].w, mons[i].h);
        }
      }
      resolvedIdx = 0;
      return new Rectangle(mons[0].x, mons[0].y, mons[0].w, mons[0].h);
    }

    private static string ComputeSampleHash(Bitmap bmp, int displayIdx, int scalePct, int q) {
      BitmapData data = bmp.LockBits(
        new Rectangle(0, 0, bmp.Width, bmp.Height),
        ImageLockMode.ReadOnly,
        PixelFormat.Format32bppArgb
      );
      try {
        int w = bmp.Width;
        int h = bmp.Height;
        int stride = Math.Abs(data.Stride);
        int rows = Math.Min(40, h);
        int cols = Math.Min(64, w);
        byte[] rowBuf = new byte[stride];
        ulong hash = 14695981039346656037UL;
        hash ^= (ulong)(displayIdx + 10); hash *= 1099511628211UL;
        hash ^= (ulong)scalePct; hash *= 1099511628211UL;
        hash ^= (ulong)q; hash *= 1099511628211UL;
        hash ^= (ulong)w; hash *= 1099511628211UL;
        hash ^= (ulong)h; hash *= 1099511628211UL;
        for (int ry = 0; ry < rows; ry++) {
          int y = rows <= 1 ? 0 : (int)((long)ry * (h - 1) / (rows - 1));
          IntPtr ptr = new IntPtr(data.Scan0.ToInt64() + (long)y * data.Stride);
          Marshal.Copy(ptr, rowBuf, 0, stride);
          for (int cx = 0; cx < cols; cx++) {
            int x = cols <= 1 ? 0 : (int)((long)cx * (w - 1) / (cols - 1));
            int off = x * 4;
            if (off + 2 < stride) {
              hash ^= rowBuf[off]; hash *= 1099511628211UL;
              hash ^= rowBuf[off + 1]; hash *= 1099511628211UL;
              hash ^= rowBuf[off + 2]; hash *= 1099511628211UL;
            }
          }
        }
        return hash.ToString("x16");
      } finally {
        bmp.UnlockBits(data);
      }
    }

    private static void HandleFrame(TaskItem item) {
      var resp = new Dictionary<string, object>();
      resp["id"] = item.Id;
      try {
        if (Native.IsSecureDesktop()) {
          resp["ok"] = false;
          resp["code"] = "SECURE_DESKTOP";
          resp["err"] = "当前处于锁屏或 UAC 安全桌面，Windows 限制应用截屏与操控";
          Emit(resp);
          return;
        }
        int displayReq = GetInt(item.Req, "display", 0);
        double scale = GetDouble(item.Req, "scale", 0.5);
        if (scale < 0.2) scale = 0.2;
        if (scale > 1.0) scale = 1.0;
        int q = GetInt(item.Req, "q", 55);
        if (q < 25) q = 25;
        if (q > 95) q = 95;
        string sinceHash = GetString(item.Req, "hash", "");

        int resolvedIdx;
        Rectangle rect = ResolveCaptureRect(displayReq, out resolvedIdx);
        if (rect.Width < 1 || rect.Height < 1) {
          resp["ok"] = false;
          resp["code"] = "NO_SCREEN";
          resp["err"] = "未检测到可用显示器";
          Emit(resp);
          return;
        }

        Native.POINT cp;
        int relCx = -1;
        int relCy = -1;
        if (Native.GetCursorPos(out cp)) {
          if (cp.X >= rect.X && cp.X < rect.X + rect.Width && cp.Y >= rect.Y && cp.Y < rect.Y + rect.Height) {
            relCx = cp.X - rect.X;
            relCy = cp.Y - rect.Y;
          }
        }

        int scalePct = (int)Math.Round(scale * 100.0);
        using (Bitmap full = new Bitmap(rect.Width, rect.Height, PixelFormat.Format32bppArgb)) {
          using (Graphics g = Graphics.FromImage(full)) {
            g.CopyFromScreen(rect.X, rect.Y, 0, 0, rect.Size, CopyPixelOperation.SourceCopy);
          }

          string frameHash = ComputeSampleHash(full, resolvedIdx, scalePct, q);
          if (!string.IsNullOrEmpty(sinceHash) && string.Equals(sinceHash, frameHash, StringComparison.Ordinal)) {
            resp["ok"] = true;
            resp["unchanged"] = true;
            resp["hash"] = frameHash;
            resp["display"] = resolvedIdx;
            resp["w"] = rect.Width;
            resp["h"] = rect.Height;
            resp["cx"] = relCx;
            resp["cy"] = relCy;
            Emit(resp);
            return;
          }

          int fw = Math.Max(1, (int)Math.Round(rect.Width * scale));
          int fh = Math.Max(1, (int)Math.Round(rect.Height * scale));
          Bitmap outBmp = full;
          Bitmap scaledBmp = null;
          try {
            if (fw != rect.Width || fh != rect.Height) {
              scaledBmp = new Bitmap(fw, fh, PixelFormat.Format24bppRgb);
              using (Graphics g2 = Graphics.FromImage(scaledBmp)) {
                g2.InterpolationMode = InterpolationMode.Bilinear;
                g2.CompositingQuality = CompositingQuality.HighSpeed;
                g2.PixelOffsetMode = PixelOffsetMode.Half;
                g2.DrawImage(full, new Rectangle(0, 0, fw, fh), new Rectangle(0, 0, rect.Width, rect.Height), GraphicsUnit.Pixel);
              }
              outBmp = scaledBmp;
            }

            byte[] bytes;
            using (MemoryStream ms = new MemoryStream()) {
              if (JpegCodec != null) {
                using (EncoderParameters ep = new EncoderParameters(1)) {
                  ep.Param[0] = new EncoderParameter(System.Drawing.Imaging.Encoder.Quality, (long)q);
                  outBmp.Save(ms, JpegCodec, ep);
                }
              } else {
                outBmp.Save(ms, ImageFormat.Jpeg);
              }
              bytes = ms.ToArray();
            }

            resp["ok"] = true;
            resp["unchanged"] = false;
            resp["hash"] = frameHash;
            resp["display"] = resolvedIdx;
            resp["w"] = rect.Width;
            resp["h"] = rect.Height;
            resp["fw"] = fw;
            resp["fh"] = fh;
            resp["cx"] = relCx;
            resp["cy"] = relCy;
            resp["b64"] = Convert.ToBase64String(bytes);
            Emit(resp);
          } finally {
            if (scaledBmp != null) scaledBmp.Dispose();
          }
        }
      } catch (Exception ex) {
        resp["ok"] = false;
        if (Native.IsSecureDesktop()) {
          resp["code"] = "SECURE_DESKTOP";
          resp["err"] = "当前处于锁屏或 UAC 安全桌面，Windows 限制应用截屏与操控";
        } else {
          resp["code"] = "CAPTURE_FAILED";
          resp["err"] = ex.Message;
        }
        Emit(resp);
      }
    }

    private static List<Dictionary<string, object>> EnumTopWindows() {
      var list = new List<Dictionary<string, object>>();
      IntPtr fg = Native.GetForegroundWindow();
      uint selfPid = (uint)Process.GetCurrentProcess().Id;
      Native.EnumWindows((hWnd, lParam) => {
        if (!Native.IsWindowVisible(hWnd)) return true;
        int len = Native.GetWindowTextLength(hWnd);
        if (len <= 0) return true;
        int exStyle = Native.GetWindowLong(hWnd, Native.GWL_EXSTYLE);
        if ((exStyle & Native.WS_EX_TOOLWINDOW) != 0) return true;
        int cloaked = 0;
        try {
          if (Native.DwmGetWindowAttribute(hWnd, Native.DWMWA_CLOAKED, out cloaked, Marshal.SizeOf(typeof(int))) == 0 && cloaked != 0) {
            return true;
          }
        } catch {}
        var sb = new StringBuilder(len + 1);
        Native.GetWindowText(hWnd, sb, sb.Capacity);
        string title = sb.ToString().Trim();
        if (title.Length == 0) return true;
        if (title == "Program Manager" || title == "Windows Input Experience") return true;
        uint pid = 0;
        Native.GetWindowThreadProcessId(hWnd, out pid);
        if (pid == selfPid) return true;
        string procName = "";
        try {
          using (Process p = Process.GetProcessById((int)pid)) {
            procName = p.ProcessName;
          }
        } catch {}
        list.Add(new Dictionary<string, object> {
          { "hwnd", hWnd.ToInt64().ToString() },
          { "title", title.Length > 120 ? title.Substring(0, 120) : title },
          { "process", procName },
          { "active", hWnd == fg },
          { "minimized", Native.IsIconic(hWnd) }
        });
        return list.Count < 32;
      }, IntPtr.Zero);
      return list;
    }

    private static bool FocusWindow(long hwndVal) {
      IntPtr hWnd = new IntPtr(hwndVal);
      if (hWnd == IntPtr.Zero) return false;
      if (Native.IsIconic(hWnd)) {
        Native.ShowWindow(hWnd, Native.SW_RESTORE);
      } else {
        Native.ShowWindow(hWnd, Native.SW_SHOW);
      }
      IntPtr fg = Native.GetForegroundWindow();
      uint fgPid;
      uint targetPid;
      uint fgTid = fg != IntPtr.Zero ? Native.GetWindowThreadProcessId(fg, out fgPid) : 0;
      uint targetTid = Native.GetWindowThreadProcessId(hWnd, out targetPid);
      uint curTid = Native.GetCurrentThreadId();
      bool attachedFg = false;
      bool attachedTarget = false;
      try {
        if (fgTid != 0 && fgTid != curTid) attachedFg = Native.AttachThreadInput(curTid, fgTid, true);
        if (targetTid != 0 && targetTid != curTid) attachedTarget = Native.AttachThreadInput(curTid, targetTid, true);
        Native.BringWindowToTop(hWnd);
        Native.SetForegroundWindow(hWnd);
      } finally {
        if (attachedTarget) Native.AttachThreadInput(curTid, targetTid, false);
        if (attachedFg) Native.AttachThreadInput(curTid, fgTid, false);
      }
      return true;
    }

    private static void HandleCtrl(TaskItem item) {
      var resp = new Dictionary<string, object>();
      resp["id"] = item.Id;
      try {
        switch (item.Op) {
          case "info": {
            List<MonitorInfo> mons = GetMonitors();
            int primaryIdx = 0;
            for (int i = 0; i < mons.Count; i++) {
              if (mons[i].primary) { primaryIdx = i; break; }
            }
            var monList = new List<Dictionary<string, object>>(mons.Count);
            foreach (MonitorInfo m in mons) {
              monList.Add(new Dictionary<string, object> {
                { "index", m.index },
                { "label", m.label },
                { "primary", m.primary },
                { "x", m.x },
                { "y", m.y },
                { "w", m.w },
                { "h", m.h }
              });
            }
            resp["ok"] = true;
            resp["monitors"] = monList;
            resp["primary"] = primaryIdx;
            resp["w"] = mons.Count > 0 ? mons[primaryIdx].w : 0;
            resp["h"] = mons.Count > 0 ? mons[primaryIdx].h : 0;
            resp["secureDesktop"] = Native.IsSecureDesktop();
            break;
          }
          case "mouse": {
            string mop = GetString(item.Req, "mop", "");
            int displayReq = GetInt(item.Req, "display", 0);
            int resolvedIdx;
            Rectangle rect = ResolveCaptureRect(displayReq, out resolvedIdx);
            int relX = GetInt(item.Req, "x", 0);
            int relY = GetInt(item.Req, "y", 0);
            int absX = rect.X + Math.Max(0, Math.Min(Math.Max(0, rect.Width - 1), relX));
            int absY = rect.Y + Math.Max(0, Math.Min(Math.Max(0, rect.Height - 1), relY));
            int delta = GetInt(item.Req, "delta", 0);
            switch (mop) {
              case "move":
                Native.SetCursorPos(absX, absY);
                break;
              case "click":
                Native.SetCursorPos(absX, absY);
                Native.SendMouse(2, 0, 0, 0);
                Native.SendMouse(4, 0, 0, 0);
                break;
              case "dclick":
                Native.SetCursorPos(absX, absY);
                Native.SendMouse(2, 0, 0, 0); Native.SendMouse(4, 0, 0, 0);
                Native.SendMouse(2, 0, 0, 0); Native.SendMouse(4, 0, 0, 0);
                break;
              case "right":
                Native.SetCursorPos(absX, absY);
                Native.SendMouse(8, 0, 0, 0);
                Native.SendMouse(16, 0, 0, 0);
                break;
              case "middle":
                Native.SetCursorPos(absX, absY);
                Native.SendMouse(32, 0, 0, 0);
                Native.SendMouse(64, 0, 0, 0);
                break;
              case "mdown":
                Native.SetCursorPos(absX, absY);
                Native.SendMouse(2, 0, 0, 0);
                break;
              case "mup":
                Native.SendMouse(4, 0, 0, 0);
                break;
              case "wheel": {
                uint ud = unchecked((uint)delta);
                Native.SendMouse(0x0800, 0, 0, ud);
                break;
              }
              case "hwheel": {
                uint ud = unchecked((uint)delta);
                Native.SendMouse(0x1000, 0, 0, ud);
                break;
              }
              default:
                throw new Exception("bad mop " + mop);
            }
            resp["ok"] = true;
            break;
          }
          case "key": {
            object rawKeys;
            if (!item.Req.TryGetValue("keys", out rawKeys) || rawKeys == null) throw new Exception("keys required");
            var arr = rawKeys as object[];
            if (arr == null) {
              var listObj = rawKeys as System.Collections.ArrayList;
              if (listObj != null) arr = listObj.ToArray();
            }
            if (arr == null || arr.Length == 0) throw new Exception("keys required");
            if (arr.Length > 6) throw new Exception("too many keys");
            var vks = new List<ushort>(arr.Length);
            foreach (object kObj in arr) {
              string nm = (Convert.ToString(kObj) ?? "").Trim().ToLowerInvariant();
              ushort vk;
              if (nm.Length == 1 && ((nm[0] >= '0' && nm[0] <= '9') || (nm[0] >= 'a' && nm[0] <= 'z'))) {
                vks.Add((ushort)char.ToUpperInvariant(nm[0]));
              } else if (VkMap.TryGetValue(nm, out vk)) {
                vks.Add(vk);
              } else {
                throw new Exception("bad key " + nm);
              }
            }
            Native.SendCombo(vks.ToArray());
            resp["ok"] = true;
            break;
          }
          case "text": {
            string t = GetString(item.Req, "text", "");
            bool paste = GetBool(item.Req, "paste", false);
            if (paste && t.Length > 0) {
              Clipboard.SetText(t);
              Thread.Sleep(25);
              Native.SendCombo(new ushort[] { 17, (ushort)'V' });
            } else {
              foreach (char ch in t) {
                if (ch == '\r') continue;
                if (ch == '\n') {
                  Native.SendKey(13, false);
                  Native.SendKey(13, true);
                } else {
                  Native.SendUnicodeChar(ch, false);
                  Native.SendUnicodeChar(ch, true);
                }
              }
            }
            resp["ok"] = true;
            resp["typed"] = t.Length;
            break;
          }
          case "clip_get": {
            string txt = "";
            if (Clipboard.ContainsText()) {
              txt = Clipboard.GetText() ?? "";
              if (txt.Length > 32768) txt = txt.Substring(0, 32768);
            }
            resp["ok"] = true;
            resp["text"] = txt;
            break;
          }
          case "clip_set": {
            string txt = GetString(item.Req, "text", "");
            bool paste = GetBool(item.Req, "paste", false);
            if (txt.Length == 0) {
              Clipboard.Clear();
            } else {
              Clipboard.SetText(txt);
              if (paste) {
                Thread.Sleep(25);
                Native.SendCombo(new ushort[] { 17, (ushort)'V' });
              }
            }
            resp["ok"] = true;
            resp["length"] = txt.Length;
            break;
          }
          case "windows": {
            resp["ok"] = true;
            resp["windows"] = EnumTopWindows();
            break;
          }
          case "focus_window": {
            string rawHwnd = GetString(item.Req, "hwnd", "");
            long hwndVal;
            if (!long.TryParse(rawHwnd, out hwndVal) || hwndVal == 0) throw new Exception("bad hwnd");
            resp["ok"] = FocusWindow(hwndVal);
            break;
          }
          case "stop": {
            Quitting = true;
            resp["ok"] = true;
            break;
          }
          default:
            throw new Exception("bad op " + item.Op);
        }
      } catch (Exception ex) {
        resp["ok"] = false;
        resp["err"] = ex.Message;
      }
      Emit(resp);
    }

    [STAThread]
    public static void Main(string[] args) {
      Native.EnableDpiAwareness();
      try { Console.InputEncoding = Encoding.UTF8; } catch {}
      try { Console.OutputEncoding = Encoding.UTF8; } catch {}

      Thread frameThread = new Thread(() => {
        foreach (TaskItem item in FrameQueue.GetConsumingEnumerable()) {
          if (Quitting) break;
          HandleFrame(item);
        }
      }) { IsBackground = true, Name = "RdFrame" };
      frameThread.Start();

      Thread ctrlThread = new Thread(() => {
        foreach (TaskItem item in CtrlQueue.GetConsumingEnumerable()) {
          HandleCtrl(item);
          if (Quitting) break;
        }
      }) { IsBackground = true, Name = "RdCtrl" };
      ctrlThread.SetApartmentState(ApartmentState.STA);
      ctrlThread.Start();

      List<MonitorInfo> mons = GetMonitors();
      var ready = new Dictionary<string, object> {
        { "id", 0 },
        { "ok", true },
        { "op", "ready" },
        { "monitors", mons.Count }
      };
      Emit(ready);

      string line;
      while (!Quitting && (line = Console.In.ReadLine()) != null) {
        line = line.Trim();
        if (line.Length == 0) continue;
        try {
          var req = Json.Deserialize<Dictionary<string, object>>(line);
          if (req == null) continue;
          int id = GetInt(req, "id", 0);
          string op = GetString(req, "op", "");
          var item = new TaskItem { Id = id, Op = op, Req = req };
          if (op == "frame") {
            if (!FrameQueue.TryAdd(item)) {
              Emit(new Dictionary<string, object> { { "id", id }, { "ok", false }, { "err", "抓帧队列繁忙" } });
            }
          } else {
            CtrlQueue.Add(item);
          }
          if (op == "stop") break;
        } catch (Exception ex) {
          Emit(new Dictionary<string, object> { { "id", 0 }, { "ok", false }, { "err", ex.Message } });
        }
      }

      Quitting = true;
      FrameQueue.CompleteAdding();
      CtrlQueue.CompleteAdding();
      ctrlThread.Join(1000);
      frameThread.Join(1000);
    }
  }
}
`;
const HELPER_HASH = createHash("sha256").update(HELPER_CS_SOURCE).digest("hex").slice(0, 10);
const findCscExe = () => {
	const winDir = process.env.WINDIR ?? "C:\\Windows";
	const candidates = [join(winDir, "Microsoft.NET", "Framework64", "v4.0.30319", "csc.exe"), join(winDir, "Microsoft.NET", "Framework", "v4.0.30319", "csc.exe")];
	for (const c of candidates) if (existsSync(c)) return c;
	return null;
};
const ensureHelperExe = async (logFile) => {
	const cacheDir = join(dshHome(), "cache");
	mkdirSync(cacheDir, { recursive: true });
	const exePath = join(cacheDir, `rd-helper-${HELPER_HASH}.exe`);
	if (existsSync(exePath)) return exePath;
	const csc = findCscExe();
	if (csc === null) throw new Error("未找到 Windows .NET 4.x 编译环境 (csc.exe)");
	const srcPath = join(cacheDir, `rd-helper-${HELPER_HASH}.cs`);
	const tmpExe = join(cacheDir, `rd-helper-${HELPER_HASH}.${String(process.pid)}.tmp.exe`);
	writeFileSync(srcPath, HELPER_CS_SOURCE, "utf8");
	await new Promise((resolve, reject) => {
		execFile(csc, [
			"/nologo",
			"/optimize+",
			"/target:exe",
			`/out:${tmpExe}`,
			"/reference:System.Drawing.dll",
			"/reference:System.Windows.Forms.dll",
			"/reference:System.Web.Extensions.dll",
			srcPath
		], {
			timeout: COMPILE_TIMEOUT_MS,
			windowsHide: true
		}, (err, stdout, stderr) => {
			if (err) {
				const detail = (stdout || stderr || err.message).trim().slice(0, 320);
				reject(/* @__PURE__ */ new Error(`远程桌面助手编译失败: ${detail}`));
				return;
			}
			resolve();
		});
	});
	if (!existsSync(exePath)) try {
		const { renameSync } = await import("node:fs");
		renameSync(tmpExe, exePath);
	} catch {
		if (!existsSync(exePath)) throw new Error("远程桌面助手落盘失败");
	}
	record(logFile, `rd helper compiled hash=${HELPER_HASH}`);
	return exePath;
};
const parseRdLine = (raw) => {
	try {
		const parsed = JSON.parse(raw);
		if (parsed !== null && typeof parsed === "object" && !Array.isArray(parsed)) return parsed;
	} catch {}
	return null;
};
const clampInt = (v, lo, hi) => {
	const n = Number(v);
	if (!Number.isFinite(n)) return lo;
	return Math.min(Math.max(Math.trunc(n), lo), hi);
};
function createRemoteDesktopRoutes(logFile) {
	let worker = null;
	let starting = null;
	let stdoutBuf = "";
	let nextReqId = 1;
	const pending = /* @__PURE__ */ new Map();
	let readyResolve = null;
	let compilePromise = null;
	let frameInflight = null;
	const rejectAllPending = (reason) => {
		for (const [id, entry] of pending) {
			clearTimeout(entry.timer);
			pending.delete(id);
			entry.reject(new Error(reason));
		}
	};
	const killWorker = () => {
		const w = worker;
		worker = null;
		starting = null;
		frameInflight = null;
		if (w === null) return;
		const pid = w.proc.pid;
		if (typeof pid === "number" && pid > 0) execFile("taskkill", [
			"/PID",
			String(pid),
			"/T",
			"/F"
		], { windowsHide: true }, () => {});
		try {
			w.proc.kill();
		} catch {}
		rejectAllPending("远程桌面工作进程已停止");
	};
	const handleLine = (lineRaw) => {
		const line = lineRaw.trim();
		if (!line.startsWith("#RD#")) return;
		const parsed = parseRdLine(line.slice(4));
		if (parsed === null) return;
		const id = typeof parsed.id === "number" ? parsed.id : 0;
		if (id === 0 && readyResolve !== null) {
			const r = readyResolve;
			readyResolve = null;
			r(parsed);
			return;
		}
		const entry = pending.get(id);
		if (entry !== void 0) {
			clearTimeout(entry.timer);
			pending.delete(id);
			if (worker !== null && parsed.ok === true) worker.lastActiveAt = Date.now();
			entry.resolve(parsed);
		}
	};
	const ensureWorker = async () => {
		if (worker !== null) return worker;
		if (starting !== null) return await starting;
		starting = (async () => {
			if (compilePromise === null) compilePromise = ensureHelperExe(logFile).catch((err) => {
				compilePromise = null;
				throw err;
			});
			const exePath = await compilePromise;
			return await new Promise((resolve, reject) => {
				let proc;
				try {
					proc = spawn(exePath, [], {
						stdio: [
							"pipe",
							"pipe",
							"pipe"
						],
						windowsHide: true
					});
				} catch (error) {
					reject(error instanceof Error ? error : new Error(String(error)));
					return;
				}
				const handle = {
					proc,
					lastActiveAt: Date.now()
				};
				worker = handle;
				stdoutBuf = "";
				let settled = false;
				const failStart = (msg) => {
					if (settled) return;
					settled = true;
					clearTimeout(timer);
					readyResolve = null;
					killWorker();
					reject(new Error(msg));
				};
				const timer = setTimeout(() => {
					failStart("远程桌面助手启动超时");
				}, STARTUP_TIMEOUT_MS);
				readyResolve = (ready) => {
					if (settled) return;
					settled = true;
					clearTimeout(timer);
					if (ready.ok === true) resolve(handle);
					else {
						killWorker();
						reject(new Error(typeof ready.err === "string" && ready.err !== "" ? ready.err : "远程桌面助手启动失败"));
					}
				};
				proc.stdout.on("data", (buf) => {
					stdoutBuf += buf.toString("utf8");
					let idx = stdoutBuf.indexOf("\n");
					while (idx >= 0) {
						const line = stdoutBuf.slice(0, idx);
						stdoutBuf = stdoutBuf.slice(idx + 1);
						handleLine(line);
						idx = stdoutBuf.indexOf("\n");
					}
				});
				proc.stderr.on("data", (buf) => {
					const tail = buf.toString("utf8").trim();
					if (tail !== "") record(logFile, `rd helper stderr: ${tail.slice(0, 300)}`);
				});
				proc.on("error", (err) => {
					failStart(`远程桌面助手无法启动: ${err.message}`);
				});
				proc.on("exit", () => {
					if (!settled) failStart("远程桌面助手启动过程中意外退出");
					if (worker === handle) {
						worker = null;
						rejectAllPending("远程桌面助手已退出");
					}
				});
			});
		})();
		try {
			return await starting;
		} finally {
			starting = null;
		}
	};
	/** 发送并发协议指令：控制与抓帧按独立线程并行处理，不互相堵塞。 */
	const sendCmd = async (cmd, timeoutMs = OP_TIMEOUT_MS) => {
		const w = await ensureWorker();
		w.lastActiveAt = Date.now();
		const id = nextReqId++;
		if (nextReqId > 1e9) nextReqId = 1;
		return await new Promise((resolve, reject) => {
			const timer = setTimeout(() => {
				pending.delete(id);
				reject(/* @__PURE__ */ new Error("远控指令超时"));
			}, timeoutMs);
			pending.set(id, {
				resolve,
				reject,
				timer
			});
			try {
				w.proc.stdin.write(`${JSON.stringify({
					...cmd,
					id
				})}\n`, "utf8");
			} catch (error) {
				clearTimeout(timer);
				pending.delete(id);
				killWorker();
				reject(error instanceof Error ? error : new Error(String(error)));
			}
		});
	};
	const sweepTimer = setInterval(() => {
		const w = worker;
		if (w !== null && Date.now() - w.lastActiveAt > IDLE_TTL_MS$1) {
			killWorker();
			record(logFile, "rd helper idle-reclaimed");
		}
	}, 6e4);
	sweepTimer.unref?.();
	const tryHandle = async (req, res, url, path, method) => {
		if (!path.startsWith("/api/rd/")) return false;
		const sub = path.slice(8).replace(/\/+$/, "");
		if (sub === "stop" && method === "POST") {
			killWorker();
			send(res, 200, { ok: true });
			return true;
		}
		if (!allowRemoteDesktop()) {
			send(res, 403, {
				ok: false,
				code: "RD_DISABLED",
				error: "电脑端尚未开启远程桌面权限，请在电脑端 DSH 设置 -> Agent Mobile 中开启「允许远程桌面」"
			});
			return true;
		}
		if (process.platform !== "win32") {
			send(res, 501, {
				ok: false,
				code: "UNSUPPORTED_OS",
				error: "远程桌面目前仅支持 Windows 电脑端"
			});
			return true;
		}
		if (sub === "info" && method === "GET") {
			const r = await sendCmd({ op: "info" });
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "读取屏幕信息失败"
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				enabled: true,
				platform: process.platform,
				monitors: Array.isArray(r.monitors) ? r.monitors : [],
				primary: typeof r.primary === "number" ? r.primary : 0,
				w: typeof r.w === "number" ? r.w : 0,
				h: typeof r.h === "number" ? r.h : 0,
				secureDesktop: r.secureDesktop === true
			});
			return true;
		}
		if (sub === "frame" && method === "GET") {
			const displayRaw = Number(url.searchParams.get("display") ?? "0");
			const display = Number.isFinite(displayRaw) ? clampInt(displayRaw, -1, 16) : 0;
			const scaleRaw = Number(url.searchParams.get("scale") ?? "0.5");
			const scale = Number.isFinite(scaleRaw) ? Math.min(Math.max(scaleRaw, .2), 1) : .5;
			const qRaw = Number(url.searchParams.get("q") ?? "55");
			const q = Number.isFinite(qRaw) ? clampInt(qRaw, 25, 95) : 55;
			const hash = (url.searchParams.get("hash") ?? "").trim().slice(0, 32);
			const t0 = Date.now();
			const prevFrame = frameInflight;
			const runFrame = (async () => {
				if (prevFrame !== null) await prevFrame.catch(() => void 0);
				return await sendCmd({
					op: "frame",
					display,
					scale,
					q,
					hash
				}, 12e3);
			})();
			frameInflight = runFrame;
			let r;
			try {
				r = await runFrame;
			} finally {
				if (frameInflight === runFrame) frameInflight = null;
			}
			if (r.ok !== true) {
				const code = typeof r.code === "string" ? r.code : "CAPTURE_FAILED";
				send(res, code === "SECURE_DESKTOP" ? 423 : 500, {
					ok: false,
					code,
					error: typeof r.err === "string" && r.err !== "" ? r.err : "截屏失败（可能处于锁屏或 UAC 安全桌面）"
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				unchanged: r.unchanged === true,
				hash: typeof r.hash === "string" ? r.hash : "",
				display: typeof r.display === "number" ? r.display : display,
				w: typeof r.w === "number" ? r.w : 0,
				h: typeof r.h === "number" ? r.h : 0,
				fw: typeof r.fw === "number" ? r.fw : 0,
				fh: typeof r.fh === "number" ? r.fh : 0,
				scale,
				cx: typeof r.cx === "number" ? r.cx : -1,
				cy: typeof r.cy === "number" ? r.cy : -1,
				b64: typeof r.b64 === "string" ? r.b64 : "",
				ms: Date.now() - t0
			});
			return true;
		}
		if (sub === "input" && method === "POST") {
			const body = await readJson(req, 64 * 1024);
			let cmd = null;
			if (typeof body.text === "string") {
				const text = body.text.slice(0, 8192);
				if (text !== "") cmd = {
					op: "text",
					text,
					paste: body.paste === true
				};
			}
			if (cmd === null && Array.isArray(body.keys)) {
				const names = body.keys.filter((k) => typeof k === "string" && k.length > 0 && k.length <= 12).slice(0, 6);
				if (names.length > 0) cmd = {
					op: "key",
					keys: names
				};
			}
			if (cmd === null && typeof body.mop === "string") {
				const mop = body.mop;
				if (![
					"move",
					"click",
					"dclick",
					"right",
					"middle",
					"mdown",
					"mup",
					"wheel",
					"hwheel"
				].includes(mop)) {
					send(res, 400, {
						ok: false,
						error: "不支持的鼠标动作"
					});
					return true;
				}
				cmd = {
					op: "mouse",
					mop,
					display: clampInt(body.display ?? 0, -1, 16),
					x: clampInt(body.x, 0, 32768),
					y: clampInt(body.y, 0, 32768),
					delta: clampInt(body.delta, -1200, 1200)
				};
			}
			if (cmd === null) {
				send(res, 400, {
					ok: false,
					error: "缺少 text / keys / mop 参数"
				});
				return true;
			}
			const r = await sendCmd(cmd);
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "输入注入失败"
				});
				return true;
			}
			send(res, 200, { ok: true });
			return true;
		}
		if (sub === "clipboard" && method === "GET") {
			const r = await sendCmd({ op: "clip_get" });
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "读取剪贴板失败"
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				text: typeof r.text === "string" ? r.text : ""
			});
			return true;
		}
		if (sub === "clipboard" && method === "POST") {
			const body = await readJson(req, 128 * 1024);
			const text = typeof body.text === "string" ? body.text.slice(0, 32768) : "";
			const paste = body.paste === true;
			const r = await sendCmd({
				op: "clip_set",
				text,
				paste
			});
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "写入剪贴板失败"
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				length: text.length
			});
			return true;
		}
		if (sub === "windows" && method === "GET") {
			const r = await sendCmd({ op: "windows" });
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "枚举窗口失败"
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				windows: Array.isArray(r.windows) ? r.windows : []
			});
			return true;
		}
		if (sub === "windows/focus" && method === "POST") {
			const body = await readJson(req, 8 * 1024);
			const hwnd = typeof body.hwnd === "string" ? body.hwnd.trim() : "";
			if (!/^-?\d{1,20}$/.test(hwnd)) {
				send(res, 400, {
					ok: false,
					error: "无效的窗口句柄"
				});
				return true;
			}
			const r = await sendCmd({
				op: "focus_window",
				hwnd
			});
			if (r.ok !== true) {
				send(res, 500, {
					ok: false,
					error: typeof r.err === "string" ? r.err : "切换窗口失败"
				});
				return true;
			}
			send(res, 200, { ok: true });
			return true;
		}
		send(res, 404, {
			ok: false,
			error: "not found",
			path
		});
		return true;
	};
	const dispose = () => {
		clearInterval(sweepTimer);
		killWorker();
	};
	return {
		tryHandle,
		stopWorker: killWorker,
		dispose
	};
}
//#endregion
//#region src/export-zip.ts
/**
* 会话日志导出工具：生成完整 Markdown 与零外部依赖的标准 ZIP 压缩包（仅用 `node:zlib`）。
*/
function computeCrc32(buf) {
	return zlib.crc32(buf) >>> 0;
}
function dosDateTime(date) {
	const year = Math.max(1980, Math.min(2107, date.getFullYear()));
	const month = date.getMonth() + 1;
	const day = date.getDate();
	const hours = date.getHours();
	const minutes = date.getMinutes();
	const seconds = Math.floor(date.getSeconds() / 2);
	return {
		dosTime: hours << 11 | minutes << 5 | seconds,
		dosDate: year - 1980 << 9 | month << 5 | day
	};
}
/** 构造规范的 PKZIP 归档字节（DEFLATE 压缩，UTF-8 文件名标志位）。 */
function buildZipBuffer(entries, now = /* @__PURE__ */ new Date()) {
	const { dosTime, dosDate } = dosDateTime(now);
	const localParts = [];
	const centralParts = [];
	let offset = 0;
	for (const entry of entries) {
		const nameBuf = Buffer.from(entry.name.replace(/\\/g, "/"), "utf8");
		const rawBuf = Buffer.isBuffer(entry.data) ? entry.data : Buffer.from(entry.data, "utf8");
		const crc = computeCrc32(rawBuf);
		const deflated = zlib.deflateRawSync(rawBuf);
		const useDeflate = deflated.length < rawBuf.length;
		const method = useDeflate ? 8 : 0;
		const compBuf = useDeflate ? deflated : rawBuf;
		const localHeader = Buffer.alloc(30);
		localHeader.writeUInt32LE(67324752, 0);
		localHeader.writeUInt16LE(20, 4);
		localHeader.writeUInt16LE(2048, 6);
		localHeader.writeUInt16LE(method, 8);
		localHeader.writeUInt16LE(dosTime, 10);
		localHeader.writeUInt16LE(dosDate, 12);
		localHeader.writeUInt32LE(crc, 14);
		localHeader.writeUInt32LE(compBuf.length, 18);
		localHeader.writeUInt32LE(rawBuf.length, 22);
		localHeader.writeUInt16LE(nameBuf.length, 26);
		localHeader.writeUInt16LE(0, 28);
		localParts.push(localHeader, nameBuf, compBuf);
		const cdHeader = Buffer.alloc(46);
		cdHeader.writeUInt32LE(33639248, 0);
		cdHeader.writeUInt16LE(20, 4);
		cdHeader.writeUInt16LE(20, 6);
		cdHeader.writeUInt16LE(2048, 8);
		cdHeader.writeUInt16LE(method, 10);
		cdHeader.writeUInt16LE(dosTime, 12);
		cdHeader.writeUInt16LE(dosDate, 14);
		cdHeader.writeUInt32LE(crc, 16);
		cdHeader.writeUInt32LE(compBuf.length, 20);
		cdHeader.writeUInt32LE(rawBuf.length, 24);
		cdHeader.writeUInt16LE(nameBuf.length, 28);
		cdHeader.writeUInt16LE(0, 30);
		cdHeader.writeUInt16LE(0, 32);
		cdHeader.writeUInt16LE(0, 34);
		cdHeader.writeUInt16LE(0, 36);
		cdHeader.writeUInt32LE(0, 38);
		cdHeader.writeUInt32LE(offset, 42);
		centralParts.push(cdHeader, nameBuf);
		offset += localHeader.length + nameBuf.length + compBuf.length;
	}
	const centralDir = Buffer.concat(centralParts);
	const eocd = Buffer.alloc(22);
	eocd.writeUInt32LE(101010256, 0);
	eocd.writeUInt16LE(0, 4);
	eocd.writeUInt16LE(0, 6);
	eocd.writeUInt16LE(entries.length, 8);
	eocd.writeUInt16LE(entries.length, 10);
	eocd.writeUInt32LE(centralDir.length, 12);
	eocd.writeUInt32LE(offset, 16);
	eocd.writeUInt16LE(0, 20);
	return Buffer.concat([
		...localParts,
		centralDir,
		eocd
	]);
}
/** 将会话消息轨迹渲染为清晰可读的 Markdown 导出文本。 */
function renderSessionMarkdown(options) {
	const exportedAt = options.exportedAt ?? (/* @__PURE__ */ new Date()).toISOString();
	const lines = [
		`# ${options.title || options.sessionId}`,
		"",
		`- 会话 ID: \`${options.sessionId}\``,
		...options.cwd !== "" ? [`- 工作目录: \`${options.cwd}\``] : [],
		`- 导出时间: ${exportedAt}`,
		`- 轮次 / 步骤 / 工具调用: ${String(options.stats.turns)} / ${String(options.stats.steps)} / ${String(options.stats.toolCalls)}`,
		`- Token 统计: 输入 ${String(options.stats.tokens.uncachedInputTokens)} · 输出 ${String(options.stats.tokens.outputTokens)} · 缓存命中 ${String(options.stats.tokens.cacheReadTokens)}`,
		"",
		"---",
		""
	];
	for (const msg of options.messages) {
		const roleLabel = msg.role === "user" ? "用户" : "助手";
		const ts = msg.time > 0 ? ` (${new Date(msg.time).toISOString()})` : "";
		lines.push(`## ${roleLabel}${ts}`);
		lines.push("");
		if (msg.thinking !== void 0 && msg.thinking.trim() !== "") {
			lines.push("<details>");
			lines.push("<summary>思考过程</summary>");
			lines.push("");
			lines.push(msg.thinking.trim());
			lines.push("");
			lines.push("</details>");
			lines.push("");
		}
		if (msg.tools !== void 0 && msg.tools.length > 0) {
			lines.push("**工具调用:**");
			for (const tool of msg.tools) {
				const summary = tool.summary !== "" ? ` — ${tool.summary}` : "";
				lines.push(`- \`${tool.name}\` [${tool.status}]${summary}`);
			}
			lines.push("");
		}
		if (msg.text.trim() !== "") {
			lines.push(msg.text.trim());
			lines.push("");
		}
		if (msg.images !== void 0 && msg.images.length > 0) {
			lines.push(`> 附带 ${String(msg.images.length)} 张图片附件`);
			lines.push("");
		}
	}
	return `${lines.join("\n").trimEnd()}\n`;
}
/** 构造导出元数据 JSON 字符串。 */
function buildExportMetaJson(options) {
	return `${JSON.stringify({
		sessionId: options.sessionId,
		title: options.title,
		cwd: options.cwd,
		exportedAt: options.exportedAt,
		host: hostname(),
		pluginVersion: VERSION,
		messageCount: options.messageCount,
		stats: options.stats
	}, null, 2)}\n`;
}
//#endregion
//#region src/routes/sessions.ts
const ADD_SECTION_COMMANDS = /* @__PURE__ */ new Set([
	"file",
	"goal",
	"plan",
	"feedback"
]);
const FALLBACK_COMMANDS = [
	{
		name: "file",
		description: "添加文件到当前对话",
		section: "add"
	},
	{
		name: "goal",
		description: "设置或管理会话目标",
		hint: "<目标内容>",
		section: "add"
	},
	{
		name: "plan",
		description: "开启或关闭计划模式",
		section: "add"
	},
	{
		name: "feedback",
		description: "提交会话反馈",
		hint: "<反馈内容>",
		section: "add"
	},
	{
		name: "compact",
		description: "压缩当前对话上下文",
		section: "commands"
	},
	{
		name: "permission",
		description: "切换工具权限级别",
		section: "commands"
	},
	{
		name: "model",
		description: "切换当前会话模型",
		section: "commands"
	},
	{
		name: "export",
		description: "导出当前会话日志",
		section: "commands"
	},
	{
		name: "restart",
		description: "平滑重启电脑端服务",
		section: "commands"
	},
	{
		name: "restart-force",
		description: "强制重启电脑端服务",
		section: "commands"
	},
	{
		name: "web",
		description: "打开电脑端网页控制台",
		section: "commands"
	}
];
function normalizePlanValue(raw) {
	if (typeof raw === "boolean") return {
		active: raw,
		pending: false
	};
	if (raw !== null && typeof raw === "object") {
		const o = raw;
		return {
			active: o.active === true,
			pending: o.pending === true
		};
	}
	return {
		active: false,
		pending: false
	};
}
function createSessionRoutes(deps) {
	const idem = createIdempotencyStore();
	const activeStreamClosers = /* @__PURE__ */ new Set();
	/**
	* 解包 `resolveAgent` 返回值：DSH 0.3.0+ 返回 `{ agent } | { error }` 联合对象，
	* 0.2.x 可能直接返回 `Agent` 实例；命中 `{ error }` 时返回 `null` 防止误传包装体。
	*/
	const unwrapResolvedAgent = (raw) => {
		if (raw === null || raw === void 0) return null;
		if (typeof raw === "object") {
			const obj = raw;
			if ("agent" in obj) return obj.agent ?? null;
			if ("error" in obj && !("session" in obj)) return null;
		}
		return raw;
	};
	/**
	* 优先读取内存中已存活的 agent；若是冷会话则自动调用 `sessionController.resolveAgent(sid)` 唤醒，
	* 彻底消除手机端操作冷会话时的 404/503 错误。
	*/
	const resolveLiveAgent = async (sid) => {
		const agents = deps.service("agents");
		if (agents !== null && typeof agents.get === "function") try {
			const live = agents.get(sid);
			if (live !== null && live !== void 0) return live;
		} catch {}
		const ctl = deps.controller();
		if (ctl && typeof ctl.resolveAgent === "function") try {
			const resolved = unwrapResolvedAgent(await Promise.resolve(ctl.resolveAgent(sid)));
			if (resolved !== null && resolved !== void 0) return resolved;
		} catch {
			try {
				const resolved = unwrapResolvedAgent(await Promise.resolve(ctl.resolveAgent({ sessionId: sid })));
				if (resolved !== null && resolved !== void 0) return resolved;
			} catch {}
		}
		if (agents !== null && typeof agents.resolve === "function") try {
			const resolved = unwrapResolvedAgent(await Promise.resolve(agents.resolve(sid)));
			if (resolved !== null && resolved !== void 0) return resolved;
		} catch {}
		if (agents !== null && typeof agents.get === "function") try {
			return agents.get(sid) ?? null;
		} catch {
			return null;
		}
		return null;
	};
	/** 读取会话计划模式状态（优先结合投影与 `planMode.get(agent)`）。 */
	const readPlanState = async (sid, projectedPlan, wakeCold = false) => {
		const planSvc = deps.service("planMode");
		if (planSvc !== null && typeof planSvc.get === "function") {
			const agents = deps.service("agents");
			const live = wakeCold ? await resolveLiveAgent(sid) : agents !== null && typeof agents.get === "function" ? agents.get(sid) : null;
			if (live !== null && live !== void 0) try {
				const val = await Promise.resolve(planSvc.get(live));
				if (val !== null && val !== void 0) return normalizePlanValue(val);
			} catch {}
		}
		if (projectedPlan !== void 0) return projectedPlan;
		try {
			const registry = deps.service("sessionProjections");
			const sessions = deps.service("sessions");
			const snap = readSessionProjections(registry, sessions !== null && typeof sessions.get === "function" ? sessions.get(sid) : void 0);
			if (snap !== void 0) return planOf(snap.values);
		} catch {}
		return {
			active: false,
			pending: false
		};
	};
	const hasControllerHistory = (ctl) => Boolean(ctl && (typeof ctl.events === "function" || typeof ctl.page === "function"));
	/**
	* 通过 DSH `sessionController.events()`（或弃用的 `page()`）按页读取会话事件记录：
	* 当宿主启用可选 SQLite 持久化（无 `session.v4.jsonl.zstd` 磁盘文件）或 Node 缺少 zstd 时作为透明回退。
	*/
	const fetchControllerEventRecords = async (sessionId, ctl, maxPages = 4, maxMessages = 200) => {
		const fetchFn = ctl && typeof ctl.events === "function" ? (req, signal) => ctl.events(req, signal) : ctl && typeof ctl.page === "function" ? (req, signal) => ctl.page(req, signal) : null;
		if (fetchFn === null) return null;
		const collected = [];
		const seenSeq = /* @__PURE__ */ new Set();
		let beforeSeq;
		try {
			for (let pageIdx = 0; pageIdx < maxPages; pageIdx += 1) {
				const req = {
					address: {
						kind: "session",
						sessionId
					},
					maxMessages
				};
				if (beforeSeq !== void 0) req.beforeSeq = beforeSeq;
				const page = await Promise.resolve(fetchFn(req, AbortSignal.timeout(8e3)));
				const records = Array.isArray(page?.records) ? page.records : [];
				if (records.length === 0) break;
				let minSeq = Number.POSITIVE_INFINITY;
				for (const rec of records) {
					if (rec === null || typeof rec !== "object") continue;
					const obj = rec;
					const ev = obj.event !== null && typeof obj.event === "object" ? obj.event : obj;
					const seq = Number(ev.seq);
					if (Number.isFinite(seq) && seq >= 0) {
						if (seq < minSeq) minSeq = seq;
						if (seenSeq.has(seq)) continue;
						seenSeq.add(seq);
					}
					collected.push(ev);
				}
				if (page?.hasMore !== true || !Number.isFinite(minSeq) || minSeq <= 0) break;
				beforeSeq = minSeq;
			}
			collected.sort((a, b) => (Number(a.seq ?? 0) || 0) - (Number(b.seq ?? 0) || 0));
			return collected;
		} catch {
			return null;
		}
	};
	/** 优先走零开销 JSONL 增量缓存，缺失时自动回退至 `sessionController.events()`（兼容 SQLite 存储）。 */
	const loadSessionHistory = async (sessionId, ctl) => {
		if (zstdDecompressSync !== void 0) {
			const file = findSessionFile(sessionId);
			if (file !== null) return historyOf(file);
		}
		const records = await fetchControllerEventRecords(sessionId, ctl, 4, 200);
		if (records === null) return null;
		return historyOfEvents(records);
	};
	/** 优先读取 JSONL 缓存中的 AgentTeams 快照，缺失时回退至 `sessionController.events()`。 */
	const loadSessionTeam = async (sessionId, ctl) => {
		if (zstdDecompressSync !== void 0) {
			const file = findSessionFile(sessionId);
			if (file !== null) return teamOf(file);
		}
		const records = await fetchControllerEventRecords(sessionId, ctl, 4, 200);
		if (records === null) return null;
		return teamOfEvents(records);
	};
	const disposeStreams = () => {
		for (const close of [...activeStreamClosers]) try {
			close();
		} catch {}
		activeStreamClosers.clear();
	};
	const serializeTailMsg = (msg) => {
		if (msg === void 0) return "";
		return JSON.stringify({
			seq: msg.seq,
			textLen: msg.text.length,
			thinkingLen: msg.thinking?.length ?? 0,
			tools: msg.tools ?? null,
			turn: msg.turn ?? null
		});
	};
	/** 启动指定会话的 SSE 实时流式推送（首帧立即推 `update`，450ms 检查增量，15s 心跳）。 */
	const serveSessionStream = async (req, res, url, sessionId) => {
		const sinceRaw = Number(url.searchParams.get("since") ?? "0");
		const initialSince = Number.isFinite(sinceRaw) ? Math.max(Math.trunc(sinceRaw), 0) : 0;
		const compact = url.searchParams.get("compact") === "1" || url.searchParams.get("compact") === "true";
		res.writeHead(200, {
			"content-type": "text/event-stream; charset=utf-8",
			"cache-control": "no-cache, no-store, no-transform",
			"connection": "keep-alive",
			"x-accel-buffering": "no",
			"access-control-allow-origin": "*"
		});
		let closed = false;
		let ticking = false;
		let lastSentSeq = initialSince;
		let lastTailSeq = 0;
		let lastTailSnap = "";
		let lastFingerprint = "";
		const writeSse = (chunk) => {
			if (closed || res.writableEnded || res.destroyed) return false;
			try {
				res.write(chunk);
				return true;
			} catch {
				cleanup();
				return false;
			}
		};
		const pushIfChanged = async (forceFirst) => {
			if (closed || ticking) return;
			ticking = true;
			try {
				let all = [];
				let lastTurn = "";
				let lastErr = null;
				let byteOffset = 0;
				let total = 0;
				let firstSeq = 0;
				let tasks = [];
				let histContext = null;
				let histBuckets = null;
				let histModel = "";
				const ctl = deps.controller();
				try {
					const hist = await loadSessionHistory(sessionId, ctl);
					if (hist !== null) {
						all = hist.messages;
						lastTurn = hist.lastTurn;
						lastErr = hist.lastErr;
						byteOffset = hist.byteOffset;
						tasks = hist.tasks;
						histContext = hist.context;
						histBuckets = hist.contextBuckets;
						histModel = hist.contextModel;
						total = all.length;
						firstSeq = all.length > 0 ? all[0]?.seq ?? 0 : 0;
					}
				} catch {}
				let running = false;
				let context = null;
				let projectedPlan;
				let listed = [];
				if (ctl && typeof ctl.list === "function") try {
					listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(5e3)));
					const row = projectSessions(listed).find((r) => r.id === sessionId);
					if (row !== void 0) {
						running = row.running === true;
						context = row.context ?? deps.deepContext(sessionId);
						projectedPlan = row.plan;
						if (row.liveTasks && row.liveTasks.length > 0 && (running || tasks.length === 0)) tasks = row.liveTasks;
						else if (tasks.length === 0 && row.agents.tasks.length > 0) tasks = row.agents.tasks.filter((t) => t.status !== "deleted" && t.subject.trim() !== "").map((t, idx) => ({
							id: t.id || `team-${String(idx + 1)}`,
							title: t.subject.trim(),
							status: normalizeTaskStatus(t.status),
							...t.owner ? { detail: `负责: ${t.owner}` } : {}
						}));
					}
				} catch {}
				if (!running && lastErr === null && lastTurn !== "cancelled" && lastTurn !== "interrupted" && lastTurn !== "aborted" && lastTurn !== "error") tasks = settleTasksOnTurnEnd(tasks, true);
				if (context !== null && histBuckets !== null) context = buildContextUsage(context.used, histModel, histBuckets, context.window) ?? context;
				else if (context === null && histContext !== null) context = histContext;
				const plan = await readPlanState(sessionId, projectedPlan, false);
				const queue = await hostQueueView(ctl, sessionId);
				const questions = deps.askBridge.pendingAsks(listed, sessionId);
				const tailMsg = all.length > 0 ? all[all.length - 1] : void 0;
				const tailSnap = serializeTailMsg(tailMsg);
				const fp = JSON.stringify({
					byteOffset,
					total,
					tailSnap,
					running,
					lastTurn,
					lastErr,
					context,
					plan,
					queue,
					questions: questions.active,
					tasks: taskStepsFingerprint(tasks)
				});
				if (!forceFirst && fp === lastFingerprint) return;
				lastFingerprint = fp;
				let delta;
				if (forceFirst) delta = lastSentSeq > 0 ? all.filter((m) => m.seq > lastSentSeq).slice(-80) : all.slice(-30);
				else {
					delta = all.filter((m) => m.seq > lastSentSeq);
					if (tailMsg !== void 0 && tailMsg.seq === lastTailSeq && tailSnap !== lastTailSnap && !delta.some((m) => m.seq === tailMsg.seq)) delta = [...delta, tailMsg];
				}
				if (all.length > 0) {
					const newestSeq = all[all.length - 1]?.seq ?? lastSentSeq;
					if (newestSeq > lastSentSeq) lastSentSeq = newestSeq;
					lastTailSeq = tailMsg?.seq ?? 0;
					lastTailSnap = tailSnap;
				}
				const outMessages = compact ? applyCompactMode(all, delta) : delta;
				const lastSeq = all.length > 0 ? all[all.length - 1]?.seq ?? 0 : 0;
				writeSse(`event: update\ndata: ${JSON.stringify({
					ok: true,
					sessionId,
					total,
					firstSeq,
					lastSeq,
					messages: outMessages,
					lastTurn,
					lastErr,
					running,
					context,
					plan,
					queue,
					questions,
					tasks
				})}\n\n`);
			} finally {
				ticking = false;
			}
		};
		const pollTimer = setInterval(() => {
			pushIfChanged(false);
		}, 220);
		const pingTimer = setInterval(() => {
			writeSse(": ping\n\n");
		}, 15e3);
		const cleanup = () => {
			if (closed) return;
			closed = true;
			clearInterval(pollTimer);
			clearInterval(pingTimer);
			activeStreamClosers.delete(cleanup);
			try {
				if (!res.writableEnded) res.end();
			} catch {}
		};
		activeStreamClosers.add(cleanup);
		res.on("close", cleanup);
		res.on("error", cleanup);
		await pushIfChanged(true);
	};
	const tryHandle = async (req, res, url, path, method) => {
		if (path === "/api/debug/raw" && method === "GET") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.list !== "function") {
				send(res, 503, { error: "sessionController unavailable" });
				return true;
			}
			const listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(15e3)));
			const rows = rowsOf(listed);
			const first = rows[0];
			send(res, 200, {
				ok: true,
				container: Array.isArray(listed) ? "array" : typeof listed,
				containerKeys: listed !== null && typeof listed === "object" && !Array.isArray(listed) ? Object.keys(listed) : [],
				count: rows.length,
				firstRowKeys: first !== null && typeof first === "object" ? Object.keys(first) : [],
				firstRow: first ?? null
			});
			return true;
		}
		if (path === "/api/sessions/previews" && method === "GET") {
			const ids = (url.searchParams.get("ids") ?? "").split(",").map((s) => s.trim()).filter((s) => s.length > 0).slice(0, 60);
			const previews = [];
			for (const id of ids) {
				if (id.startsWith("antigravity:")) {
					const rawId = id.slice(12);
					try {
						const snap = readAntigravityTranscript(rawId);
						if (snap && snap.preview !== "") previews.push({
							id,
							preview: snap.preview,
							count: snap.messages.length
						});
					} catch {}
					continue;
				}
				if (id.startsWith("openclaw:")) {
					const rawId = id.slice(9);
					try {
						const snap = readOpenClawTranscript(rawId);
						if (snap && snap.preview !== "") previews.push({
							id,
							preview: snap.preview,
							count: snap.messages.length
						});
					} catch {}
					continue;
				}
				if (id.startsWith("zcode:")) {
					const rawId = id.slice(6);
					try {
						const snap = readZCodeDiskTranscript(rawId);
						if (snap && snap.preview !== "") previews.push({
							id,
							preview: snap.preview,
							count: snap.messages.length
						});
					} catch {}
					continue;
				}
				const file = findSessionFile(id);
				if (file !== null) {
					try {
						const one = previewOf(file);
						if (one.preview !== "") previews.push({
							id,
							preview: one.preview,
							count: one.count
						});
					} catch {}
					continue;
				}
				const ctl = deps.controller();
				if (hasControllerHistory(ctl)) try {
					const records = await fetchControllerEventRecords(id, ctl, 1, 6);
					if (records !== null && records.length > 0) {
						const hist = historyOfEvents(records);
						const preview = plainPreview((hist.messages.length > 0 ? hist.messages[hist.messages.length - 1] : void 0)?.text ?? "");
						if (preview !== "") previews.push({
							id,
							preview,
							count: hist.messages.length
						});
					}
				} catch {}
			}
			send(res, 200, {
				ok: true,
				previews
			});
			return true;
		}
		if (path === "/api/sessions" && method === "GET") {
			const wantBackendRaw = (url.searchParams.get("backend") ?? "all").trim().toLowerCase();
			const wantBackend = wantBackendRaw === "dsh" || wantBackendRaw !== "" && wantBackendRaw !== "all" && deps.backendRegistry?.hasBackend(wantBackendRaw) ? wantBackendRaw : "all";
			let dshSessions = [];
			if (wantBackend === "all" || wantBackend === "dsh") {
				const ctl = deps.controller();
				if (!ctl || typeof ctl.list !== "function") {
					if (wantBackend === "dsh") {
						send(res, 503, {
							error: "sessionController unavailable",
							hint: "is the DSH host fully started?"
						});
						return true;
					}
				} else {
					const listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(15e3)));
					dshSessions = deps.markPinned(deps.markArchived(projectSessions(listed, deps.askBridge.liveAsking()))).map((row) => ({
						...row,
						backend: "dsh"
					}));
				}
			}
			const extSessions = deps.backendRegistry ? await deps.backendRegistry.listExternalSessions(wantBackend, 30, true) : [];
			const rawSessions = [...dshSessions, ...extSessions].sort((a, b) => (b.updatedAt ?? 0) - (a.updatedAt ?? 0));
			send(res, 200, {
				ok: true,
				sessions: deps.onSessionsListed ? deps.onSessionsListed(rawSessions) : rawSessions
			});
			return true;
		}
		if (path === "/api/sessions" && method === "POST") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.create !== "function") {
				send(res, 503, { error: "sessionController.create unavailable" });
				return true;
			}
			const body = req.__parsedBody ?? await readJson(req);
			const cwd = String(body.cwd ?? "").trim();
			const args = {};
			if (cwd !== "") args.cwd = cwd;
			const created = await Promise.resolve(ctl.create(args));
			let raw = created;
			if (typeof raw === "string") try {
				raw = JSON.parse(raw);
			} catch {
				raw = null;
			}
			let sessionId = "";
			if (raw !== null && typeof raw === "object") {
				const row = raw;
				sessionId = String(row.sessionId ?? row.id ?? "");
			}
			await record(deps.logFile, `200 POST create session=${sessionId}`);
			send(res, 200, {
				ok: true,
				sessionId,
				result: created ?? null
			});
			return true;
		}
		const renameMatch = /^\/api\/sessions\/([^/]+)$/.exec(path);
		if (renameMatch !== null && method === "PATCH") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.rename !== "function") {
				send(res, 503, { error: "sessionController.rename unavailable" });
				return true;
			}
			const body = await readJson(req);
			const title = String(body.title ?? "").trim();
			if (title === "") {
				send(res, 400, { error: "title is empty" });
				return true;
			}
			const sessionId = decodeURIComponent(renameMatch[1]);
			await Promise.resolve(ctl.rename({
				sessionId,
				title
			}));
			await record(deps.logFile, `200 PATCH rename session=${sessionId} title=${title}`);
			send(res, 200, {
				ok: true,
				sessionId,
				title
			});
			return true;
		}
		const streamSignMatch = /^\/api\/sessions\/([^/]+)\/stream\/sign$/.exec(path);
		if (streamSignMatch !== null && method === "POST") {
			const sid = decodeURIComponent(streamSignMatch[1]);
			const exp = String(Math.floor(Date.now() / 1e3) + deps.sigTtlSec);
			send(res, 200, {
				ok: true,
				sessionId: sid,
				e: exp,
				sig: deps.sigOf("stream", sid, exp)
			});
			return true;
		}
		const streamMatch = /^\/api\/sessions\/([^/]+)\/stream$/.exec(path);
		if (streamMatch !== null && method === "GET") {
			const sid = decodeURIComponent(streamMatch[1]);
			await serveSessionStream(req, res, url, sid);
			return true;
		}
		const questionsMatch = /^\/api\/sessions\/([^/]+)\/questions$/.exec(path);
		if (questionsMatch !== null && method === "GET") {
			const sessionId = decodeURIComponent(questionsMatch[1]);
			const ctl = deps.controller();
			let listed = [];
			if (ctl && typeof ctl.list === "function") try {
				listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(8e3)));
			} catch {}
			send(res, 200, {
				ok: true,
				sessionId,
				...deps.askBridge.pendingAsks(listed, sessionId)
			});
			return true;
		}
		const answerMatch = /^\/api\/sessions\/([^/]+)\/questions\/answer$/.exec(path);
		if (answerMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(answerMatch[1]);
			const body = await readJson(req, 64 * 1024);
			const callId = String(body.callId ?? "");
			const answers = normalizeAskAnswers(body.answers);
			if (callId === "" || answers.length === 0) {
				send(res, 400, { error: "callId and answers are required" });
				return true;
			}
			const resolved = deps.askBridge.answer(sessionId, callId, { answers });
			if (!resolved.ok) {
				const uq = deps.service("userQuestions");
				if (uq !== null && typeof uq.answer === "function") {
					const agent = await resolveLiveAgent(sessionId);
					if (agent !== null && agent !== void 0) try {
						if (await Promise.resolve(uq.answer(agent, callId, { answers })) === true) {
							await record(deps.logFile, `200 POST questions/answer continued session=${sessionId} call=${callId}`);
							send(res, 200, {
								ok: true,
								callId,
								synthetic: false,
								continued: true,
								answered: answers.length
							});
							return true;
						}
					} catch (err) {
						const code = typeof err?.code === "string" ? err.code : "";
						const message = err instanceof Error ? err.message : String(err);
						send(res, code === "BAD_ANSWER" ? 400 : 409, {
							error: message,
							callId
						});
						return true;
					}
				}
				send(res, 409, {
					error: "this question is no longer waiting",
					callId
				});
				return true;
			}
			send(res, 200, {
				ok: true,
				callId,
				synthetic: resolved.synthetic,
				answered: answers.length
			});
			return true;
		}
		const historyMatch = /^\/api\/sessions\/([^/]+)\/messages$/.exec(path);
		if (historyMatch !== null && method === "GET") {
			const sessionId = decodeURIComponent(historyMatch[1]);
			const ctl = deps.controller();
			if (zstdDecompressSync === void 0 && !hasControllerHistory(ctl)) {
				send(res, 501, { error: "this Node build has no zstd support" });
				return true;
			}
			const hist = await loadSessionHistory(sessionId, ctl);
			if (hist === null) {
				send(res, 404, {
					error: "session log not found",
					sessionId
				});
				return true;
			}
			const raw = Number(url.searchParams.get("limit") ?? "30");
			const limit = Number.isFinite(raw) ? Math.min(Math.max(Math.trunc(raw), 1), 200) : 30;
			const sinceRaw = Number(url.searchParams.get("since") ?? "0");
			const since = Number.isFinite(sinceRaw) ? Math.max(Math.trunc(sinceRaw), 0) : 0;
			const beforeRaw = Number(url.searchParams.get("before") ?? "0");
			const before = Number.isFinite(beforeRaw) ? Math.max(Math.trunc(beforeRaw), 0) : 0;
			const compact = url.searchParams.get("compact") === "1" || url.searchParams.get("compact") === "true";
			const { messages: all, stats, lastTurn, lastErr, tasks, context: histContext, contextBuckets, contextModel } = hist;
			let tokens = stats.tokens;
			let running = false;
			let context = null;
			let projectedPlan;
			let listed = [];
			if (ctl && typeof ctl.list === "function") try {
				listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(8e3)));
				const row = projectSessions(listed).find((r) => r.id === sessionId);
				if (row !== void 0) {
					tokens = row.tokens;
					running = row.running === true;
					context = row.context;
					projectedPlan = row.plan;
					if (context === null) context = deps.deepContext(sessionId);
					if (row.liveTasks && row.liveTasks.length > 0 && (running || tasks.length === 0)) tasks.splice(0, tasks.length, ...row.liveTasks);
					else if (tasks.length === 0 && row.agents.tasks.length > 0) {
						const liveTeam = row.agents.tasks.filter((t) => t.status !== "deleted" && t.subject.trim() !== "").map((t, idx) => ({
							id: t.id || `team-${String(idx + 1)}`,
							title: t.subject.trim(),
							status: normalizeTaskStatus(t.status),
							...t.owner ? { detail: `负责: ${t.owner}` } : {}
						}));
						tasks.splice(0, tasks.length, ...liveTeam);
					}
				}
			} catch {}
			const outTasks = !running && lastErr === null && lastTurn !== "cancelled" && lastTurn !== "interrupted" && lastTurn !== "aborted" && lastTurn !== "error" ? settleTasksOnTurnEnd(tasks, true) : tasks;
			if (context !== null) context = buildContextUsage(context.used, contextModel, contextBuckets, context.window) ?? context;
			else if (histContext !== null) context = histContext;
			const plan = await readPlanState(sessionId, projectedPlan, false);
			const rawPage = since > 0 ? all.filter((m) => m.seq > since).slice(0, 200) : before > 0 ? all.filter((m) => m.seq < before).slice(-limit) : all.slice(-limit);
			const page = compact ? applyCompactMode(all, rawPage) : rawPage;
			send(res, 200, {
				ok: true,
				sessionId,
				total: all.length,
				firstSeq: all.length > 0 ? all[0]?.seq ?? 0 : 0,
				lastSeq: all.length > 0 ? all[all.length - 1]?.seq ?? 0 : 0,
				messages: page,
				stats: {
					...stats,
					tokens
				},
				lastTurn,
				lastErr,
				context,
				plan,
				running,
				queue: await hostQueueView(ctl, sessionId),
				questions: deps.askBridge.pendingAsks(listed, sessionId),
				tasks: outTasks
			});
			return true;
		}
		if (path === "/api/models" && method === "GET") {
			const sessionId = (url.searchParams.get("sessionId") ?? "").trim();
			const modelCtl = deps.service("modelController");
			const ctl = deps.controller();
			if (modelCtl !== null && typeof modelCtl.catalog === "function") {
				let sessionCurrent = null;
				if (sessionId !== "") {
					try {
						const sessions = deps.service("sessions");
						const snap = readSessionProjections(deps.service("sessionProjections"), sessions !== null && typeof sessions.get === "function" ? sessions.get(sessionId) : void 0);
						if (snap !== void 0) sessionCurrent = modelOf(snap.values);
					} catch {}
					if (sessionCurrent === null && ctl && typeof ctl.list === "function") try {
						const row = projectSessions(await Promise.resolve(ctl.list({}, AbortSignal.timeout(5e3)))).find((r) => r.id === sessionId);
						if (row?.model) sessionCurrent = row.model;
					} catch {}
				}
				send(res, 200, {
					ok: true,
					sessionId,
					catalog: normalizeCatalog(await Promise.resolve(modelCtl.catalog()), sessionCurrent)
				});
				return true;
			}
			if (!ctl || typeof ctl.modelCatalog !== "function") {
				send(res, 503, { error: "modelController.catalog / sessionController.modelCatalog unavailable" });
				return true;
			}
			if (sessionId === "") {
				send(res, 400, { error: "sessionId is required" });
				return true;
			}
			send(res, 200, {
				ok: true,
				sessionId,
				catalog: normalizeCatalog(await Promise.resolve(ctl.modelCatalog({ sessionId }, AbortSignal.timeout(15e3))))
			});
			return true;
		}
		const modelMatch = /^\/api\/sessions\/([^/]+)\/model$/.exec(path);
		if (modelMatch !== null && method === "POST") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.selectModel !== "function") {
				send(res, 503, { error: "sessionController.selectModel unavailable" });
				return true;
			}
			const body = await readJson(req);
			const provider = String(body.provider ?? "").trim();
			const model = String(body.model ?? "").trim();
			if (provider === "" || model === "") {
				send(res, 400, { error: "provider and model are required" });
				return true;
			}
			const args = {
				sessionId: decodeURIComponent(modelMatch[1]),
				provider,
				model
			};
			const effort = String(body.reasoningEffort ?? "").trim();
			if (effort !== "") args.reasoningEffort = effort;
			const result = await Promise.resolve(ctl.selectModel(args, AbortSignal.timeout(2e4)));
			await record(deps.logFile, `200 POST model provider=${provider} model=${model} effort=${effort}`);
			send(res, 200, {
				ok: true,
				result: result ?? null
			});
			return true;
		}
		const stopMatch = /^\/api\/sessions\/([^/]+)\/stop$/.exec(path);
		if (stopMatch !== null && method === "POST") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.cancel !== "function") {
				send(res, 503, { error: "sessionController.cancel unavailable" });
				return true;
			}
			const sessionId = decodeURIComponent(stopMatch[1]);
			const result = await Promise.resolve(ctl.cancel({ sessionId }));
			let raw = result;
			if (typeof raw === "string") try {
				raw = JSON.parse(raw);
			} catch {
				raw = null;
			}
			let accepted = false;
			if (raw !== null && typeof raw === "object") accepted = raw.accepted === true;
			await record(deps.logFile, `200 POST stop session=${sessionId} accepted=${String(accepted)}`);
			send(res, 200, {
				ok: true,
				accepted,
				result: result ?? null
			});
			return true;
		}
		const archiveMatch = /^\/api\/sessions\/([^/]+)\/archive$/.exec(path);
		if (archiveMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(archiveMatch[1]);
			const ctl = deps.controller();
			const reg = deps.service("workspaceRegistry");
			const wc = deps.service("workspaceController");
			if (!(ctl && typeof ctl.archive === "function") && !(reg && typeof reg.archiveSession === "function") && !(wc && typeof wc.archiveSession === "function")) {
				send(res, 503, { error: "archiving is unavailable on this host" });
				return true;
			}
			const archiveCall = async (stopActivity) => {
				if (ctl && typeof ctl.archive === "function") {
					await Promise.resolve(ctl.archive({
						sessionId,
						stopActivity
					}));
					return;
				}
				if (reg && typeof reg.archiveSession === "function") {
					await Promise.resolve(reg.archiveSession(sessionId, { stopActivity }));
					return;
				}
				await Promise.resolve(wc.archiveSession({
					sessionId,
					stopActivity
				}));
			};
			let cancelledFirst = false;
			let stoppedFirst = false;
			try {
				await archiveCall(false);
			} catch (err) {
				const message = err instanceof Error ? err.message : String(err);
				if (/session-active|active|running|busy/i.test(message)) try {
					await archiveCall(true);
					stoppedFirst = true;
				} catch (err2) {
					if (ctl && typeof ctl.cancel === "function") {
						await Promise.resolve(ctl.cancel({ sessionId }));
						cancelledFirst = true;
						await archiveCall(false);
					} else throw err2;
				}
				else throw err;
			}
			await record(deps.logFile, `200 POST archive session=${sessionId} stoppedFirst=${String(stoppedFirst)} cancelledFirst=${String(cancelledFirst)}`);
			send(res, 200, {
				ok: true,
				sessionId,
				archived: true,
				stoppedFirst,
				cancelledFirst
			});
			return true;
		}
		const forkMatch = /^\/api\/sessions\/([^/]+)\/fork$/.exec(path);
		if (forkMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(forkMatch[1]);
			const ctl = deps.controller();
			if (!(ctl && typeof ctl.fork === "function")) {
				send(res, 503, { error: "forking is unavailable on this host" });
				return true;
			}
			const raw = (await readJson(req)).atSeq;
			const atSeq = typeof raw === "number" && Number.isFinite(raw) && raw >= 0 ? raw : void 0;
			try {
				const out = await Promise.resolve(ctl.fork(atSeq === void 0 ? { sessionId } : {
					sessionId,
					atSeq
				}));
				const child = typeof out === "string" ? out : String(out?.sessionId ?? "");
				if (child === "") {
					send(res, 500, { error: "host returned no session for the fork" });
					return true;
				}
				await record(deps.logFile, `200 POST fork session=${sessionId} at=${String(atSeq ?? "latest")} child=${child}`);
				send(res, 200, {
					ok: true,
					sessionId: child,
					atSeq: atSeq ?? null
				});
			} catch (err) {
				const message = err instanceof Error ? err.message : String(err);
				await record(deps.logFile, `500 POST fork session=${sessionId} at=${String(atSeq ?? "latest")} err=${message}`);
				send(res, 500, { error: message });
			}
			return true;
		}
		const unarchiveMatch = /^\/api\/sessions\/([^/]+)\/unarchive$/.exec(path);
		if (unarchiveMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(unarchiveMatch[1]);
			const ctl = deps.controller();
			const reg = deps.service("workspaceRegistry");
			const wc = deps.service("workspaceController");
			const attempts = [];
			if (ctl && typeof ctl.unarchive === "function") attempts.push({
				who: "sessionController.unarchive",
				run: () => Promise.resolve(ctl.unarchive({ sessionId }))
			});
			if (reg && typeof reg.unarchiveSession === "function") attempts.push({
				who: "workspaceRegistry.unarchiveSession",
				run: () => Promise.resolve(reg.unarchiveSession(sessionId))
			});
			if (wc && typeof wc.unarchiveSession === "function") attempts.push({
				who: "workspaceController.unarchiveSession",
				run: () => Promise.resolve(wc.unarchiveSession({ sessionId }))
			});
			if (attempts.length === 0) {
				send(res, 503, { error: "unarchiving is unavailable on this host" });
				return true;
			}
			let lastError = "";
			for (const attempt of attempts) try {
				await attempt.run();
				await record(deps.logFile, `200 POST unarchive session=${sessionId} via=${attempt.who}`);
				send(res, 200, {
					ok: true,
					sessionId,
					archived: false,
					via: attempt.who
				});
				return true;
			} catch (err) {
				lastError = err instanceof Error ? err.message : String(err);
			}
			send(res, 500, { error: `unarchive failed: ${lastError}` });
			return true;
		}
		const pinMatch = /^\/api\/sessions\/([^/]+)\/pin$/.exec(path);
		if (pinMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(pinMatch[1]);
			const body = await readJson(req);
			const want = body.pinned === void 0 ? true : body.pinned === true;
			const ctl = deps.controller();
			const reg = deps.service("workspaceRegistry");
			const wc = deps.service("workspaceController");
			const anyCtl = ctl;
			const anyReg = reg;
			const anyWc = wc;
			const attempts = [];
			const ctlFn = anyCtl === null ? void 0 : anyCtl[want ? "pin" : "unpin"];
			if (typeof ctlFn === "function") attempts.push({
				who: `sessionController.${want ? "pin" : "unpin"}`,
				run: () => Promise.resolve(ctlFn.call(ctl, { sessionId }))
			});
			const regFn = anyReg === null ? void 0 : anyReg[want ? "pinSession" : "unpinSession"];
			if (typeof regFn === "function") attempts.push({
				who: `workspaceRegistry.${want ? "pinSession" : "unpinSession"}`,
				run: () => Promise.resolve(regFn.call(reg, sessionId))
			});
			const wcFn = anyWc === null ? void 0 : anyWc[want ? "pinSession" : "unpinSession"];
			if (typeof wcFn === "function") attempts.push({
				who: `workspaceController.${want ? "pinSession" : "unpinSession"}`,
				run: () => Promise.resolve(wcFn.call(wc, { sessionId }))
			});
			if (attempts.length === 0) {
				send(res, 503, { error: "pinning is unavailable on this host" });
				return true;
			}
			let lastError = "";
			for (const attempt of attempts) try {
				await attempt.run();
				await record(deps.logFile, `200 POST pin session=${sessionId} pinned=${String(want)} via=${attempt.who}`);
				send(res, 200, {
					ok: true,
					sessionId,
					pinned: want,
					via: attempt.who,
					ids: deps.pinnedIds() ?? []
				});
				return true;
			} catch (err) {
				lastError = err instanceof Error ? err.message : String(err);
			}
			send(res, 500, { error: `pin failed: ${lastError}` });
			return true;
		}
		const imagesMatch = /^\/api\/sessions\/([^/]+)\/images$/.exec(path);
		if (imagesMatch !== null && method === "POST") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.prompt !== "function") {
				send(res, 503, { error: "sessionController.prompt unavailable" });
				return true;
			}
			const body = await readJson(req, MAX_UPLOAD_BYTES);
			const { parts, bytes } = parseImageParts(Array.isArray(body.images) ? body.images : [], true);
			const sessionId = decodeURIComponent(imagesMatch[1]);
			const text = String(body.text ?? "").trim() || "（来自手机）";
			const requested = body.mode === "steer" ? "steer" : "queue";
			const outcome = await dispatchSessionMessage(ctl, sessionId, [{
				type: "text",
				text
			}, ...parts], requested, 6e4, deps.logFile, "images");
			if (outcome.queued) send(res, 200, {
				ok: true,
				sessionId,
				mode: "queue",
				queued: true,
				item: outcome.item,
				count: parts.length,
				queue: outcome.queue
			});
			else send(res, 200, {
				ok: true,
				sessionId,
				count: parts.length,
				bytes,
				mode: outcome.mode,
				running: outcome.running,
				result: outcome.result
			});
			return true;
		}
		const queueImgMatch = /^\/api\/sessions\/([^/]+)\/queue-image$/.exec(path);
		if (queueImgMatch !== null && method === "GET") {
			const sessionId = decodeURIComponent(queueImgMatch[1]);
			const itemId = String(url.searchParams.get("item") ?? "");
			const index = Number.parseInt(String(url.searchParams.get("i") ?? "0"), 10);
			const ctl = deps.controller();
			const item = (ctl === null ? [] : await hostQueued(ctl, sessionId)).find((x) => String(x.id) === itemId);
			const pick = (item && Array.isArray(item.content) ? item.content : []).filter((p) => p !== null && typeof p === "object" && p.type === "image")[Number.isFinite(index) ? index : 0];
			if (pick === void 0) {
				send(res, 404, { error: "queued image not found" });
				return true;
			}
			const extracted = extractQueuedImagePayload(pick);
			let base64 = extracted?.base64 ?? "";
			if (base64 === "" && pick.attachment !== null && typeof pick.attachment === "object" && ctl && typeof ctl.attachment === "function") try {
				const fetched = await Promise.resolve(ctl.attachment({ attachment: pick.attachment }));
				if (typeof fetched?.data === "string") base64 = fetched.data;
			} catch {}
			if (base64 === "") {
				send(res, 404, { error: "queued image not found" });
				return true;
			}
			const mediaType = (extracted?.mediaType ?? "image/png").toLowerCase();
			const buf = Buffer.from(base64, "base64");
			res.writeHead(200, {
				"Content-Type": IMAGE_TYPES.has(mediaType) ? mediaType : "image/png",
				"Content-Length": String(buf.length),
				"Cache-Control": "no-store"
			});
			res.end(buf);
			return true;
		}
		const filesMatch = /^\/api\/sessions\/([^/]+)\/files$/.exec(path);
		if (filesMatch !== null && method === "POST") {
			const ctl = deps.controller();
			if (!ctl || typeof ctl.prompt !== "function") {
				send(res, 503, { error: "sessionController.prompt unavailable" });
				return true;
			}
			const body = await readJson(req, MAX_UPLOAD_BYTES);
			const { saved, bytes, text: savedNotice } = await saveMobileFiles(Array.isArray(body.files) ? body.files : [], true);
			const sessionId = decodeURIComponent(filesMatch[1]);
			const text = `${String(body.text ?? "").trim() || "（来自手机）"}\n\n${savedNotice}`;
			const requested = body.mode === "steer" ? "steer" : "queue";
			const outcome = await dispatchSessionMessage(ctl, sessionId, [{
				type: "text",
				text
			}], requested, 6e4, deps.logFile, "files");
			if (outcome.queued) send(res, 200, {
				ok: true,
				sessionId,
				mode: "queue",
				queued: true,
				item: outcome.item,
				count: saved.length,
				files: saved,
				queue: outcome.queue
			});
			else send(res, 200, {
				ok: true,
				sessionId,
				count: saved.length,
				bytes,
				files: saved,
				mode: outcome.mode,
				running: outcome.running,
				result: outcome.result
			});
			return true;
		}
		const queueMatch = /^\/api\/sessions\/([^/]+)\/queue$/.exec(path);
		if (queueMatch !== null) {
			const sessionId = decodeURIComponent(queueMatch[1]);
			if (method === "GET") {
				send(res, 200, {
					ok: true,
					sessionId,
					queue: await hostQueueView(deps.controller(), sessionId)
				});
				return true;
			}
			if (method === "POST") {
				const ctl = deps.controller();
				if (!ctl || typeof ctl.prompt !== "function") {
					send(res, 503, { error: "sessionController.prompt unavailable" });
					return true;
				}
				const body = await readJson(req);
				const text = String(body.text ?? "").trim();
				if (text.length === 0) {
					send(res, 400, { error: "text is empty" });
					return true;
				}
				const resultPayload = await withSessionLock(sessionId, async () => {
					return {
						itemId: await hostEnqueue(ctl, sessionId, [{
							type: "text",
							text
						}]),
						queue: await hostQueueView(ctl, sessionId)
					};
				});
				await record(deps.logFile, `200 QUEUE push session=${sessionId} host=${resultPayload.itemId}`);
				send(res, 200, {
					ok: true,
					sessionId,
					item: resultPayload.itemId,
					queue: resultPayload.queue
				});
				return true;
			}
		}
		const queueOrderMatch = /^\/api\/sessions\/([^/]+)\/queue\/reorder$/.exec(path);
		if (queueOrderMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(queueOrderMatch[1]);
			const ctl = deps.controller();
			if (!ctl || typeof ctl.prompt !== "function" || typeof ctl.updateQueue !== "function") {
				send(res, 503, { error: "sessionController queue API unavailable" });
				return true;
			}
			const body = await readJson(req);
			const wanted = Array.isArray(body.ids) ? body.ids.map((x) => String(x)) : [];
			await withSessionLock(sessionId, async () => {
				const listed = await hostQueued(ctl, sessionId);
				const byId = /* @__PURE__ */ new Map();
				for (const it of listed) byId.set(String(it.id), it);
				const unique = new Set(wanted);
				if (wanted.length !== listed.length || unique.size !== wanted.length || wanted.some((id) => !byId.has(id))) {
					send(res, 400, {
						error: "ids must cover every queued item exactly once",
						queue: await hostQueueView(ctl, sessionId)
					});
					return;
				}
				for (const it of listed) await hostMutate(ctl, sessionId, String(it.id), { kind: "remove" });
				let moved = 0;
				for (const id of wanted) {
					const it = byId.get(id);
					const rawContent = it && Array.isArray(it.content) ? it.content : [];
					if (rawContent.length === 0) continue;
					const content = await rehydrateQueueContentForPrompt(ctl, rawContent);
					await hostEnqueue(ctl, sessionId, content);
					moved++;
				}
				await record(deps.logFile, `200 QUEUE reorder session=${sessionId} n=${String(moved)}`);
				send(res, 200, {
					ok: true,
					sessionId,
					moved,
					queue: await hostQueueView(ctl, sessionId)
				});
			});
			return true;
		}
		const queueItemMatch = /^\/api\/sessions\/([^/]+)\/queue\/([^/]+)\/(drop|fire|edit)$/.exec(path);
		if (queueItemMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(queueItemMatch[1]);
			const itemId = decodeURIComponent(queueItemMatch[2]);
			const action = queueItemMatch[3];
			const ctl = deps.controller();
			if (!ctl || typeof ctl.updateQueue !== "function") {
				send(res, 503, {
					error: "sessionController.updateQueue unavailable",
					hint: "restart the DSH host so the queue API is loaded"
				});
				return true;
			}
			let editText = "";
			if (action === "edit") {
				const body = await readJson(req);
				editText = String(body.text ?? "").trim();
				if (editText.length === 0) {
					send(res, 400, { error: "text is empty" });
					return true;
				}
			}
			await withSessionLock(sessionId, async () => {
				let mutated = false;
				let finalItemId = itemId;
				if (action === "edit") {
					const edited = await hostEditQueueItem(ctl, sessionId, itemId, editText);
					mutated = edited.ok;
					finalItemId = edited.itemId;
				} else mutated = await hostMutate(ctl, sessionId, itemId, action === "drop" ? { kind: "remove" } : { kind: "steer" });
				await record(deps.logFile, `QUEUE ${action} session=${sessionId} id=${finalItemId} ok=${String(mutated)}`);
				if (!mutated) {
					send(res, 409, {
						error: "queue item is no longer pending",
						queue: await hostQueueView(ctl, sessionId)
					});
					return;
				}
				send(res, 200, {
					ok: true,
					sessionId,
					item: finalItemId,
					dropped: action === "drop",
					fired: action === "fire",
					queue: await hostQueueView(ctl, sessionId)
				});
			});
			return true;
		}
		const outboxMatch = /^\/api\/sessions\/([^/]+)\/outbox$/.exec(path);
		if (outboxMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(outboxMatch[1]);
			const body = await readJson(req, MAX_UPLOAD_BYTES);
			const route = `outbox:${sessionId}`;
			const reqHash = hashText(JSON.stringify(body));
			if (idem.replayHit(req, res, route, reqHash)) return true;
			const idemKey = String(req.headers["idempotency-key"] ?? "");
			if (idemKey !== "") {
				if (idem.inflightBusy(idemKey)) {
					send(res, 409, { error: "the same idempotency key is in flight" });
					return true;
				}
				idem.inflightHold(res, idemKey);
			}
			const reply = (status, payload) => {
				idem.replayPut(idemKey, status, payload, route, reqHash);
				send(res, status, payload);
			};
			const ctl = deps.controller();
			if (!ctl || typeof ctl.prompt !== "function") {
				reply(503, { error: "sessionController.prompt unavailable" });
				return true;
			}
			const rawImgs = Array.isArray(body.images) ? body.images : [];
			const rawFiles = Array.isArray(body.files) ? body.files : [];
			if (isFreeCloudRelayRequest(req) && (rawImgs.length > 0 || rawFiles.length > 0)) {
				send(res, 403, freeRelayMediaBlockedPayload());
				return true;
			}
			const { parts: imgParts } = parseImageParts(rawImgs, false);
			const savedFiles = await saveMobileFiles(rawFiles, false);
			const text = String(body.text ?? "").trim();
			const content = [];
			if (text !== "") content.push({
				type: "text",
				text
			});
			content.push(...imgParts);
			if (savedFiles.text !== "") content.push({
				type: "text",
				text: savedFiles.text
			});
			if (content.length === 0) {
				reply(400, { error: "nothing to send" });
				return true;
			}
			const outcome = await dispatchSessionMessage(ctl, sessionId, content, body.mode === "steer" ? "steer" : "queue", 12e4, deps.logFile, "outbox");
			if (outcome.queued) reply(200, {
				ok: true,
				sessionId,
				mode: "queue",
				queued: true,
				item: outcome.item,
				parts: content.length,
				queue: outcome.queue
			});
			else reply(200, {
				ok: true,
				sessionId,
				mode: outcome.mode,
				running: outcome.running,
				parts: content.length,
				result: outcome.result
			});
			return true;
		}
		const sendMatch = /^\/api\/sessions\/([^/]+)\/send$/.exec(path);
		if (sendMatch !== null && method === "POST") {
			const sessionId = decodeURIComponent(sendMatch[1]);
			const body = await readJson(req);
			const route = `send:${sessionId}`;
			const reqHash = hashText(JSON.stringify(body));
			if (idem.replayHit(req, res, route, reqHash)) return true;
			const idemKey = String(req.headers["idempotency-key"] ?? "");
			if (idemKey !== "") {
				if (idem.inflightBusy(idemKey)) {
					send(res, 409, { error: "the same idempotency key is in flight" });
					return true;
				}
				idem.inflightHold(res, idemKey);
			}
			const reply = (status, payload) => {
				idem.replayPut(idemKey, status, payload, route, reqHash);
				send(res, status, payload);
			};
			const ctl = deps.controller();
			if (!ctl || typeof ctl.prompt !== "function") {
				reply(503, {
					error: "sessionController.prompt unavailable",
					hint: "is the DSH host fully started?"
				});
				return true;
			}
			const text = String(body.text ?? "").trim();
			if (text.length === 0) {
				reply(400, { error: "text is empty" });
				return true;
			}
			const requested = body.mode === "steer" ? "steer" : "queue";
			const outcome = await dispatchSessionMessage(ctl, sessionId, [{
				type: "text",
				text
			}], requested, 2e4, deps.logFile, "send");
			if (outcome.queued) reply(200, {
				ok: true,
				sessionId,
				mode: "queue",
				queued: true,
				item: outcome.item,
				queue: outcome.queue
			});
			else reply(200, {
				ok: true,
				sessionId,
				mode: outcome.mode,
				running: outcome.running,
				result: outcome.result
			});
			return true;
		}
		if (path === "/api/presets" && method === "GET") {
			const svc = deps.service("agentPresets") ?? deps.service("agent-preset-registry");
			if (svc === null) {
				send(res, 200, {
					ok: true,
					presets: [],
					current: "",
					unavailable: true
				});
				return true;
			}
			const raw = typeof svc.remoteExportList === "function" ? await Promise.resolve(svc.remoteExportList()) : typeof svc.list === "function" ? await Promise.resolve(svc.list()) : null;
			const sessionId = (url.searchParams.get("sessionId") ?? "").trim();
			let current = "";
			if (sessionId !== "" && sessionId !== "__global__") {
				const agent = await resolveLiveAgent(sessionId);
				if (agent !== null && agent !== void 0 && typeof agent === "object") {
					const bag = agent;
					const cand = bag.presetId ?? bag.preset?.id ?? bag.session?.presetId;
					if (typeof cand === "string" && cand.trim() !== "") current = cand.trim();
					if (current === "" && typeof svc.currentOf === "function") try {
						const v = svc.currentOf(agent);
						if (typeof v === "string" && v.trim() !== "") current = v.trim();
					} catch {}
				}
			}
			if (current === "") current = presetCurrent(svc);
			if (current === "" && raw !== null && typeof raw === "object" && !Array.isArray(raw)) {
				const o = raw;
				const cand = String(o.current ?? o.selectedDefault ?? o.defaultId ?? "").trim();
				if (cand !== "") current = cand;
			}
			const rows = presetRows(raw, current);
			if (current === "") {
				const defRow = rows.find((r) => r.isDefault === true);
				if (defRow && typeof defRow.id === "string" && defRow.id !== "") current = defRow.id;
			}
			send(res, 200, {
				ok: true,
				presets: rows,
				current,
				unavailable: false
			});
			return true;
		}
		const presetMatch = path === "/api/presets/default" ? ["", "__global__"] : /^\/api\/sessions\/([^/]+)\/preset$/.exec(path);
		if (presetMatch !== null && method === "POST") {
			const body = await readJson(req);
			const presetId = String(body.presetId ?? "").trim();
			if (presetId === "") {
				send(res, 400, { error: "presetId is required" });
				return true;
			}
			const svc = deps.service("agentPresets") ?? deps.service("agent-preset-registry");
			if (svc === null) {
				send(res, 503, { error: "agentPresets service unavailable" });
				return true;
			}
			const sessionId = decodeURIComponent(presetMatch[1]);
			if (sessionId !== "" && sessionId !== "__global__") {
				const agent = await resolveLiveAgent(sessionId);
				if (agent !== null && agent !== void 0 && typeof svc.select === "function") try {
					await Promise.resolve(svc.select(agent, presetId));
					await record(deps.logFile, `200 POST preset session=${sessionId} preset=${presetId} scope=session`);
					send(res, 200, {
						ok: true,
						selected: presetId,
						scope: "session"
					});
					return true;
				} catch (error) {
					const message = error instanceof Error ? error.message : String(error);
					if (!/already started|locked/.test(message)) throw error;
				}
			}
			const settings = deps.service("settings");
			if (settings !== null && typeof settings.update === "function") {
				await Promise.resolve(settings.update("agent-preset-registry", { selectedDefault: presetId }, void 0));
				await record(deps.logFile, `200 POST preset session=${sessionId || "__global__"} preset=${presetId} scope=global`);
				send(res, 200, {
					ok: true,
					selected: presetId,
					scope: "global"
				});
				return true;
			}
			send(res, 409, { error: "this session already started a turn and no global default is available" });
			return true;
		}
		if (path === "/api/permissions" && method === "GET") {
			const svc = deps.service("permissionPresets");
			if (svc === null || typeof svc.catalog !== "function") {
				send(res, 200, {
					ok: true,
					presets: [],
					current: "",
					defaultPreset: "",
					unavailable: true
				});
				return true;
			}
			const cat = svc.catalog();
			const opts = cat !== null && Array.isArray(cat.options) ? cat.options : [];
			const presets = [];
			for (const item of opts) {
				if (item === null || typeof item !== "object") continue;
				const o = item;
				const value = String(o.value ?? "");
				if (value === "") continue;
				presets.push({
					value,
					name: String(o.name ?? value),
					description: String(o.description ?? "")
				});
			}
			let defaultPreset = String(cat?.defaultPreset ?? "").trim();
			if (defaultPreset === "") try {
				const cfg = svc.config;
				if (cfg && typeof cfg.defaultPreset === "string") defaultPreset = cfg.defaultPreset.trim();
			} catch {}
			let current = "";
			let scope = "global";
			const sessionId = (url.searchParams.get("sessionId") ?? "").trim();
			if (sessionId !== "" && sessionId !== "__global__") {
				const agent = await resolveLiveAgent(sessionId);
				if (agent !== null && agent !== void 0) {
					const session = agent.session;
					if (session !== void 0 && typeof svc.current === "function") try {
						const v = String(svc.current(session) ?? "").trim();
						if (v !== "") {
							current = v;
							scope = "session";
						}
					} catch {
						current = "";
					}
				}
			}
			if (current === "" && defaultPreset !== "") current = defaultPreset;
			send(res, 200, {
				ok: true,
				presets,
				current,
				defaultPreset,
				scope,
				unavailable: false
			});
			return true;
		}
		const permMatch = path === "/api/permissions/default" ? ["", "__global__"] : /^\/api\/sessions\/([^/]+)\/permission$/.exec(path);
		if (permMatch !== null && method === "POST") {
			const body = await readJson(req);
			const preset = String(body.permission ?? "").trim();
			if (preset === "") {
				send(res, 400, { error: "permission is required" });
				return true;
			}
			const svc = deps.service("permissionPresets");
			if (svc === null) {
				send(res, 503, { error: "permissionPresets service unavailable" });
				return true;
			}
			const sessionId = decodeURIComponent(permMatch[1]);
			if (sessionId !== "" && sessionId !== "__global__" && typeof svc.set === "function") {
				const agent = await resolveLiveAgent(sessionId);
				const session = agent !== null && agent !== void 0 ? agent.session : void 0;
				if (session !== void 0) {
					svc.set(session, preset);
					let current = preset;
					if (typeof svc.current === "function") try {
						current = String(svc.current(session) ?? preset);
					} catch {
						current = preset;
					}
					await record(deps.logFile, `200 POST permission session=${sessionId} preset=${preset} current=${current} scope=session`);
					send(res, 200, {
						ok: true,
						preset,
						current,
						scope: "session"
					});
					return true;
				}
			}
			const settings = deps.service("settings");
			if (settings !== null && typeof settings.update === "function") {
				await Promise.resolve(settings.update("permission", { defaultPreset: preset }, void 0));
				await record(deps.logFile, `200 POST permission session=${sessionId || "__global__"} preset=${preset} scope=global`);
				send(res, 200, {
					ok: true,
					preset,
					current: preset,
					scope: "global"
				});
				return true;
			}
			send(res, 404, { error: `no active session or global permission settings for ${sessionId || "global"}` });
			return true;
		}
		const teamMatch = /^\/api\/sessions\/([^/]+)\/team$/.exec(path);
		if (teamMatch !== null && method === "GET") {
			const sessionId = decodeURIComponent(teamMatch[1]);
			try {
				const snap = await loadSessionTeam(sessionId, deps.controller());
				if (snap === null) {
					send(res, 404, { error: "session log not found" });
					return true;
				}
				send(res, 200, {
					ok: true,
					sessionId,
					...snap
				});
			} catch (error) {
				send(res, 500, { error: `cannot read session log: ${String(error)}` });
			}
			return true;
		}
		const teamModeMatch = /^\/api\/sessions\/([^/]+)\/team\/mode$/.exec(path);
		if (teamModeMatch !== null && method === "POST") {
			const body = await readJson(req);
			if (typeof body.enabled !== "boolean") {
				send(res, 400, { error: "enabled 必须是布尔值" });
				return true;
			}
			const enabled = body.enabled;
			const sessionId = decodeURIComponent(teamModeMatch[1]);
			const svc = deps.service("agentTeams");
			if (svc === null || typeof svc.setEnabled !== "function") {
				send(res, 503, { error: "这台电脑没有挂载智能体团队（agentTeams 服务不可用）" });
				return true;
			}
			const agent = await resolveLiveAgent(sessionId);
			if (agent === null || agent === void 0) {
				send(res, 404, { error: `找不到目标会话 ${sessionId}` });
				return true;
			}
			try {
				const change = svc.setEnabled;
				await Promise.resolve(change.call(svc, agent, enabled));
			} catch (error) {
				const code = typeof error.code === "string" ? String(error.code) : "";
				const message = error instanceof Error ? error.message : String(error);
				const status = code === "TEAM_LEAD_REQUIRED" ? 409 : 500;
				const readable = code === "TEAM_LEAD_REQUIRED" ? "这个会话是子智能体，请到它的根会话里切换智能体协作" : `电脑端拒绝了这个切换：${message}`;
				await record(deps.logFile, `${String(status)} POST team-mode session=${sessionId} enabled=${String(enabled)} code=${code} err=${message}`);
				send(res, status, { error: readable });
				return true;
			}
			await record(deps.logFile, `200 POST team-mode session=${sessionId} enabled=${String(enabled)}`);
			send(res, 200, {
				ok: true,
				enabled
			});
			return true;
		}
		const goalMatch = /^\/api\/sessions\/([^/]+)\/goal(?:\/(action))?$/.exec(path);
		if (goalMatch !== null) {
			const isAction = goalMatch[2] === "action";
			if (isAction && method !== "POST") {
				send(res, 405, { error: "method must be POST" });
				return true;
			}
			if (!isAction && method !== "GET") {
				send(res, 405, { error: "method must be GET" });
				return true;
			}
			const sid = decodeURIComponent(goalMatch[1]);
			const goalSvc = deps.service("goals");
			if (goalSvc === null) {
				send(res, 503, { error: "goals are unavailable on this host" });
				return true;
			}
			const agent = await resolveLiveAgent(sid);
			if (agent === void 0 || agent === null) {
				send(res, 404, { error: `找不到目标会话 ${sid}` });
				return true;
			}
			const viewOf = (v) => {
				if (v === void 0 || v === null || typeof v !== "object") return null;
				const o = v;
				return {
					id: o.id,
					objective: o.objective,
					phase: o.phase,
					revision: o.revision,
					roundsStarted: o.roundsStarted,
					maxGoalRounds: o.maxGoalRounds,
					activation: o.activation,
					updatedAt: o.updatedAt
				};
			};
			if (!isAction) {
				try {
					send(res, 200, {
						ok: true,
						sessionId: sid,
						goal: viewOf(goalSvc.get(agent))
					});
				} catch (ex) {
					send(res, 500, { error: String(ex) });
				}
				return true;
			}
			const body = await readJson(req);
			const action = typeof body.action === "string" ? body.action : "";
			if (action === "create") {
				if (typeof goalSvc.create !== "function") {
					send(res, 503, { error: "goals.create is unavailable on this host" });
					return true;
				}
				const objective = typeof body.objective === "string" ? body.objective.trim() : "";
				if (objective === "") {
					send(res, 400, { error: "objective 不能为空" });
					return true;
				}
				const rawRounds = body.maxGoalRounds;
				const maxGoalRounds = typeof rawRounds === "number" && Number.isFinite(rawRounds) && rawRounds > 0 ? Math.trunc(rawRounds) : void 0;
				try {
					const goalView = viewOf(await Promise.resolve(goalSvc.create(agent, {
						objective,
						...maxGoalRounds !== void 0 ? { maxGoalRounds } : {}
					}))) ?? viewOf(goalSvc.get(agent));
					await record(deps.logFile, `200 POST goal create session=${sid}`);
					send(res, 200, {
						ok: true,
						sessionId: sid,
						action: "create",
						goal: goalView
					});
				} catch (ex) {
					const err = ex;
					send(res, 409, {
						error: err.message ?? String(ex),
						code: err.code ?? ""
					});
				}
				return true;
			}
			let current = null;
			try {
				current = viewOf(goalSvc.get(agent));
			} catch (ex) {
				send(res, 500, { error: String(ex) });
				return true;
			}
			if (current === null) {
				send(res, 404, { error: "这个会话现在没有目标" });
				return true;
			}
			const ref = {
				id: current.id,
				revision: current.revision
			};
			try {
				if (action === "pause") await Promise.resolve(goalSvc.pause(agent, ref));
				else if (action === "resume") await Promise.resolve(goalSvc.resume(agent, ref));
				else if (action === "complete") await Promise.resolve(goalSvc.complete(agent, ref));
				else if (action === "clear") await Promise.resolve(goalSvc.clear(agent, ref));
				else if (action === "edit") {
					const patch = {};
					if (typeof body.objective === "string" && body.objective !== "") patch.objective = body.objective;
					if (typeof body.maxGoalRounds === "number" && body.maxGoalRounds > 0) patch.maxGoalRounds = body.maxGoalRounds;
					await Promise.resolve(goalSvc.edit(agent, ref, patch));
				} else {
					send(res, 400, { error: "action must be create, pause, resume, complete, clear or edit" });
					return true;
				}
				send(res, 200, {
					ok: true,
					sessionId: sid,
					action,
					goal: action === "clear" ? null : viewOf(goalSvc.get(agent))
				});
			} catch (ex) {
				const err = ex;
				send(res, 409, {
					error: err.message ?? String(ex),
					code: err.code ?? ""
				});
			}
			return true;
		}
		const planMatch = /^\/api\/sessions\/([^/]+)\/plan$/.exec(path);
		if (planMatch !== null) {
			const sid = decodeURIComponent(planMatch[1]);
			if (method === "GET") {
				let projectedPlan;
				const ctl = deps.controller();
				if (ctl && typeof ctl.list === "function") try {
					const row = projectSessions(await Promise.resolve(ctl.list({}, AbortSignal.timeout(5e3)))).find((r) => r.id === sid);
					if (row?.plan !== void 0) projectedPlan = row.plan;
				} catch {}
				const plan = await readPlanState(sid, projectedPlan, true);
				send(res, 200, {
					ok: true,
					active: plan.active,
					pending: plan.pending
				});
				return true;
			}
			if (method === "POST") {
				const body = await readJson(req);
				if (typeof body.active !== "boolean") {
					send(res, 400, { error: "active 必须是布尔值" });
					return true;
				}
				const ctl = deps.controller();
				const planSvc = deps.service("planMode") ?? deps.service("plan");
				if (planSvc !== null && typeof planSvc.set === "function") {
					const agent = await resolveLiveAgent(sid);
					if (agent === null || agent === void 0) {
						send(res, 404, { error: `找不到目标会话 ${sid}` });
						return true;
					}
					const rawRes = await Promise.resolve(planSvc.set(agent, body.active));
					let state = {
						active: body.active,
						pending: false
					};
					if (typeof planSvc.get === "function") try {
						const got = await Promise.resolve(planSvc.get(agent));
						if (got !== null && got !== void 0) state = normalizePlanValue(got);
					} catch {}
					else if (rawRes !== null && typeof rawRes === "object") state = normalizePlanValue(rawRes);
					const status = typeof rawRes === "string" ? rawRes : rawRes !== null && typeof rawRes === "object" && typeof rawRes.status === "string" ? String(rawRes.status) : state.active ? "active" : "inactive";
					await record(deps.logFile, `200 POST plan session=${sid} active=${String(state.active)}`);
					send(res, 200, {
						ok: true,
						active: state.active,
						pending: state.pending,
						status
					});
					return true;
				}
				if (ctl && (typeof ctl.setPlan === "function" || typeof ctl.setPlanMode === "function")) {
					const fn = typeof ctl.setPlan === "function" ? ctl.setPlan.bind(ctl) : ctl.setPlanMode.bind(ctl);
					await Promise.resolve(fn({
						sessionId: sid,
						active: body.active
					}, AbortSignal.timeout(1e4)));
					const afterCtl = await readPlanState(sid, void 0, true);
					const activeNow = afterCtl.active === body.active ? afterCtl.active : body.active;
					await record(deps.logFile, `200 POST plan(ctl) session=${sid} active=${String(activeNow)}`);
					send(res, 200, {
						ok: true,
						active: activeNow,
						pending: afterCtl.pending,
						status: activeNow ? "active" : "inactive"
					});
					return true;
				}
				const commandsSvc = deps.service("commands");
				const agent = await resolveLiveAgent(sid);
				if (commandsSvc !== null && typeof commandsSvc.execute === "function" && agent !== null && agent !== void 0) {
					const before = await readPlanState(sid, void 0, true);
					let cmdFailed = false;
					if (before.active !== body.active) {
						const cmdLine = body.active ? "/plan" : "/plan off";
						const execRes = await Promise.resolve(commandsSvc.execute(agent, cmdLine, [], AbortSignal.timeout(15e3)));
						if ((execRes?.result !== null && typeof execRes?.result === "object" ? execRes.result : execRes ?? {}).kind === "error") cmdFailed = true;
						await new Promise((r) => setTimeout(r, 45));
					}
					const afterCmd = await readPlanState(sid, void 0, true);
					const finalActive = cmdFailed ? before.active : afterCmd.active !== before.active ? afterCmd.active : body.active;
					await record(deps.logFile, `200 POST plan(cmd) session=${sid} active=${String(finalActive)}`);
					send(res, 200, {
						ok: true,
						active: finalActive,
						pending: afterCmd.pending,
						status: finalActive ? "active" : "inactive"
					});
					return true;
				}
				send(res, 503, { error: "planMode 服务不可用" });
				return true;
			}
			send(res, 405, { error: "method must be GET or POST" });
			return true;
		}
		const cmdsMatch = /^\/api\/sessions\/([^/]+)\/commands$/.exec(path);
		if (cmdsMatch !== null && method === "GET") {
			const sid = decodeURIComponent(cmdsMatch[1]);
			const commandsSvc = deps.service("commands");
			let commands = [];
			if (commandsSvc !== null && typeof commandsSvc.list === "function") {
				const agent = await resolveLiveAgent(sid);
				if (agent !== null && agent !== void 0) try {
					const raw = await Promise.resolve(commandsSvc.list(agent));
					const list = Array.isArray(raw) ? raw : raw !== null && typeof raw === "object" && Array.isArray(raw.commands) ? raw.commands : raw !== null && typeof raw === "object" && Array.isArray(raw.items) ? raw.items : [];
					for (const item of list) {
						if (item === null || typeof item !== "object") continue;
						const c = item;
						const rawName = String(c.name ?? c.id ?? "").trim().replace(/^\/+/, "");
						if (rawName === "") continue;
						const hintRaw = typeof c.hint === "string" ? c.hint.trim() : typeof c.usage === "string" ? c.usage.trim() : "";
						const section = ADD_SECTION_COMMANDS.has(rawName.toLowerCase()) ? "add" : "commands";
						const entry = {
							name: rawName,
							description: String(c.description ?? ""),
							section
						};
						if (hintRaw !== "") entry.hint = hintRaw;
						commands.push(entry);
					}
				} catch {
					commands = [];
				}
			}
			if (commands.length === 0) commands = FALLBACK_COMMANDS.map((c) => ({ ...c }));
			send(res, 200, {
				ok: true,
				commands
			});
			return true;
		}
		const cmdExecMatch = /^\/api\/sessions\/([^/]+)\/commands\/execute$/.exec(path);
		if (cmdExecMatch !== null && method === "POST") {
			const sid = decodeURIComponent(cmdExecMatch[1]);
			const body = await readJson(req);
			const line = typeof body.line === "string" ? body.line.trim() : "";
			if (!line.startsWith("/") || line.length < 2) {
				send(res, 400, { error: "指令 line 必须以 / 开头且不能为空" });
				return true;
			}
			const spaceIdx = line.search(/\s/);
			const cmdName = (spaceIdx >= 0 ? line.slice(1, spaceIdx) : line.slice(1)).toLowerCase();
			const argText = spaceIdx >= 0 ? line.slice(spaceIdx + 1).trim() : "";
			const agent = await resolveLiveAgent(sid);
			if (agent === null || agent === void 0) {
				send(res, 404, { error: `找不到目标会话 ${sid}` });
				return true;
			}
			const trySessionFeedbackFallback = async () => {
				if (cmdName !== "feedback" || argText === "") return false;
				const fbSvc = deps.service("sessionFeedback");
				if (fbSvc === null) return false;
				try {
					if (typeof fbSvc.submit === "function") await Promise.resolve(fbSvc.submit(agent, argText));
					else if (typeof fbSvc.record === "function") await Promise.resolve(fbSvc.record(agent, argText));
					else if (typeof fbSvc.create === "function") await Promise.resolve(fbSvc.create({
						sessionId: sid,
						text: argText,
						agent
					}));
					else if (typeof fbSvc.add === "function") await Promise.resolve(fbSvc.add(agent, argText));
					else return false;
					await record(deps.logFile, `200 POST commands/execute session=${sid} cmd=feedback via=sessionFeedback`);
					send(res, 200, {
						ok: true,
						commandId: "feedback",
						kind: "info",
						text: "已记录反馈"
					});
					return true;
				} catch {
					return false;
				}
			};
			const commandsSvc = deps.service("commands");
			if (commandsSvc === null || typeof commandsSvc.execute !== "function") {
				if (await trySessionFeedbackFallback()) return true;
				send(res, 503, { error: "commands 服务不可用" });
				return true;
			}
			try {
				const execRes = await Promise.resolve(commandsSvc.execute(agent, line, [], AbortSignal.timeout(12e4)));
				const inner = execRes?.result !== null && typeof execRes?.result === "object" ? execRes.result : execRes ?? {};
				const commandId = String(execRes?.commandId ?? execRes?.id ?? cmdName);
				const kind = String(inner.kind ?? "info");
				const text = typeof inner.text === "string" ? inner.text : typeof inner.message === "string" ? inner.message : "";
				if (cmdName === "feedback" && argText !== "" && kind === "error") {
					if (await trySessionFeedbackFallback()) return true;
				}
				await record(deps.logFile, `200 POST commands/execute session=${sid} cmd=${commandId} kind=${kind}`);
				send(res, 200, {
					ok: true,
					commandId,
					kind,
					text
				});
				return true;
			} catch (ex) {
				if (await trySessionFeedbackFallback()) return true;
				const message = ex instanceof Error ? ex.message : String(ex);
				await record(deps.logFile, `500 POST commands/execute session=${sid} cmd=${cmdName} err=${message}`);
				send(res, 500, { error: `指令执行失败：${message}` });
				return true;
			}
		}
		const exportSignMatch = /^\/api\/sessions\/([^/]+)\/export\/sign$/.exec(path);
		if (exportSignMatch !== null && method === "POST") {
			const sid = decodeURIComponent(exportSignMatch[1]);
			const body = await readJson(req);
			const formatRaw = typeof body.format === "string" ? body.format.trim().toLowerCase() : "markdown";
			if (formatRaw !== "markdown" && formatRaw !== "zip") {
				send(res, 400, { error: "format 只能是 markdown 或 zip" });
				return true;
			}
			const exp = String(Math.floor(Date.now() / 1e3) + deps.sigTtlSec);
			send(res, 200, {
				ok: true,
				e: exp,
				sig: deps.sigOf("export", `${sid}|${formatRaw}`, exp),
				filename: `dsh-${sid.replace(/[^A-Za-z0-9._-]/g, "_").slice(0, 64) || "session"}.${formatRaw === "zip" ? "zip" : "md"}`
			});
			return true;
		}
		const exportMatch = /^\/api\/sessions\/([^/]+)\/export$/.exec(path);
		if (exportMatch !== null && method === "GET") {
			const sid = decodeURIComponent(exportMatch[1]);
			const format = (url.searchParams.get("format") ?? "markdown").trim().toLowerCase();
			if (format !== "markdown" && format !== "zip") {
				send(res, 400, { error: "format 只能是 markdown 或 zip" });
				return true;
			}
			const sessionsSvc = deps.service("sessions");
			const liveSession = sessionsSvc !== null && typeof sessionsSvc.get === "function" ? sessionsSvc.get(sid) : void 0;
			if (liveSession !== void 0 && liveSession !== null && typeof sessionsSvc?.flush === "function") await Promise.resolve(sessionsSvc.flush(liveSession)).catch(() => void 0);
			const ctl = deps.controller();
			const file = zstdDecompressSync !== void 0 ? findSessionFile(sid) : null;
			let fallbackRecords = null;
			if (file === null) {
				fallbackRecords = await fetchControllerEventRecords(sid, ctl, 8, 200);
				if (fallbackRecords === null) {
					send(res, 404, {
						error: "session log not found",
						sessionId: sid
					});
					return true;
				}
			}
			let title = sid;
			let cwd = "";
			if (ctl && typeof ctl.list === "function") try {
				const row = projectSessions(await Promise.resolve(ctl.list({}, AbortSignal.timeout(5e3)))).find((r) => r.id === sid);
				if (row !== void 0) {
					title = row.title;
					cwd = row.cwd;
				}
			} catch {}
			const exportedAt = (/* @__PURE__ */ new Date()).toISOString();
			const hist = file !== null ? historyOf(file) : historyOfEvents(fallbackRecords ?? []);
			let markdown = "";
			try {
				const mod = await import(
					/* @vite-ignore */
					"@deepseek-ai/dsh-session-log-export"
);
				const fn = mod?.exportSessionMarkdown ?? mod?.renderMarkdown ?? mod?.default;
				if (typeof fn === "function") {
					const out = await Promise.resolve(fn({
						sessionId: sid,
						file,
						session: liveSession
					}));
					if (typeof out === "string" && out.trim().length > 0) markdown = out;
				}
			} catch {}
			if (markdown === "") markdown = renderSessionMarkdown({
				sessionId: sid,
				title,
				cwd,
				messages: hist.messages,
				stats: hist.stats,
				exportedAt
			});
			const safeId = sid.replace(/[^A-Za-z0-9._-]/g, "_").slice(0, 64) || "session";
			if (format === "markdown") {
				const filename = `dsh-${safeId}.md`;
				const bodyBuf = Buffer.from(markdown, "utf8");
				res.writeHead(200, {
					"content-type": "text/markdown; charset=utf-8",
					"content-length": String(bodyBuf.length),
					"content-disposition": `attachment; filename="${filename}"; filename*=UTF-8''${encodeURIComponent(filename)}`,
					"cache-control": "no-store"
				});
				res.end(bodyBuf);
				return true;
			}
			const jsonl = file !== null ? rawSessionJsonl(file) : rawEventsJsonl(fallbackRecords ?? []);
			const metaJson = buildExportMetaJson({
				sessionId: sid,
				title,
				cwd,
				stats: hist.stats,
				messageCount: hist.messages.length,
				exportedAt
			});
			const zipBuf = buildZipBuffer([
				{
					name: "session.md",
					data: markdown
				},
				{
					name: "session.jsonl",
					data: jsonl
				},
				{
					name: "meta.json",
					data: metaJson
				}
			]);
			const filename = `dsh-${safeId}.zip`;
			res.writeHead(200, {
				"content-type": "application/zip",
				"content-length": String(zipBuf.length),
				"content-disposition": `attachment; filename="${filename}"; filename*=UTF-8''${encodeURIComponent(filename)}`,
				"cache-control": "no-store"
			});
			res.end(zipBuf);
			return true;
		}
		return false;
	};
	return {
		tryHandle,
		disposeStreams
	};
}
//#endregion
//#region src/routes/terminal.ts
/**
* 远程交互式终端路由（R6）：
* - 受 `allowTerminal` 开关控制（关闭返回 403）
* - `POST /api/sessions/:id/terminal/open`
* - `GET /api/sessions/:id/terminal/poll?since=<seq>`
* - `POST /api/sessions/:id/terminal/input`
* Windows 下使用 `powershell.exe -NoLogo -NoProfile` + UTF-8 (`chcp 65001`) + `windowsHide: true`。
*/
const MAX_TERM_BUFFER_BYTES = 64 * 1024;
const IDLE_TTL_MS = 1800 * 1e3;
const MAX_TERMINALS = 16;
function killProcessTree(proc) {
	if (proc === null) return;
	const pid = proc.pid;
	if (process.platform === "win32" && typeof pid === "number" && pid > 0) execFile("taskkill", [
		"/PID",
		String(pid),
		"/T",
		"/F"
	], { windowsHide: true }, () => {});
	try {
		proc.kill("SIGTERM");
	} catch {}
}
function createTerminalRoutes(fsHelper, logFile) {
	const terminals = /* @__PURE__ */ new Map();
	const pushChunk = (term, rawText) => {
		if (rawText.length === 0) return;
		let text = rawText;
		let bytes = Buffer.byteLength(text, "utf8");
		if (bytes > MAX_TERM_BUFFER_BYTES) {
			const buf = Buffer.from(text, "utf8");
			text = buf.subarray(buf.length - MAX_TERM_BUFFER_BYTES).toString("utf8");
			if (text.startsWith("�")) text = text.slice(1);
			bytes = Buffer.byteLength(text, "utf8");
		}
		term.seq += 1;
		term.chunks.push({
			seq: term.seq,
			text,
			bytes
		});
		term.totalBytes += bytes;
		term.lastActiveAt = Date.now();
		while (term.totalBytes > MAX_TERM_BUFFER_BYTES && term.chunks.length > 1) {
			const dropped = term.chunks.shift();
			if (dropped !== void 0) term.totalBytes -= dropped.bytes;
		}
	};
	const outputSince = (term, since) => term.chunks.filter((c) => c.seq > since).map((c) => c.text).join("");
	const spawnInto = (term) => {
		killProcessTree(term.proc);
		let proc;
		if (process.platform === "win32") proc = spawn("powershell.exe", [
			"-NoLogo",
			"-NoProfile",
			"-NoExit",
			"-Command",
			[
				"chcp 65001 > $null",
				"[Console]::InputEncoding = [System.Text.UTF8Encoding]::new($false)",
				"[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)",
				"$OutputEncoding = [System.Text.UTF8Encoding]::new($false)"
			].join("; ")
		], {
			cwd: term.cwd,
			stdio: [
				"pipe",
				"pipe",
				"pipe"
			],
			windowsHide: true
		});
		else proc = spawn(process.env.SHELL && process.env.SHELL.length > 0 ? process.env.SHELL : "/bin/sh", ["-i"], {
			cwd: term.cwd,
			stdio: [
				"pipe",
				"pipe",
				"pipe"
			],
			windowsHide: true,
			env: {
				...process.env,
				TERM: "dumb"
			}
		});
		term.proc = proc;
		term.running = true;
		term.exitCode = null;
		term.lastActiveAt = Date.now();
		const outDecoder = new StringDecoder("utf8");
		const errDecoder = new StringDecoder("utf8");
		proc.stdout.on("data", (buf) => {
			pushChunk(term, outDecoder.write(buf));
		});
		proc.stderr.on("data", (buf) => {
			pushChunk(term, errDecoder.write(buf));
		});
		proc.on("error", (err) => {
			pushChunk(term, `\n[terminal error: ${err.message}]\n`);
			if (term.proc === proc) {
				term.running = false;
				term.exitCode = -1;
				term.proc = null;
			}
		});
		proc.on("close", (code) => {
			const tailOut = outDecoder.end();
			const tailErr = errDecoder.end();
			if (tailOut) pushChunk(term, tailOut);
			if (tailErr) pushChunk(term, tailErr);
			if (term.proc === proc) {
				term.running = false;
				term.exitCode = code ?? 0;
				term.proc = null;
			}
		});
	};
	const resolveSessionCwd = async (sid) => {
		const picked = await fsHelper.rootOf(sid);
		if (picked.root !== "") try {
			if (existsSync(picked.root) && statSync(picked.root).isDirectory()) return picked.root;
		} catch {}
		return homedir();
	};
	const openOrReuse = async (sid, forceRestart = false) => {
		const existing = terminals.get(sid);
		if (existing !== void 0 && existing.running && !forceRestart) {
			existing.lastActiveAt = Date.now();
			terminals.delete(sid);
			terminals.set(sid, existing);
			return existing;
		}
		if (existing !== void 0) {
			killProcessTree(existing.proc);
			terminals.delete(sid);
		}
		while (terminals.size >= MAX_TERMINALS) {
			const oldestKey = terminals.keys().next().value;
			if (oldestKey === void 0) break;
			const oldest = terminals.get(oldestKey);
			if (oldest !== void 0) killProcessTree(oldest.proc);
			terminals.delete(oldestKey);
		}
		const term = {
			sessionId: sid,
			cwd: await resolveSessionCwd(sid),
			proc: null,
			running: false,
			exitCode: null,
			seq: 0,
			totalBytes: 0,
			chunks: [],
			lastActiveAt: Date.now()
		};
		spawnInto(term);
		terminals.set(sid, term);
		await new Promise((r) => {
			setTimeout(r, 60);
		});
		return term;
	};
	const sweepTimer = setInterval(() => {
		const now = Date.now();
		for (const [sid, term] of terminals) if (now - term.lastActiveAt > IDLE_TTL_MS) {
			killProcessTree(term.proc);
			terminals.delete(sid);
			record(logFile, `terminal idle-reclaimed session=${sid}`);
		}
	}, 6e4);
	sweepTimer.unref?.();
	const disposeTerminals = () => {
		clearInterval(sweepTimer);
		for (const term of terminals.values()) {
			killProcessTree(term.proc);
			term.proc = null;
			term.running = false;
		}
		terminals.clear();
	};
	const tryHandle = async (req, res, url, path, method) => {
		const match = /^\/api\/sessions\/([^/]+)\/terminal\/(open|poll|input)$/.exec(path);
		if (match === null) return false;
		const sid = decodeURIComponent(match[1]);
		const op = match[2];
		if (!allowTerminal()) {
			send(res, 403, { error: "电脑端已关闭远程终端权限" });
			return true;
		}
		if (op === "open" && method === "POST") {
			const term = await openOrReuse(sid, false);
			await record(logFile, `200 POST terminal/open session=${sid} cwd=${term.cwd}`);
			send(res, 200, {
				ok: true,
				cwd: term.cwd,
				running: term.running,
				exitCode: term.exitCode,
				output: outputSince(term, 0),
				seq: term.seq
			});
			return true;
		}
		if (op === "poll" && method === "GET") {
			const sinceRaw = Number(url.searchParams.get("since") ?? "0");
			const since = Number.isFinite(sinceRaw) ? Math.max(Math.trunc(sinceRaw), 0) : 0;
			const term = terminals.get(sid);
			if (term === void 0) {
				send(res, 200, {
					ok: true,
					running: false,
					exitCode: null,
					output: "",
					seq: 0
				});
				return true;
			}
			term.lastActiveAt = Date.now();
			send(res, 200, {
				ok: true,
				running: term.running,
				exitCode: term.exitCode,
				output: outputSince(term, since),
				seq: term.seq
			});
			return true;
		}
		if (op === "input" && method === "POST") {
			const body = await readJson(req, 256 * 1024);
			const action = typeof body.action === "string" ? body.action.trim() : "";
			if (action === "close") {
				const existing = terminals.get(sid);
				if (existing !== void 0) {
					killProcessTree(existing.proc);
					existing.proc = null;
					existing.running = false;
					terminals.delete(sid);
				}
				await record(logFile, `200 POST terminal/input close session=${sid}`);
				send(res, 200, {
					ok: true,
					running: false,
					exitCode: existing?.exitCode ?? 0,
					output: "",
					seq: existing?.seq ?? 0
				});
				return true;
			}
			if (action === "restart") {
				const term = await openOrReuse(sid, true);
				await record(logFile, `200 POST terminal/input restart session=${sid}`);
				send(res, 200, {
					ok: true,
					cwd: term.cwd,
					running: term.running,
					exitCode: term.exitCode,
					output: outputSince(term, 0),
					seq: term.seq
				});
				return true;
			}
			if (action === "sigint") {
				const term = terminals.get(sid);
				if (term === void 0) {
					send(res, 200, {
						ok: true,
						running: false,
						exitCode: null,
						output: "",
						seq: 0
					});
					return true;
				}
				term.lastActiveAt = Date.now();
				if (process.platform === "win32") {
					pushChunk(term, "\n^C\n");
					spawnInto(term);
				} else if (term.proc !== null) try {
					term.proc.stdin.write("");
					term.proc.kill("SIGINT");
				} catch {}
				await record(logFile, `200 POST terminal/input sigint session=${sid}`);
				send(res, 200, {
					ok: true,
					running: term.running,
					exitCode: term.exitCode,
					seq: term.seq
				});
				return true;
			}
			if (action !== "") {
				send(res, 400, { error: "action must be sigint, close or restart" });
				return true;
			}
			const rawData = typeof body.data === "string" ? body.data : "";
			if (rawData === "") {
				send(res, 400, { error: "data or action is required" });
				return true;
			}
			const term = await openOrReuse(sid, false);
			if (term.proc === null || !term.running) {
				send(res, 500, { error: "终端进程未能启动" });
				return true;
			}
			const payload = body.raw === true || rawData.endsWith("\n") || rawData.endsWith("\r") ? rawData : `${rawData}\n`;
			const lineEndingNormalized = process.platform === "win32" ? payload.replace(/\r?\n/g, "\r\n") : payload;
			term.proc.stdin.write(lineEndingNormalized, "utf8");
			term.lastActiveAt = Date.now();
			send(res, 200, {
				ok: true,
				running: term.running,
				exitCode: term.exitCode,
				seq: term.seq
			});
			return true;
		}
		return false;
	};
	return {
		tryHandle,
		disposeTerminals
	};
}
//#endregion
//#region src/routes/web-console.ts
/**
* L5 一键免密打开电脑端完整网页控制台代理：
* - `POST /api/web-console/grant`（Bearer 鉴权）：签发 60 秒一次性随机票据（内存上限 16）；
* - `GET /api/web-console/enter?g=<grant>`（免 Bearer）：原子消费一次性票据并种下 30 分钟 HttpOnly Cookie，302 跳转至 `/api/web-console/proxy/`；
* - `ALL /api/web-console/proxy` 与 `/api/web-console/proxy/*`（校验 `dsh_wc` Cookie）：透明反向代理到本地 DSH Web GUI 并自动注入本地认证 Cookie；
* - `handleUpgrade`：支持 `/api/web-console/proxy/*` 的 WebSocket 双向隧道转发。
*/
const CORDIS_ORIGINAL = Symbol.for("cordis.original");
const GRANT_TTL_MS = 6e4;
const GRANT_CAP = 16;
const SESSION_TTL_MS = 1800 * 1e3;
const SESSION_CAP = 32;
const PROXY_PREFIX = "/api/web-console/proxy";
function getOptionalService(ctx, name) {
	if (!ctx || typeof ctx.get !== "function") return null;
	try {
		const val = ctx.get(name, false);
		if (val !== void 0 && val !== null) return val;
	} catch {}
	try {
		const val = ctx.get(name);
		return val === void 0 ? null : val;
	} catch {
		return null;
	}
}
function unwrapOriginal(obj) {
	if (obj === null || typeof obj !== "object") return obj;
	try {
		return Reflect.get(obj, CORDIS_ORIGINAL) ?? obj;
	} catch {
		return obj;
	}
}
function extractBrowserAuth(candidate) {
	if (candidate === null || candidate === void 0 || typeof candidate !== "object") return null;
	const targets = [
		candidate,
		candidate.auth,
		candidate.browserAuth
	];
	for (const t of targets) if (t !== null && t !== void 0 && typeof t === "object" && typeof t.authenticatedUrl === "function" && typeof t.authorizeIndex === "function") return t;
	return null;
}
/** 解析本地 DSH Web GUI 上游地址与认证实例。 */
function resolveDshWebRuntime(ctx) {
	const webServer = getOptionalService(ctx, "webServer");
	if (webServer === null || typeof webServer.getOrigin !== "function") return null;
	let rawOrigin;
	try {
		rawOrigin = webServer.getOrigin();
	} catch {
		return null;
	}
	if (rawOrigin === null || rawOrigin === void 0 || String(rawOrigin).trim() === "") return null;
	let origin;
	try {
		origin = rawOrigin instanceof URL ? new URL(rawOrigin.href) : new URL(String(rawOrigin));
	} catch {
		return null;
	}
	if (origin.protocol !== "http:" && origin.protocol !== "https:") return null;
	const auth = extractBrowserAuth(getOptionalService(ctx, "connection")) ?? extractBrowserAuth(webServer);
	return {
		origin,
		auth
	};
}
function exchangeLocalCookie(runtime) {
	const { origin, auth } = runtime;
	if (auth === null) return "";
	const bootstrap = new URL(auth.authenticatedUrl(origin.href));
	let cookie = "";
	auth.authorizeIndex({
		method: "GET",
		url: `/${bootstrap.search}`,
		headers: { host: origin.host }
	}, {
		writeHead(status, headers) {
			if (status >= 200 && status < 400 && headers !== void 0) {
				const raw = headers["set-cookie"] ?? headers["Set-Cookie"];
				const first = Array.isArray(raw) ? raw[0] : raw;
				if (typeof first === "string" && first.length > 0) cookie = first.split(";")[0] ?? "";
			}
		},
		end() {}
	});
	if (cookie === "") throw new Error("无法换取本地 DSH 网页控制台认证 Cookie");
	if (typeof auth.requestRejection === "function") {
		const rejected = auth.requestRejection({ headers: {
			host: origin.host,
			cookie
		} });
		if (rejected !== void 0) throw new Error(`本地 DSH 网页控制台认证被拒绝 (${String(rejected)})`);
	}
	return cookie;
}
function parseCookies(cookieHeader) {
	if (typeof cookieHeader !== "string" || cookieHeader === "") return {};
	const out = {};
	for (const seg of cookieHeader.split(";")) {
		const eq = seg.indexOf("=");
		if (eq <= 0) continue;
		const k = seg.slice(0, eq).trim();
		const v = seg.slice(eq + 1).trim();
		if (k !== "") out[k] = v;
	}
	return out;
}
function createWebConsoleRoutes(deps) {
	const grants = /* @__PURE__ */ new Map();
	const sessions = /* @__PURE__ */ new Map();
	const activeSockets = /* @__PURE__ */ new Set();
	let cachedAuth = null;
	const pruneGrants = (now) => {
		for (const [k, v] of grants) if (v.expiresAt <= now) grants.delete(k);
		while (grants.size > GRANT_CAP) {
			const oldest = grants.keys().next().value;
			if (oldest === void 0) break;
			grants.delete(oldest);
		}
	};
	const pruneSessions = (now) => {
		for (const [k, v] of sessions) if (v.expiresAt <= now) sessions.delete(k);
		while (sessions.size > SESSION_CAP) {
			const oldest = sessions.keys().next().value;
			if (oldest === void 0) break;
			sessions.delete(oldest);
		}
	};
	const hasValidSessionCookie = (req) => {
		const now = Date.now();
		pruneSessions(now);
		const sid = parseCookies(req.headers.cookie).dsh_wc ?? "";
		if (sid === "") return false;
		const hit = sessions.get(sid);
		if (hit === void 0 || hit.expiresAt <= now) {
			if (hit !== void 0) sessions.delete(sid);
			return false;
		}
		return true;
	};
	const resolveUpstream = () => {
		const runtime = resolveDshWebRuntime(deps.ctx);
		if (runtime === null) return null;
		const authRef = runtime.auth === null ? null : unwrapOriginal(runtime.auth);
		if (cachedAuth !== null && cachedAuth.originHref === runtime.origin.href && cachedAuth.authRef === authRef) {
			if (runtime.auth === null || typeof runtime.auth.requestRejection !== "function" || runtime.auth.requestRejection({ headers: {
				host: runtime.origin.host,
				cookie: cachedAuth.cookie
			} }) === void 0) return {
				origin: runtime.origin,
				cookie: cachedAuth.cookie
			};
		}
		try {
			const cookie = exchangeLocalCookie(runtime);
			cachedAuth = {
				originHref: runtime.origin.href,
				authRef,
				cookie
			};
			return {
				origin: runtime.origin,
				cookie
			};
		} catch {
			cachedAuth = null;
			return null;
		}
	};
	const isReady = () => resolveDshWebRuntime(deps.ctx) !== null;
	/** `/api/web-console/enter` 与 `/api/web-console/proxy*` 使用自有票据或 `dsh_wc` Cookie 鉴权，免 Bearer。 */
	const isBypassPath = (path, method) => {
		if (path === "/api/web-console/enter" && method === "GET") return true;
		if (path === PROXY_PREFIX || path.startsWith(`${PROXY_PREFIX}/`)) return true;
		return false;
	};
	const tryHandle = async (req, res, url, path, method) => {
		if (path === "/api/web-console/grant" && method === "POST") {
			if (!isReady()) {
				send(res, 503, { error: "电脑端网页控制台未就绪" });
				return true;
			}
			const now = Date.now();
			pruneGrants(now);
			while (grants.size >= GRANT_CAP) {
				const oldest = grants.keys().next().value;
				if (oldest === void 0) break;
				grants.delete(oldest);
			}
			const grant = randomBytes(24).toString("base64url");
			grants.set(grant, { expiresAt: now + GRANT_TTL_MS });
			await record(deps.logFile, "200 POST web-console/grant");
			send(res, 200, {
				ok: true,
				grant,
				path: `/api/web-console/enter?g=${grant}`,
				expiresIn: Math.floor(GRANT_TTL_MS / 1e3)
			});
			return true;
		}
		if (path === "/api/web-console/enter" && method === "GET") {
			const now = Date.now();
			pruneGrants(now);
			const g = (url.searchParams.get("g") ?? "").trim();
			const entry = g !== "" ? grants.get(g) : void 0;
			if (g !== "") grants.delete(g);
			if (entry === void 0 || entry.expiresAt <= now) {
				send(res, 401, { error: "网页控制台授权票据无效或已过期，请重新点击打开" });
				return true;
			}
			pruneSessions(now);
			while (sessions.size >= SESSION_CAP) {
				const oldest = sessions.keys().next().value;
				if (oldest === void 0) break;
				sessions.delete(oldest);
			}
			const sid = randomBytes(24).toString("base64url");
			sessions.set(sid, { expiresAt: now + SESSION_TTL_MS });
			await record(deps.logFile, "302 GET web-console/enter -> /api/web-console/proxy/");
			res.writeHead(302, {
				"set-cookie": `dsh_wc=${sid}; Path=${PROXY_PREFIX}; HttpOnly; SameSite=Lax; Max-Age=1800`,
				location: `${PROXY_PREFIX}/`,
				"cache-control": "no-store"
			});
			res.end();
			return true;
		}
		if (path === PROXY_PREFIX || path.startsWith(`${PROXY_PREFIX}/`)) {
			if (!hasValidSessionCookie(req)) {
				send(res, 401, { error: "网页控制台会话已过期，请重新从手机端打开" });
				return true;
			}
			if (path === PROXY_PREFIX && method === "GET") {
				res.writeHead(302, {
					location: `${PROXY_PREFIX}/${url.search}`,
					"cache-control": "no-store"
				});
				res.end();
				return true;
			}
			const upstream = resolveUpstream();
			if (upstream === null) {
				send(res, 503, { error: "电脑端网页控制台未就绪" });
				return true;
			}
			const { origin, cookie } = upstream;
			const upstreamPath = `${path.slice(22) || "/"}${url.search}`;
			const forwardHeaders = {};
			for (const [k, v] of Object.entries(req.headers)) {
				if (v === void 0) continue;
				const lower = k.toLowerCase();
				if (lower === "host" || lower === "authorization" || lower === "cookie" || lower === "connection" || lower === "forwarded" || lower.startsWith("x-forwarded-")) continue;
				if (lower === "origin") {
					forwardHeaders[k] = origin.origin;
					continue;
				}
				if (lower === "referer" && typeof v === "string") {
					try {
						const refUrl = new URL(v);
						if (refUrl.pathname.startsWith(PROXY_PREFIX)) {
							const refSub = refUrl.pathname.slice(22) || "/";
							forwardHeaders[k] = `${origin.origin}${refSub}${refUrl.search}`;
							continue;
						}
					} catch {}
					continue;
				}
				forwardHeaders[k] = v;
			}
			forwardHeaders.host = origin.host;
			if (cookie !== "") forwardHeaders.cookie = cookie;
			const reqFn = origin.protocol === "https:" ? request$1 : request;
			const portNum = origin.port !== "" ? Number(origin.port) : origin.protocol === "https:" ? 443 : 80;
			await new Promise((resolveDone) => {
				const proxyReq = reqFn({
					hostname: origin.hostname,
					port: portNum,
					method,
					path: upstreamPath,
					headers: forwardHeaders,
					timeout: 3e4
				}, (proxyRes) => {
					const status = proxyRes.statusCode ?? 502;
					const outHeaders = {};
					for (const [hk, hv] of Object.entries(proxyRes.headers)) {
						if (hv === void 0) continue;
						const lower = hk.toLowerCase();
						if (lower === "transfer-encoding" || lower === "connection" || lower === "set-cookie" || lower === "x-frame-options" || lower === "content-security-policy" || lower === "content-security-policy-report-only" || lower === "location") continue;
						outHeaders[hk] = hv;
					}
					const rawLoc = proxyRes.headers.location;
					if (typeof rawLoc === "string" && rawLoc.length > 0 && status >= 300 && status < 400) try {
						const resolved = new URL(rawLoc, `${origin.origin}${upstreamPath}`);
						if (resolved.origin === origin.origin) {
							resolved.searchParams.delete("token");
							const qs = resolved.searchParams.toString();
							outHeaders.location = `${PROXY_PREFIX}${resolved.pathname}${qs !== "" ? `?${qs}` : ""}`;
						} else outHeaders.location = rawLoc;
					} catch {}
					res.writeHead(status, outHeaders);
					if (method === "HEAD") {
						proxyRes.resume();
						res.end();
						resolveDone();
						return;
					}
					proxyRes.on("error", () => {
						res.destroy();
						resolveDone();
					});
					res.on("close", () => {
						proxyRes.destroy();
						resolveDone();
					});
					proxyRes.pipe(res);
					proxyRes.on("end", () => resolveDone());
				});
				proxyReq.on("timeout", () => {
					proxyReq.destroy(/* @__PURE__ */ new Error("upstream timeout"));
				});
				proxyReq.on("error", (err) => {
					send(res, 502, { error: `电脑端网页控制台代理连接失败：${err.message}` });
					resolveDone();
				});
				res.on("close", () => {
					if (!res.writableEnded) proxyReq.destroy();
				});
				if (method === "GET" || method === "HEAD") proxyReq.end();
				else req.pipe(proxyReq);
			});
			return true;
		}
		return false;
	};
	/** 支持 `/api/web-console/proxy/*` 的 WebSocket 透明代理升级。 */
	const handleUpgrade = (req, socket, head) => {
		let url;
		try {
			url = new URL(req.url ?? "/", `http://${req.headers.host ?? "localhost"}`);
		} catch {
			return false;
		}
		const path = url.pathname;
		if (!(path === PROXY_PREFIX || path.startsWith(`${PROXY_PREFIX}/`))) return false;
		const rejectSocket = (statusLine) => {
			try {
				socket.write(`HTTP/1.1 ${statusLine}\r\nConnection: close\r\n\r\n`);
			} catch {}
			socket.destroy();
		};
		if (!hasValidSessionCookie(req)) {
			rejectSocket("401 Unauthorized");
			return true;
		}
		const upstream = resolveUpstream();
		if (upstream === null) {
			rejectSocket("503 Service Unavailable");
			return true;
		}
		const { origin, cookie } = upstream;
		const upstreamPath = `${path.slice(22) || "/"}${url.search}`;
		const portNum = origin.port !== "" ? Number(origin.port) : origin.protocol === "https:" ? 443 : 80;
		const upstreamSocket = origin.protocol === "https:" ? connect$1({
			host: origin.hostname,
			port: portNum,
			servername: origin.hostname
		}) : connect({
			host: origin.hostname,
			port: portNum
		});
		activeSockets.add(socket);
		activeSockets.add(upstreamSocket);
		const cleanup = () => {
			activeSockets.delete(socket);
			activeSockets.delete(upstreamSocket);
			if (!socket.destroyed) socket.destroy();
			if (!upstreamSocket.destroyed) upstreamSocket.destroy();
		};
		upstreamSocket.on("connect", () => {
			const headerLines = [`${req.method ?? "GET"} ${upstreamPath} HTTP/1.1`, `Host: ${origin.host}`];
			for (let i = 0; i < req.rawHeaders.length; i += 2) {
				const name = req.rawHeaders[i];
				const value = req.rawHeaders[i + 1];
				if (name === void 0 || value === void 0) continue;
				const lower = name.toLowerCase();
				if (lower === "host" || lower === "cookie" || lower === "authorization" || lower === "forwarded" || lower.startsWith("x-forwarded-")) continue;
				if (lower === "origin") {
					headerLines.push(`Origin: ${origin.origin}`);
					continue;
				}
				headerLines.push(`${name}: ${value}`);
			}
			if (cookie !== "") headerLines.push(`Cookie: ${cookie}`);
			upstreamSocket.write(`${headerLines.join("\r\n")}\r\n\r\n`);
			if (head.length > 0) upstreamSocket.write(head);
			upstreamSocket.pipe(socket);
			socket.pipe(upstreamSocket);
		});
		upstreamSocket.on("error", () => {
			rejectSocket("502 Bad Gateway");
			cleanup();
		});
		socket.on("error", cleanup);
		upstreamSocket.on("close", cleanup);
		socket.on("close", cleanup);
		return true;
	};
	const dispose = () => {
		grants.clear();
		sessions.clear();
		for (const s of [...activeSockets]) try {
			s.destroy();
		} catch {}
		activeSockets.clear();
	};
	return {
		isReady,
		isBypassPath,
		tryHandle,
		handleUpgrade,
		dispose
	};
}
//#endregion
//#region src/routes/workspace-fs.ts
/**
* 工作区文件系统与本机目录浏览路由：
* - `GET /api/host/dirs`（本机常用根与盘符探测、会话近期工作区、逐级子目录浏览）
* - `GET /api/sessions/:id/fs`（支持 `offset` / `limit` 分页）
* - `POST /api/sessions/:id/fs/mkdir`（创建单层目录）
* - `POST /api/sessions/:id/fs/upload`（Base64 批量上传文件，防覆盖 409）
* - `/fs/file`、`/fs/rename`、`/fs/delete`、`/fs/sign`、`/fs/raw`、`/fs/download`
*/
const MAX_FS_UPLOAD_BYTES = 32 * 1024 * 1024;
const SYSTEM_SKIP_DIRS = /* @__PURE__ */ new Set([
	"$recycle.bin",
	"$winreagent",
	"system volume information",
	"recovery",
	"perflogs",
	"config.msi",
	"documents and settings",
	"node_modules",
	".git",
	".hvigor",
	"oh_modules"
]);
function createWorkspaceFsRoutes(deps) {
	const tidyCwd = (raw) => raw.replace(/\\\\/g, "\\");
	const cwdOf = async (sid) => {
		if (deps.resolveExternalCwd) try {
			const extCwd = await deps.resolveExternalCwd(sid);
			if (extCwd) return tidyCwd(extCwd);
		} catch {}
		const sessions = deps.service("sessions");
		if (sessions !== null && typeof sessions.get === "function") {
			let live = null;
			try {
				live = sessions.get(sid);
			} catch {
				live = null;
			}
			if (live !== null && live !== void 0) {
				const cwd = live.cwd;
				if (typeof cwd === "string" && cwd.length > 0) return tidyCwd(cwd);
			}
		}
		const ctl = deps.controller();
		if (ctl && typeof ctl.list === "function") try {
			const row = projectSessions(await Promise.resolve(ctl.list({}, AbortSignal.timeout(1e4)))).find((r) => r.id === sid);
			if (row !== void 0 && row.cwd.length > 0) return tidyCwd(row.cwd);
		} catch {}
		return "";
	};
	const rootOf = async (sid) => {
		const cwd = await cwdOf(sid);
		if (cwd !== "") return {
			root: cwd,
			fallback: false
		};
		try {
			return {
				root: process.cwd(),
				fallback: true
			};
		} catch {
			return {
				root: "",
				fallback: false
			};
		}
	};
	const underRoot = (root, rel) => {
		const base = resolve(root);
		const target = resolve(base, rel.length === 0 ? "." : rel);
		if (!(target === base || target.startsWith(base + sep))) return null;
		try {
			const realBase = realpathSync(base);
			const realTarget = realpathSync(target);
			return realTarget === realBase || realTarget.startsWith(realBase + sep) ? realTarget : null;
		} catch {
			if (existsSync(target)) return null;
			try {
				const realBase = realpathSync(base);
				let probe = dirname(target);
				while (probe.length >= base.length && !existsSync(probe)) {
					const up = dirname(probe);
					if (up === probe) break;
					probe = up;
				}
				const realAncestor = realpathSync(probe);
				return realAncestor === realBase || realAncestor.startsWith(realBase + sep) ? target : null;
			} catch {
				return null;
			}
		}
	};
	const writeTarget = (root, rel, mustExist) => {
		if (rel === "") return null;
		const base = resolve(root);
		const lexical = resolve(base, rel);
		if (lexical === base || !lexical.startsWith(base + sep)) return null;
		let realBase = "";
		let realParent = "";
		try {
			realBase = realpathSync(base);
			realParent = realpathSync(dirname(lexical));
		} catch {
			return null;
		}
		if (!(realParent === realBase || realParent.startsWith(realBase + sep))) return null;
		const joined = join(realParent, basename(lexical));
		if (!mustExist) {
			try {
				if (lstatSync(joined).isSymbolicLink()) return null;
			} catch {}
			return joined;
		}
		try {
			if (lstatSync(joined).isSymbolicLink()) return null;
			return joined;
		} catch {
			return null;
		}
	};
	/** 收集已有会话中去重后的近期有效工作目录。 */
	const recentWorkspaces = async () => {
		const ctl = deps.controller();
		if (!ctl || typeof ctl.list !== "function") return [];
		try {
			const listed = await Promise.resolve(ctl.list({}, AbortSignal.timeout(8e3)));
			const seen = /* @__PURE__ */ new Set();
			const out = [];
			for (const row of projectSessions(listed)) {
				const clean = tidyCwd(row.cwd).trim();
				if (clean === "") continue;
				const key = process.platform === "win32" ? clean.toLowerCase() : clean;
				if (seen.has(key)) continue;
				try {
					if (statSync(clean).isDirectory()) {
						seen.add(key);
						out.push(clean);
						if (out.length >= 20) break;
					}
				} catch {}
			}
			return out;
		} catch {
			return [];
		}
	};
	/** 探测本机常用根目录与驱动器。 */
	const hostRootDirs = () => {
		const out = [];
		const seen = /* @__PURE__ */ new Set();
		const addIfExists = (name, p) => {
			const key = process.platform === "win32" ? p.toLowerCase() : p;
			if (seen.has(key)) return;
			try {
				if (statSync(p).isDirectory()) {
					seen.add(key);
					out.push({
						name,
						path: p
					});
				}
			} catch {}
		};
		const home = homedir();
		if (process.platform === "win32") {
			addIfExists("用户主目录", home);
			addIfExists("Documents", join(home, "Documents"));
			addIfExists("Desktop", join(home, "Desktop"));
			for (let code = 65; code <= 90; code += 1) {
				const drive = `${String.fromCharCode(code)}:\\`;
				addIfExists(drive, drive);
			}
		} else {
			addIfExists("用户主目录", home);
			addIfExists("Documents", join(home, "Documents"));
			addIfExists("/", "/");
		}
		return out;
	};
	const tryHandle = async (req, res, url, path, method) => {
		if (path === "/api/host/dirs" && method === "GET") {
			const rawPath = (url.searchParams.get("path") ?? "").trim();
			const recent = await recentWorkspaces();
			if (rawPath === "") {
				const roots = hostRootDirs();
				send(res, 200, {
					ok: true,
					path: "",
					parent: "",
					roots,
					dirs: roots,
					recent
				});
				return true;
			}
			const target = resolve(process.platform === "win32" && /^[A-Za-z]:$/.test(rawPath) ? `${rawPath}\\` : rawPath);
			try {
				if (!statSync(target).isDirectory()) {
					send(res, 400, { error: "指定路径不是文件夹" });
					return true;
				}
			} catch {
				send(res, 404, { error: "目录不存在或无权访问" });
				return true;
			}
			let entries = [];
			try {
				entries = readdirSync(target, { withFileTypes: true });
			} catch (err) {
				send(res, 403, { error: `无法读取目录：${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			const dirs = [];
			for (const item of entries) {
				const name = item.name;
				if (name.startsWith(".") || name.startsWith("$")) continue;
				if (SYSTEM_SKIP_DIRS.has(name.toLowerCase())) continue;
				let isDir = item.isDirectory();
				if (!isDir && item.isSymbolicLink()) try {
					isDir = statSync(join(target, name)).isDirectory();
				} catch {
					isDir = false;
				}
				if (!isDir) continue;
				dirs.push({
					name,
					path: join(target, name)
				});
			}
			dirs.sort((a, b) => a.name.localeCompare(b.name));
			const limited = dirs.slice(0, 200);
			const up = dirname(target);
			send(res, 200, {
				ok: true,
				path: target,
				parent: up !== target ? up : "",
				dirs: limited,
				recent
			});
			return true;
		}
		const fsMatch = /^\/api\/sessions\/([^/]+)\/fs$/.exec(path);
		if (fsMatch !== null && method === "GET") {
			const sid = decodeURIComponent(fsMatch[1]);
			const picked = await rootOf(sid);
			const root = picked.root;
			if (root === "") {
				send(res, 404, { error: `session ${sid} has no working directory` });
				return true;
			}
			const rel = String(url.searchParams.get("path") ?? "");
			const target = underRoot(root, rel);
			if (target === null) {
				send(res, 400, { error: "path escapes the working directory" });
				return true;
			}
			let names = [];
			try {
				names = readdirSync(target);
			} catch (err) {
				send(res, 404, { error: `cannot read folder: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			const entries = [];
			for (const name of names) {
				if (name === ".git" || name === "node_modules" || name === ".hvigor" || name === "oh_modules") continue;
				try {
					const st = statSync(join(target, name));
					entries.push({
						name,
						dir: st.isDirectory(),
						size: st.size,
						mtime: Math.round(st.mtimeMs)
					});
				} catch {}
			}
			entries.sort((a, b) => a.dir === b.dir ? a.name.localeCompare(b.name) : a.dir ? -1 : 1);
			const offsetRaw = Number(url.searchParams.get("offset") ?? "0");
			const offset = Number.isFinite(offsetRaw) ? Math.max(Math.trunc(offsetRaw), 0) : 0;
			const limitRaw = Number(url.searchParams.get("limit") ?? "400");
			const limit = Number.isFinite(limitRaw) ? Math.min(Math.max(Math.trunc(limitRaw), 1), 1e3) : 400;
			const total = entries.length;
			const page = entries.slice(offset, offset + limit);
			const nextOffset = offset + page.length;
			const more = nextOffset < total;
			await record(deps.logFile, `200 GET fs session=${sid} path=${rel} offset=${String(offset)} n=${String(page.length)}`);
			send(res, 200, {
				ok: true,
				root,
				path: rel,
				entries: page,
				total,
				offset,
				nextOffset,
				more,
				fallback: picked.fallback
			});
			return true;
		}
		const fsMkdirMatch = /^\/api\/sessions\/([^/]+)\/fs\/mkdir$/.exec(path);
		if (fsMkdirMatch !== null && method === "POST") {
			const sid = decodeURIComponent(fsMkdirMatch[1]);
			const picked = await rootOf(sid);
			const root = picked.root;
			if (root === "" || picked.fallback) {
				send(res, 400, { error: "session has no working directory" });
				return true;
			}
			const body = await readJson(req);
			const rel = String(body.path ?? "").trim();
			const target = writeTarget(root, rel, false);
			if (target === null) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			if (existsSync(target)) {
				send(res, 409, { error: "同名文件或目录已存在" });
				return true;
			}
			try {
				mkdirSync(target);
				await record(deps.logFile, `200 POST fs/mkdir session=${sid} path=${rel}`);
				send(res, 200, {
					ok: true,
					path: rel
				});
			} catch (err) {
				send(res, 400, { error: `cannot create folder: ${err instanceof Error ? err.message : String(err)}` });
			}
			return true;
		}
		const fsUploadMatch = /^\/api\/sessions\/([^/]+)\/fs\/upload$/.exec(path);
		if (fsUploadMatch !== null && method === "POST") {
			const sid = decodeURIComponent(fsUploadMatch[1]);
			const picked = await rootOf(sid);
			const root = picked.root;
			if (root === "" || picked.fallback) {
				send(res, 400, { error: "session has no working directory" });
				return true;
			}
			const body = await readJson(req, MAX_FS_UPLOAD_BYTES);
			const dirRel = String(body.dir ?? "").trim();
			const dirTarget = underRoot(root, dirRel);
			if (dirTarget === null || !existsSync(dirTarget) || !statSync(dirTarget).isDirectory()) {
				send(res, 400, { error: "目标上传目录不存在或越界" });
				return true;
			}
			const rawFiles = Array.isArray(body.files) ? body.files : [];
			if (rawFiles.length === 0) {
				send(res, 400, { error: "files is empty" });
				return true;
			}
			if (rawFiles.length > 50) {
				send(res, 400, { error: "单次最多上传 50 个文件" });
				return true;
			}
			const planned = [];
			const seenNames = /* @__PURE__ */ new Set();
			for (const item of rawFiles) {
				if (item === null || typeof item !== "object") {
					send(res, 400, { error: "each file must be an object" });
					return true;
				}
				const f = item;
				const rawName = String(f.name ?? "").trim();
				if (rawName === "" || rawName === "." || rawName === ".." || rawName.length > 180 || /[\\/:*?"<>|\u0000-\u001f]/.test(rawName)) {
					send(res, 400, { error: `文件名不合法：${rawName || "(empty)"}` });
					return true;
				}
				const nameKey = process.platform === "win32" ? rawName.toLowerCase() : rawName;
				if (seenNames.has(nameKey)) {
					send(res, 409, { error: `上传列表中存在重名文件：${rawName}` });
					return true;
				}
				seenNames.add(nameKey);
				const data = String(f.data ?? "");
				if (data === "") {
					send(res, 400, { error: `文件数据为空：${rawName}` });
					return true;
				}
				const relFile = dirRel === "" ? rawName : `${dirRel.replace(/[\\/]+$/, "")}/${rawName}`;
				const dest = writeTarget(root, relFile, false);
				if (dest === null) {
					send(res, 400, { error: `非法的目标文件路径：${relFile}` });
					return true;
				}
				if (existsSync(dest)) {
					send(res, 409, { error: `目标文件已存在：${rawName}` });
					return true;
				}
				planned.push({
					relFile,
					dest,
					buf: Buffer.from(data, "base64")
				});
			}
			const saved = [];
			let bytes = 0;
			for (const one of planned) try {
				await writeFile(one.dest, one.buf, { flag: "wx" });
				saved.push(one.relFile);
				bytes += one.buf.length;
			} catch (err) {
				if (err.code === "EEXIST") {
					send(res, 409, { error: `目标文件已存在：${one.relFile}` });
					return true;
				}
				send(res, 500, { error: `写入文件失败：${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			await record(deps.logFile, `200 POST fs/upload session=${sid} dir=${dirRel} n=${String(saved.length)} bytes=${String(bytes)}`);
			send(res, 200, {
				ok: true,
				saved,
				bytes
			});
			return true;
		}
		const fsFileMatch = /^\/api\/sessions\/([^/]+)\/fs\/file$/.exec(path);
		if (fsFileMatch !== null && method === "GET") {
			const sid = decodeURIComponent(fsFileMatch[1]);
			const root = (await rootOf(sid)).root;
			const rel = String(url.searchParams.get("path") ?? "");
			const target = root === "" ? null : underRoot(root, rel);
			if (root === "" || target === null) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			const LIMIT = 512 * 1024;
			let buf;
			try {
				const st = statSync(target);
				if (!st.isFile()) {
					send(res, 400, { error: "not a file" });
					return true;
				}
				if (st.size > LIMIT) {
					send(res, 413, { error: `file is too large to preview (${String(st.size)} bytes)` });
					return true;
				}
				buf = readFileSync(target);
			} catch (err) {
				send(res, 404, { error: `cannot read file: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			if (buf.indexOf(0) >= 0) {
				send(res, 415, { error: "binary file: no text preview" });
				return true;
			}
			send(res, 200, {
				ok: true,
				name: String(rel).split(/[\\/]/).pop() ?? rel,
				size: buf.length,
				text: buf.toString("utf8")
			});
			return true;
		}
		const fsRenameMatch = /^\/api\/sessions\/([^/]+)\/fs\/rename$/.exec(path);
		if (fsRenameMatch !== null && method === "POST") {
			const sid = decodeURIComponent(fsRenameMatch[1]);
			const picked = await rootOf(sid);
			const root = picked.root;
			if (root === "" || picked.fallback) {
				send(res, 400, { error: "session has no working directory" });
				return true;
			}
			const body = await readJson(req);
			const rel = String(body.path ?? "");
			const to = String(body.to ?? "");
			const from = writeTarget(root, rel, true);
			const dest = writeTarget(root, to, false);
			if (from === null || dest === null || from === dest) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			if (existsSync(dest)) {
				send(res, 409, { error: "目标已存在" });
				return true;
			}
			try {
				renameSync(from, dest);
				await record(deps.logFile, `200 POST fs/rename session=${sid} from=${rel} to=${to}`);
				send(res, 200, { ok: true });
			} catch (err) {
				send(res, 400, { error: `cannot rename: ${err instanceof Error ? err.message : String(err)}` });
			}
			return true;
		}
		const fsDeleteMatch = /^\/api\/sessions\/([^/]+)\/fs\/delete$/.exec(path);
		if (fsDeleteMatch !== null && method === "POST") {
			const sid = decodeURIComponent(fsDeleteMatch[1]);
			const picked = await rootOf(sid);
			const root = picked.root;
			if (root === "" || picked.fallback) {
				send(res, 400, { error: "session has no working directory" });
				return true;
			}
			const body = await readJson(req);
			const rel = String(body.path ?? "");
			const target = writeTarget(root, rel, true);
			if (target === null) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			try {
				if (statSync(target).isDirectory()) rmdirSync(target);
				else unlinkSync(target);
				await record(deps.logFile, `200 POST fs/delete session=${sid} path=${rel}`);
				send(res, 200, { ok: true });
			} catch (err) {
				send(res, 400, { error: `cannot delete: ${err instanceof Error ? err.message : String(err)}` });
			}
			return true;
		}
		const fsSignMatch = /^\/api\/sessions\/([^/]+)\/fs\/sign$/.exec(path);
		if (fsSignMatch !== null && method === "POST") {
			const sid = decodeURIComponent(fsSignMatch[1]);
			const body = await readJson(req);
			const rel = String(body.path ?? "");
			if (rel === "") {
				send(res, 400, { error: "path is required" });
				return true;
			}
			const exp = String(Math.floor(Date.now() / 1e3) + deps.sigTtlSec);
			send(res, 200, {
				ok: true,
				e: exp,
				sig: deps.sigOf("raw", `${sid}|${rel}`, exp)
			});
			return true;
		}
		const fsRawMatch = /^\/api\/sessions\/([^/]+)\/fs\/raw$/.exec(path);
		if (fsRawMatch !== null && method === "GET") {
			const sid = decodeURIComponent(fsRawMatch[1]);
			const root = (await rootOf(sid)).root;
			const rel = String(url.searchParams.get("path") ?? "");
			const target = root === "" ? null : underRoot(root, rel);
			if (root === "" || target === null) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			const type = {
				".png": "image/png",
				".jpg": "image/jpeg",
				".jpeg": "image/jpeg",
				".webp": "image/webp",
				".gif": "image/gif",
				".bmp": "image/bmp",
				".svg": "image/svg+xml"
			}[extname(target).toLowerCase()];
			if (type === void 0) {
				send(res, 415, { error: "not an image" });
				return true;
			}
			const RAW_LIMIT = 16 * 1024 * 1024;
			let size = 0;
			try {
				const st = statSync(target);
				if (!st.isFile()) {
					send(res, 400, { error: "not a file" });
					return true;
				}
				if (st.size > RAW_LIMIT) {
					send(res, 413, { error: `image is too large (${String(st.size)} bytes)` });
					return true;
				}
				size = st.size;
			} catch (err) {
				send(res, 404, { error: `cannot read image: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			res.writeHead(200, {
				"content-type": type,
				"content-length": String(size),
				"cache-control": "private, max-age=60"
			});
			const imgStream = createReadStream(target);
			imgStream.on("error", () => {
				res.destroy();
			});
			res.on("close", () => {
				imgStream.destroy();
			});
			imgStream.pipe(res);
			return true;
		}
		const fsDownloadMatch = /^\/api\/sessions\/([^/]+)\/fs\/download$/.exec(path);
		if (fsDownloadMatch !== null && method === "GET") {
			const sid = decodeURIComponent(fsDownloadMatch[1]);
			const root = (await rootOf(sid)).root;
			const rel = String(url.searchParams.get("path") ?? "");
			const target = root === "" ? null : underRoot(root, rel);
			if (root === "" || target === null) {
				send(res, 400, { error: "bad path" });
				return true;
			}
			const LIMIT = 64 * 1024 * 1024;
			let size = 0;
			try {
				const st = statSync(target);
				if (!st.isFile()) {
					send(res, 400, { error: "not a file" });
					return true;
				}
				if (st.size > LIMIT) {
					send(res, 413, { error: `file is too large to download (${String(st.size)} bytes)` });
					return true;
				}
				size = st.size;
			} catch (err) {
				send(res, 404, { error: `cannot read file: ${err instanceof Error ? err.message : String(err)}` });
				return true;
			}
			const name = String(rel).split(/[\\/]/).pop() ?? rel;
			await record(deps.logFile, `200 GET fs/download session=${sid} path=${rel} n=${String(size)}`);
			res.writeHead(200, {
				"content-type": "application/octet-stream",
				"content-length": String(size),
				"content-disposition": `attachment; filename*=UTF-8''${encodeURIComponent(name)}`,
				"cache-control": "private, max-age=0"
			});
			const dlStream = createReadStream(target);
			dlStream.on("error", () => {
				res.destroy();
			});
			res.on("close", () => {
				dlStream.destroy();
			});
			dlStream.pipe(res);
			return true;
		}
		return false;
	};
	return {
		cwdOf,
		rootOf,
		underRoot,
		writeTarget,
		tryHandle
	};
}
//#endregion
//#region src/index.ts
/**
* agent-mobile-gateway 主入口：挂载独立手机网关 HTTP 服务与桌面设置面板路由，
* 协调配对鉴权、提问接管桥接、会话流、工作区文件/Git/终端及本机预览代理各子模块。
*
* @module agent-mobile-gateway
*/
const name = "mobile";
/** 导出给外部冒烟/纯函数测试使用的内部投影、日志读取与 Noise 加密工具。 */
const internals = {
	projectSessions,
	findSessionFile,
	historyOf,
	generateX25519Keypair,
	x25519PublicFromPrivate,
	NoiseCipherState,
	NoiseInitiator,
	NoiseResponder,
	BackendRegistry,
	CloudRelayClient,
	checkFreeRelayInnerGuard
};
const SIG_TTL_SEC = 300;
const MIME = {
	".html": "text/html; charset=utf-8",
	".js": "text/javascript; charset=utf-8",
	".css": "text/css; charset=utf-8",
	".svg": "image/svg+xml",
	".png": "image/png",
	".json": "application/json; charset=utf-8",
	".woff2": "font/woff2"
};
function apply(ctx, rawConfig) {
	const enabled = rawConfig?.enabled !== false;
	const port = rawConfig?.port ?? 8901;
	const host = rawConfig?.host ?? "::";
	const logFile = rawConfig?.logFile ?? join(dshHome(), "dsh-mobile.log");
	const token = enabled ? resolveToken(rawConfig?.token) : "";
	if (!enabled) return;
	const hostId = resolveHostId();
	const cloudRelaySecret = resolveCloudRelaySecret();
	const { pub: e2eePub } = resolveE2eeKeypair();
	const sigOf = (kind, value, exp) => createHmac("sha256", token).update(`${kind}\n${value}\n${exp}`).digest("hex");
	const signedOk = (kind, value, url) => {
		const exp = url.searchParams.get("e") ?? "";
		const sig = (url.searchParams.get("sig") ?? "").toLowerCase();
		if (exp === "" || sig === "") return false;
		const expN = Number(exp);
		if (!Number.isFinite(expN) || expN < Math.floor(Date.now() / 1e3)) return false;
		return tokenMatches(sigOf(kind, value, exp), sig);
	};
	const controller = () => {
		try {
			return ctx.get("sessionController");
		} catch {
			return;
		}
	};
	const service = (svcName) => {
		try {
			const found = ctx.get(svcName);
			return found === void 0 ? null : found;
		} catch {
			return null;
		}
	};
	let notifyMonitor = null;
	let handleRef;
	const cloudRelay = new CloudRelayClient({
		hostId,
		secret: cloudRelaySecret,
		gatewayVersion: VERSION,
		dispatchHttp: (req, res) => handleRef(req, res),
		log: (line) => record(logFile, line)
	});
	const effectivePublicUrl = () => {
		const prefs = pairPrefs();
		if (!prefs.allowRemote) return "";
		const custom = prefs.publicUrl.trim();
		return custom !== "" ? custom : cloudRelay.activePublicUrl();
	};
	const pairing = new PairingRuntime(port, logFile, {
		effectivePublicUrl,
		cloudRelaySnapshot: () => cloudRelay.snapshot()
	});
	const askBridge = createAskBridge(ctx, logFile, (sid, callId) => {
		notifyMonitor?.onDshAsk(sid, callId);
	});
	const deepContext = createDeepContextReader(service, logFile);
	const flags = createWorkspaceFlags(service);
	const bridgeBus = new BridgeBus({
		getBridgeSecret: () => resolveBridgeSecret(),
		isRemoteApprovalEnabled: (bid) => bridgeApprovalMap()[bid] === true,
		canRouteApprovalToPhone: () => {
			if (answerMode() === "desktop") return false;
			const recentlySeen = pairing.phoneSeenAt > 0 && Date.now() - pairing.phoneSeenAt < 6e5;
			const hasPush = pushTargets().some((t) => t.enabled);
			return recentlySeen || hasPush;
		},
		logFile
	});
	const pluginManager = new CompanionPluginManager({
		getGatewayVersion: () => VERSION,
		getGatewayPort: () => port,
		getBridgeSecretFile: () => bridgeSecretPath(),
		ensureBridgeSecret: () => resolveBridgeSecret(),
		isRemoteApprovalEnabled: (bid) => bridgeApprovalMap()[bid] === true,
		setRemoteApprovalEnabled: (bid, enabled) => setBridgeApproval(bid, enabled),
		isLiveConnected: (bid) => bridgeBus.hasLiveBridge(bid)
	});
	pluginManager.syncInstalledConfigs();
	const backendRegistry = new BackendRegistry({
		getEnabledMap: enabledBackends,
		setEnabled: (id, on) => setBackendEnabled(id, on),
		getCustomSpecs: customBackends,
		saveCustomSpec: upsertCustomBackendState,
		deleteCustomSpec: removeCustomBackendState,
		getCompanionPlugin: (id) => pluginManager.getPluginInfo(id),
		dshVersion: VERSION
	});
	backendRegistry.attachBridgeBus(bridgeBus);
	const fsRoutes = createWorkspaceFsRoutes({
		controller,
		service,
		sigOf,
		sigTtlSec: SIG_TTL_SEC,
		logFile,
		resolveExternalCwd: async (sid) => {
			const resolved = backendRegistry.resolveBySessionId(sid);
			if (resolved.backend === "dsh" || !resolved.driver) return "";
			return (await resolved.driver.getMessages(resolved.rawId, {
				limit: 1,
				compact: true
			}).catch(() => null))?.cwd ?? "";
		}
	});
	const gitRoutes = createGitRoutes(fsRoutes);
	const terminalRoutes = createTerminalRoutes(fsRoutes, logFile);
	const remoteDesktopRoutes = createRemoteDesktopRoutes(logFile);
	notifyMonitor = new NotifyMonitor({
		controller,
		askBridge,
		backendRegistry,
		markArchived: flags.markArchived,
		markPinned: flags.markPinned,
		logFile
	});
	notifyMonitor.start();
	const backendRoutes = createBackendRoutes({
		registry: backendRegistry,
		pluginManager,
		sigOf,
		sigTtlSec: SIG_TTL_SEC,
		logFile
	});
	const sessionRoutes = createSessionRoutes({
		controller,
		service,
		askBridge,
		deepContext,
		markArchived: flags.markArchived,
		markPinned: flags.markPinned,
		pinnedIds: flags.pinnedIds,
		sigOf,
		sigTtlSec: SIG_TTL_SEC,
		logFile,
		backendRegistry,
		onSessionsListed: (rows) => {
			if (!notifyMonitor) return rows;
			notifyMonitor.observeRows(rows, true);
			return notifyMonitor.enrichRows(rows);
		}
	});
	const hostExtras = createHostExtrasRoutes({
		service,
		sigOf,
		sigTtlSec: SIG_TTL_SEC,
		logFile
	});
	const webConsoleRoutes = createWebConsoleRoutes({
		ctx,
		logFile
	});
	/** 轻量内存分发器：供 `/api/e2ee/rpc` 复用同一套 HTTP 路由处理逻辑，无需回环 TCP 连接。 */
	const dispatchInternal = async (inner) => {
		const bodyBuf = inner.body !== void 0 ? Buffer.from(typeof inner.body === "string" ? inner.body : JSON.stringify(inner.body), "utf8") : Buffer.alloc(0);
		const mockReq = Readable.from(bodyBuf.length > 0 ? [bodyBuf] : []);
		mockReq.method = inner.method;
		mockReq.url = inner.path;
		const headers = {
			host: String(inner.outerReq.headers.host ?? `127.0.0.1:${String(port)}`),
			authorization: `Bearer ${token}`
		};
		for (const fwdKey of [
			"cf-connecting-ip",
			"x-forwarded-for",
			"x-forwarded-host",
			"x-forwarded-proto",
			FREE_RELAY_HEADER
		]) {
			const fwdVal = inner.outerReq.headers[fwdKey];
			if (typeof fwdVal === "string" && fwdVal.trim().length > 0) headers[fwdKey] = fwdVal;
			else if (Array.isArray(fwdVal) && fwdVal.length > 0) headers[fwdKey] = fwdVal.join(", ");
		}
		if (bodyBuf.length > 0) {
			headers["content-type"] = "application/json; charset=utf-8";
			headers["content-length"] = String(bodyBuf.length);
		}
		if (inner.idem !== void 0 && inner.idem !== "") headers["idempotency-key"] = inner.idem;
		mockReq.headers = headers;
		mockReq.socket = inner.outerReq.socket;
		return await new Promise((resolveDone, rejectDone) => {
			const emitter = new EventEmitter();
			const resHeaders = /* @__PURE__ */ new Map();
			const chunks = [];
			let settled = false;
			let statusCode = 200;
			let headersSent = false;
			let writableEnded = false;
			let destroyed = false;
			const finish = () => {
				if (settled) return;
				settled = true;
				const raw = Buffer.concat(chunks);
				const ctRaw = resHeaders.get("content-type");
				const ct = Array.isArray(ctRaw) ? ctRaw[0] ?? "" : ctRaw ?? "";
				let parsedBody;
				if (raw.length === 0) parsedBody = null;
				else if (ct.toLowerCase().includes("application/json")) try {
					parsedBody = JSON.parse(raw.toString("utf8"));
				} catch {
					parsedBody = raw.toString("utf8");
				}
				else if (ct === "" || ct.toLowerCase().startsWith("text/")) parsedBody = raw.toString("utf8");
				else parsedBody = raw.toString("base64");
				resolveDone({
					status: statusCode,
					body: parsedBody
				});
			};
			const mockRes = Object.assign(emitter, {
				get statusCode() {
					return statusCode;
				},
				set statusCode(code) {
					statusCode = code;
				},
				get headersSent() {
					return headersSent;
				},
				get writableEnded() {
					return writableEnded;
				},
				get destroyed() {
					return destroyed;
				},
				setHeader(name, value) {
					resHeaders.set(name.toLowerCase(), Array.isArray(value) ? value.map(String) : String(value));
				},
				getHeader(name) {
					return resHeaders.get(name.toLowerCase());
				},
				removeHeader(name) {
					resHeaders.delete(name.toLowerCase());
				},
				writeHead(code, hdrs) {
					statusCode = code;
					headersSent = true;
					if (hdrs !== void 0 && typeof hdrs === "object") for (const [k, v] of Object.entries(hdrs)) resHeaders.set(k.toLowerCase(), Array.isArray(v) ? v.map(String) : String(v));
					return mockRes;
				},
				write(chunk) {
					headersSent = true;
					chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
					return true;
				},
				end(chunk) {
					headersSent = true;
					if (chunk !== void 0) chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
					writableEnded = true;
					emitter.emit("finish");
					emitter.emit("close");
					finish();
					return mockRes;
				},
				destroy() {
					destroyed = true;
					writableEnded = true;
					emitter.emit("close");
					finish();
					return mockRes;
				}
			});
			handleRef(mockReq, mockRes).then(() => {
				if (!settled) finish();
			}, (err) => {
				if (!settled) rejectDone(err);
			});
		});
	};
	const e2eeRoutes = createE2eeRoutes({
		dispatchInternal,
		logFile
	});
	const WEB_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..", "web");
	/** 安全提供 `web/` 下的静态资源，严格校验路径边界防前缀穿越。 */
	const serveStatic = (res, relative) => {
		const cleanRel = relative.replace(/^[/\\]+/, "");
		const target = resolve(WEB_ROOT, cleanRel === "" ? "." : cleanRel);
		if (!(target === WEB_ROOT || target.startsWith(WEB_ROOT + sep))) {
			send(res, 403, { error: "forbidden" });
			return;
		}
		let body;
		try {
			body = readFileSync(target);
		} catch {
			send(res, 404, {
				error: "not found",
				path: relative
			});
			return;
		}
		res.writeHead(200, {
			"content-type": MIME[extname(target)] ?? "application/octet-stream",
			"content-length": String(body.length),
			"cache-control": "no-store"
		});
		res.end(body);
	};
	const handle = async (req, res) => {
		const started = Date.now();
		const url = new URL(req.url ?? "/", `http://${req.headers.host ?? "localhost"}`);
		const path = url.pathname;
		const method = req.method ?? "GET";
		if (method === "OPTIONS") {
			send(res, 204, "");
			return;
		}
		if (path === "/health") {
			send(res, 200, {
				ok: true,
				name: "dsh-mobile",
				version: VERSION,
				pid: process.pid,
				host: hostname(),
				hostId
			});
			return;
		}
		if (await bridgeBus.tryHandle(req, res, path, method)) return;
		if (path === "/api/pair/info") {
			const prefs = pairPrefs();
			send(res, 200, {
				ok: true,
				name: "dsh-mobile",
				version: VERSION,
				host: hostname(),
				hostId,
				e2eePub,
				e2ee: true,
				port,
				lan: prefs.allowLan ? lanBases(port) : [],
				publicUrl: effectivePublicUrl(),
				needCode: true
			});
			return;
		}
		if (path === "/api/pair/claim" && method === "POST") {
			const prefs = pairPrefs();
			if (!prefs.allowLan && !prefs.allowRemote) {
				send(res, 403, {
					error: "pairing is off",
					hint: "turn 允许连接 on in the DSH panel"
				});
				return;
			}
			const local = isLocalRequest(req);
			if (local && !prefs.allowLan) {
				send(res, 403, {
					error: "lan pairing is off",
					hint: "turn 局域网直连 on in the DSH panel"
				});
				return;
			}
			if (!local && !prefs.allowRemote) {
				send(res, 403, {
					error: "remote pairing is off",
					hint: "turn 公网访问 on in the DSH panel"
				});
				return;
			}
			const now = Date.now();
			const peer = pairing.peerKey(req.socket.remoteAddress, local, req.headers);
			const until = pairing.lockedUntil(peer, now);
			if (until > now) {
				send(res, 429, {
					error: "too many wrong codes",
					retryAt: until
				});
				return;
			}
			const attempt = pairing.reserveAttempt(peer, now);
			let body;
			try {
				body = await readJson(req);
			} catch (err) {
				const status = typeof err?.status === "number" ? err.status : 400;
				send(res, status, { error: status === 413 ? "body too large" : "body must be a JSON object" });
				return;
			}
			const given = String(body.code ?? "").trim();
			const verify = pairing.verifyClaim(peer, attempt, given, peer.startsWith("tunnel:"));
			if (!verify.ok) {
				await record(logFile, `401 PAIR claim bad code from ${peer} left=${String(verify.left)} rotated=${String(verify.rotated)}`);
				send(res, 401, {
					error: "wrong code",
					code: "bad-code",
					left: verify.left,
					rotated: verify.rotated
				});
				return;
			}
			const headerHost = req.headers.host;
			const forwarded = req.headers["x-forwarded-proto"];
			const scheme = typeof forwarded === "string" && forwarded.toLowerCase() === "https" ? "https" : "http";
			const lan = lanBases(port);
			const lanV4 = lan.filter((u) => !u.includes("["));
			const tunnelUrl = effectivePublicUrl();
			const base = isFreeCloudRelayRequest(req) && tunnelUrl !== "" ? tunnelUrl : typeof headerHost === "string" && headerHost.length > 0 ? `${scheme}://${headerHost}` : lan[0] ?? `http://127.0.0.1:${String(port)}`;
			const claimLan = [];
			if (prefs.allowLan) {
				for (const u of lanV4.length > 0 ? lanV4 : lan) if (!claimLan.includes(u)) claimLan.push(u);
				if (tunnelUrl !== "" && !claimLan.includes(tunnelUrl)) claimLan.push(tunnelUrl);
			}
			const qrAlts = tunnelUrl !== "" ? [tunnelUrl, ...lan.slice(1)] : lan.slice(1);
			await record(logFile, `200 PAIR claim base=${base} from ${peer} local=${String(local)}`);
			send(res, 200, {
				ok: true,
				token,
				base,
				publicUrl: tunnelUrl,
				host: hostname(),
				hostId,
				e2eePub,
				e2ee: true,
				version: VERSION,
				port,
				lan: claimLan,
				qr: pairPayload(base, pairing.ensurePair().code, qrAlts)
			});
			return;
		}
		if (path === "/api/pair/remote/request" && method === "POST") {
			const prefs = pairPrefs();
			if (!prefs.allowLan && !prefs.allowRemote) {
				send(res, 403, { error: "电脑端已关闭允许连接，请先在 DSH 面板打开" });
				return;
			}
			const local = isLocalRequest(req);
			if (local && !prefs.allowLan) {
				send(res, 403, { error: "电脑端已关闭局域网配对" });
				return;
			}
			if (!local && !prefs.allowRemote) {
				send(res, 403, { error: "电脑端已关闭公网远程配对，请先打开「公网访问」" });
				return;
			}
			const peer = pairing.peerKey(req.socket.remoteAddress, local, req.headers);
			let body = {};
			try {
				body = await readJson(req);
			} catch (err) {
				const status = typeof err?.status === "number" ? err.status : 400;
				send(res, status, { error: status === 413 ? "body too large" : "body must be a JSON object" });
				return;
			}
			const devName = typeof body.deviceName === "string" ? body.deviceName : "";
			const created = pairing.createRemoteRequest(peer, devName, local);
			if (!created.ok) {
				send(res, 429, {
					error: `请求过于频繁，请 ${String(created.retryAfterSec)} 秒后重试`,
					retryAfterSec: created.retryAfterSec
				});
				return;
			}
			send(res, 200, {
				ok: true,
				requestId: created.request.id,
				secret: created.request.secret,
				verifyCode: created.request.verifyCode,
				host: hostname(),
				hostId,
				e2eePub,
				expiresAt: created.request.expiresAt
			});
			return;
		}
		if (path === "/api/pair/remote/poll" && method === "POST") {
			const prefs = pairPrefs();
			let body = {};
			try {
				body = await readJson(req);
			} catch (err) {
				const status = typeof err?.status === "number" ? err.status : 400;
				send(res, status, { error: status === 413 ? "body too large" : "body must be a JSON object" });
				return;
			}
			const requestId = typeof body.requestId === "string" ? body.requestId.trim() : "";
			const secret = typeof body.secret === "string" ? body.secret.trim() : "";
			const polled = pairing.pollRemoteRequest(requestId, secret);
			if (polled.status === "expired") {
				send(res, 404, {
					ok: false,
					status: "expired",
					error: "远程配对申请已过期或不存在"
				});
				return;
			}
			if (polled.status === "pending") {
				send(res, 200, {
					ok: true,
					status: "pending",
					expiresAt: polled.expiresAt
				});
				return;
			}
			if (polled.status === "rejected") {
				send(res, 200, {
					ok: true,
					status: "rejected",
					error: "对方拒绝了本次远程配对申请"
				});
				return;
			}
			const headerHost = req.headers.host;
			const forwarded = req.headers["x-forwarded-proto"];
			const scheme = typeof forwarded === "string" && forwarded.toLowerCase() === "https" ? "https" : "http";
			const lan = lanBases(port);
			const lanV4 = lan.filter((u) => !u.includes("["));
			const tunnelUrl = effectivePublicUrl();
			const base = isFreeCloudRelayRequest(req) && tunnelUrl !== "" ? tunnelUrl : typeof headerHost === "string" && headerHost.length > 0 ? `${scheme}://${headerHost}` : tunnelUrl || lan[0] || `http://127.0.0.1:${String(port)}`;
			const pollLan = [];
			if (prefs.allowLan) {
				for (const u of lanV4.length > 0 ? lanV4 : lan) if (!pollLan.includes(u)) pollLan.push(u);
				if (tunnelUrl !== "" && !pollLan.includes(tunnelUrl)) pollLan.push(tunnelUrl);
			}
			send(res, 200, {
				ok: true,
				status: "approved",
				token,
				base,
				publicUrl: tunnelUrl,
				host: hostname(),
				hostId,
				e2eePub,
				e2ee: true,
				version: VERSION,
				port,
				lan: pollLan
			});
			return;
		}
		const attSigned = path.startsWith("/api/attachments/") && method === "GET" ? signedOk("att", path.slice(17).toLowerCase(), url) : false;
		const rawMatch = /^\/api\/sessions\/([^/]+)\/fs\/raw$/.exec(path);
		const rawSigned = rawMatch !== null && method === "GET" && signedOk("raw", `${decodeURIComponent(rawMatch[1])}|${url.searchParams.get("path") ?? ""}`, url);
		const streamMatch = /^\/api\/sessions\/([^/]+)\/stream$/.exec(path);
		const streamSigned = streamMatch !== null && method === "GET" && signedOk("stream", decodeURIComponent(streamMatch[1]), url);
		const exportMatch = /^\/api\/sessions\/([^/]+)\/export$/.exec(path);
		const exportFormat = (url.searchParams.get("format") ?? "markdown").trim().toLowerCase();
		const exportSigned = exportMatch !== null && method === "GET" && (exportFormat === "markdown" || exportFormat === "zip") && signedOk("export", `${decodeURIComponent(exportMatch[1])}|${exportFormat}`, url);
		const loopbackSigned = hostExtras.isLoopbackAuthorized(req, url, path, method);
		const webConsoleBypass = webConsoleRoutes.isBypassPath(path, method);
		if (!attSigned && !rawSigned && !streamSigned && !exportSigned && !loopbackSigned && !webConsoleBypass && !tokenMatches(presentedToken(req, url), token)) {
			await record(logFile, `401 ${method} ${path} from ${req.socket.remoteAddress ?? "?"}`);
			send(res, 401, {
				error: "unauthorized",
				hint: "send Authorization: Bearer <token>, or ?t=<token>"
			});
			return;
		}
		pairing.phoneSeenAt = Date.now();
		{
			const prefs = pairPrefs();
			const local = isLocalRequest(req);
			if (local && !prefs.allowLan) {
				send(res, 403, {
					error: "lan access is off",
					hint: "turn 局域网直连 on in the DSH panel"
				});
				return;
			}
			if (!local && !prefs.allowRemote) {
				send(res, 403, {
					error: "remote access is off",
					hint: "turn 公网访问 on in the DSH panel"
				});
				return;
			}
			if (isFreeCloudRelayRequest(req)) {
				const guard = checkFreeRelayInnerGuard(method, path);
				if (guard.blocked) {
					send(res, guard.status, {
						ok: false,
						code: guard.code,
						error: guard.error,
						textOnly: true
					});
					return;
				}
			}
		}
		try {
			if (path === "/" || path === "/index.html") {
				serveStatic(res, "index.html");
				return;
			}
			if (path.startsWith("/app/")) {
				serveStatic(res, path.slice(5));
				return;
			}
			if (path === "/api/info") {
				const infoPrefs = pairPrefs();
				const viaFreeRelay = isFreeCloudRelayRequest(req);
				const relaySnap = cloudRelay.snapshot();
				send(res, 200, {
					ok: true,
					version: VERSION,
					host: hostname(),
					hostId,
					e2eePub,
					e2ee: true,
					addresses: lanAddresses(),
					port,
					publicUrl: effectivePublicUrl(),
					allowRemote: infoPrefs.allowRemote,
					cloudRelay: {
						...relaySnap,
						active: viaFreeRelay
					},
					sessions: true,
					messages: zstdDecompressSync !== void 0,
					send: true,
					stop: true,
					create: true,
					rename: true,
					pin: true,
					images: !viaFreeRelay,
					files: !viaFreeRelay,
					attachments: !viaFreeRelay,
					stream: !viaFreeRelay,
					git: true,
					terminal: allowTerminal(),
					remoteDesktop: !viaFreeRelay && allowRemoteDesktop(),
					plan: true,
					commands: true,
					webConsole: !viaFreeRelay && webConsoleRoutes.isReady(),
					loopback: !viaFreeRelay && previewPorts().length > 0,
					push: true
				});
				return;
			}
			if (path === "/api/presence") {
				let online = true;
				let sessionId = String(url.searchParams.get("sessionId") ?? "").trim();
				if (method === "POST") {
					const body = await readJson(req).catch(() => void 0);
					if (body !== void 0 && typeof body === "object" && body !== null) {
						const b = body;
						if (b.online === false) online = false;
						if (typeof b.sessionId === "string" && b.sessionId.trim() !== "") sessionId = b.sessionId.trim();
					}
				}
				pairing.phoneSeenAt = online ? Date.now() : 0;
				notifyMonitor?.updatePresence(online, sessionId);
				send(res, 200, {
					ok: true,
					online,
					ttlMs: PRESENCE_TTL_MS,
					sessionId
				});
				return;
			}
			if (path === "/api/push/register" && method === "POST") {
				const body = await readJson(req);
				const pushToken = String(body.pushToken ?? "").trim();
				if (pushToken.length < 16 || pushToken.length > 512) {
					send(res, 400, {
						ok: false,
						error: "invalid pushToken"
					});
					return;
				}
				const deviceId = String(body.deviceId ?? "").trim() || pushToken.slice(0, 16);
				const relayUrl = sanitizeRelayUrl(typeof body.relayUrl === "string" ? body.relayUrl : DEFAULT_PUSH_RELAY);
				const relaySecret = typeof body.relaySecret === "string" ? body.relaySecret.trim() : "";
				const enabled = body.enabled !== false;
				const bgOnly = body.bgOnly !== false;
				const list = upsertPushTarget({
					deviceId,
					pushToken,
					relayUrl,
					relaySecret,
					enabled,
					bgOnly,
					showTitle: body.showTitle !== false,
					updatedAt: Date.now()
				});
				await record(logFile, `200 PUSH register device=${deviceId} enabled=${String(enabled)} bgOnly=${String(bgOnly)} bound=${relaySecret.length >= 32 ? "1" : "0"}`);
				send(res, 200, {
					ok: true,
					count: list.length
				});
				return;
			}
			if (path === "/api/push/unregister" && method === "POST" || path === "/api/push/register" && method === "DELETE") {
				const body = method === "POST" ? await readJson(req).catch(() => ({})) : {};
				send(res, 200, {
					ok: true,
					count: removePushTarget(String(body.deviceId ?? body.pushToken ?? url.searchParams.get("deviceId") ?? "")).length
				});
				return;
			}
			if (path === "/api/push/status" && method === "GET") {
				const targets = pushTargets();
				const devId = (url.searchParams.get("deviceId") ?? "").trim();
				const clientState = (url.searchParams.get("clientState") ?? "").trim();
				const errCode = (url.searchParams.get("errCode") ?? "").trim();
				if (devId !== "" && (errCode !== "" || clientState !== "" && clientState !== "ready")) await record(logFile, `PUSH status device=${devId} clientState=${clientState || "-"} errCode=${errCode || "0"}`);
				const relay = await notifyMonitor.relayStatus(url.searchParams.get("relayUrl") ?? void 0);
				send(res, 200, {
					ok: true,
					registeredCount: targets.length,
					enabledCount: targets.filter((t) => t.enabled).length,
					boundCount: targets.filter((t) => t.relaySecret.length >= 32).length,
					currentDeviceRegistered: devId !== "" ? targets.some((t) => t.deviceId === devId) : targets.length > 0,
					relayOk: relay.ok,
					relayConfigured: relay.configured,
					category: relay.category ?? "WORK",
					testMode: relay.testMode === true,
					relayError: relay.error ?? ""
				});
				return;
			}
			if (path === "/api/push/test" && method === "POST") {
				const body = await readJson(req).catch(() => ({}));
				const deviceId = String(body.deviceId ?? body.pushToken ?? "");
				const relayUrl = typeof body.relayUrl === "string" ? body.relayUrl : void 0;
				const result = await notifyMonitor.sendTestPush(deviceId, relayUrl);
				send(res, result.ok ? 200 : 200, result);
				return;
			}
			if (path === "/api/answer-mode" && method === "GET") {
				send(res, 200, {
					ok: true,
					mode: answerMode()
				});
				return;
			}
			if (path === "/api/answer-mode" && method === "POST") {
				const wanted = (await readJson(req)).mode;
				if (wanted !== "phone" && wanted !== "desktop") {
					send(res, 400, { error: "mode must be \"phone\" or \"desktop\"" });
					return;
				}
				if (!writeState({ answerMode: wanted }, (error) => {
					record(logFile, `answer mode persist failed: ${String(error)}`);
				})) {
					await record(logFile, `500 ANSWER wanted=${wanted} persist failed`);
					send(res, 500, {
						ok: false,
						error: "answer mode not saved",
						mode: answerMode()
					});
					return;
				}
				if (wanted === "desktop") askBridge.delegateAll("api-answer-mode-desktop");
				await record(logFile, `200 ANSWER mode=${wanted}`);
				send(res, 200, {
					ok: true,
					mode: wanted
				});
				return;
			}
			if (path === "/api/pair/state" && method === "GET") {
				send(res, 200, pairing.snapshot());
				return;
			}
			if (path === "/api/pair/newcode" && method === "POST") {
				pairing.rotatePair(true);
				send(res, 200, pairing.snapshot());
				return;
			}
			if (path === "/api/pair/invite" && method === "POST") {
				const inv = pairing.buildRemoteInvitePayload(true);
				if (!inv.ok) {
					send(res, 409, { error: "当前没有可用的连接地址，请先开启局域网或配置公网地址" });
					return;
				}
				send(res, 200, inv);
				return;
			}
			if (path === "/api/pair/requests" && method === "GET") {
				send(res, 200, {
					ok: true,
					requests: pairing.listPendingRemoteRequests()
				});
				return;
			}
			if (path === "/api/pair/requests/decide" && method === "POST") {
				const body = await readJson(req);
				const id = typeof body.id === "string" ? body.id.trim() : "";
				if (id === "" || typeof body.approve !== "boolean") {
					send(res, 400, { error: "id 不能为空且 approve 必须为布尔值" });
					return;
				}
				const resDecide = pairing.decideRemoteRequest(id, body.approve);
				if (!resDecide.ok) {
					send(res, 404, { error: resDecide.error });
					return;
				}
				send(res, 200, {
					ok: true,
					status: resDecide.status,
					requests: pairing.listPendingRemoteRequests()
				});
				return;
			}
			if (path === "/api/pair/config" && method === "POST") {
				const body = await readJson(req);
				const current = pairPrefs();
				let publicUrl = current.publicUrl;
				if (body.publicUrl !== void 0) {
					if (typeof body.publicUrl !== "string") {
						send(res, 400, { error: "公网地址必须是字符串" });
						return;
					}
					const checked = validatePublicUrl(body.publicUrl);
					if (!checked.ok) {
						send(res, 400, { error: checked.error });
						return;
					}
					publicUrl = checked.url;
				}
				const nextPair = {
					allowLan: typeof body.allowLan === "boolean" ? body.allowLan : current.allowLan,
					allowRemote: typeof body.allowRemote === "boolean" ? body.allowRemote : current.allowRemote,
					publicUrl,
					cloudRelayEnabled: typeof body.cloudRelayEnabled === "boolean" ? body.cloudRelayEnabled : current.cloudRelayEnabled
				};
				const patch = { pair: nextPair };
				if (body.answerMode !== void 0) {
					if (body.answerMode !== "phone" && body.answerMode !== "desktop") {
						send(res, 400, { error: "回答模式只能是 phone 或 desktop" });
						return;
					}
					patch.answerMode = body.answerMode;
				}
				if (body.allowTerminal !== void 0) {
					if (typeof body.allowTerminal !== "boolean") {
						send(res, 400, { error: "allowTerminal 必须是布尔值" });
						return;
					}
					patch.allowTerminal = body.allowTerminal;
				}
				if (body.allowRemoteDesktop !== void 0) {
					if (typeof body.allowRemoteDesktop !== "boolean") {
						send(res, 400, { error: "allowRemoteDesktop 必须是布尔值" });
						return;
					}
					patch.allowRemoteDesktop = body.allowRemoteDesktop;
					if (!body.allowRemoteDesktop) remoteDesktopRoutes.stopWorker();
				}
				if (body.previewPorts !== void 0) {
					const checkedPorts = parsePreviewPorts(body.previewPorts);
					if (!checkedPorts.ok) {
						send(res, 400, { error: checkedPorts.error });
						return;
					}
					patch.previewPorts = checkedPorts.ports;
				}
				writeState(patch);
				cloudRelay.syncPolicy({
					allowRemote: nextPair.allowRemote,
					customPublicUrl: nextPair.publicUrl,
					cloudRelayEnabled: nextPair.cloudRelayEnabled
				});
				if (patch.answerMode === "desktop") askBridge.delegateAll("pair-config-desktop");
				await record(logFile, `200 PAIR config lan=${String(nextPair.allowLan)} remote=${String(nextPair.allowRemote)} relay=${String(nextPair.cloudRelayEnabled)}`);
				send(res, 200, pairing.snapshot());
				return;
			}
			if (path === "/api/attachments/sign" && method === "POST") {
				if (isFreeCloudRelayRequest(req)) {
					send(res, 200, {
						ok: true,
						items: [],
						blockedByFreeRelay: true
					});
					return;
				}
				const body = await readJson(req);
				const ids = Array.isArray(body.ids) ? body.ids : [];
				if (ids.length > 64) {
					send(res, 400, { error: "at most 64 ids per request" });
					return;
				}
				const exp = String(Math.floor(Date.now() / 1e3) + SIG_TTL_SEC);
				send(res, 200, {
					ok: true,
					items: ids.map((raw) => String(raw).toLowerCase()).filter((id) => /^[0-9a-f]{8,128}$/.test(id)).map((id) => ({
						id,
						e: exp,
						sig: sigOf("att", id, exp)
					}))
				});
				return;
			}
			if (path.startsWith("/api/attachments/") && method === "GET") {
				const digest = path.slice(17).toLowerCase();
				if (!/^[0-9a-f]{8,128}$/.test(digest)) {
					send(res, 400, { error: "bad attachment id" });
					return;
				}
				const file = join(dshHome(), "attachments", "v1", "objects", digest.slice(0, 2), digest);
				let body;
				try {
					body = readFileSync(file);
				} catch {
					send(res, 404, {
						error: "attachment not found",
						id: digest
					});
					return;
				}
				const asked = String(url.searchParams.get("m") ?? "");
				const type = asked === "image/jpeg" || asked === "image/webp" || asked === "image/gif" || asked === "image/png" ? asked : "image/png";
				res.writeHead(200, {
					"content-type": type,
					"content-length": String(body.length),
					"cache-control": "private, max-age=86400"
				});
				res.end(body);
				return;
			}
			if (await webConsoleRoutes.tryHandle(req, res, url, path, method)) return;
			if (await e2eeRoutes.tryHandle(req, res, url, path, method)) return;
			if (await backendRoutes.tryHandle(req, res, url, path, method)) return;
			if (await fsRoutes.tryHandle(req, res, url, path, method)) return;
			if (await gitRoutes.tryHandle(req, res, url, path, method)) return;
			if (await terminalRoutes.tryHandle(req, res, url, path, method)) return;
			if (await remoteDesktopRoutes.tryHandle(req, res, url, path, method)) return;
			if (await hostExtras.tryHandle(req, res, url, path, method)) return;
			if (await sessionRoutes.tryHandle(req, res, url, path, method)) return;
			send(res, 404, {
				error: "not found",
				path
			});
		} catch (error) {
			const status = typeof error?.status === "number" ? error.status : 500;
			const message = error instanceof Error ? error.message : String(error);
			await record(logFile, `${String(status)} ${method} ${path} ${message}`);
			if (!res.headersSent) send(res, status, { error: message });
			else res.destroy();
		} finally {
			const qp = [];
			url.searchParams.forEach((v, k) => {
				qp.push(`${k}=${k === "t" || k === "payload" || k === "sig" || k === "g" ? "***" : v}`);
			});
			const q = qp.length === 0 ? "" : `?${qp.join("&").slice(0, 40)}`;
			record(logFile, `${String(res.statusCode)} ${method} ${path}${q} ${String(Date.now() - started)}ms`);
		}
	};
	handleRef = handle;
	const panel = createPanel({
		pairState: () => pairing.snapshot(),
		pendingAsks: () => askBridge.listLive(),
		pendingPairRequests: () => pairing.listPendingRemoteRequests(),
		decidePairRequest: (id, approve) => {
			const r = pairing.decideRemoteRequest(id, approve);
			return r.ok ? { ok: true } : {
				ok: false,
				error: r.error
			};
		},
		takeoverAsk: (callId, switchToDesktop) => {
			if (switchToDesktop === true) {
				writeState({ answerMode: "desktop" });
				return {
					delegated: askBridge.delegateAll("panel-takeover-desktop"),
					pending: askBridge.listLive()
				};
			}
			if (callId !== void 0 && callId !== "") return {
				delegated: askBridge.delegateOne(callId, "panel-takeover") ? 1 : 0,
				pending: askBridge.listLive()
			};
			return {
				delegated: askBridge.delegateAll("panel-takeover-all"),
				pending: askBridge.listLive()
			};
		},
		rotatePair: () => {
			pairing.rotatePair(true);
		},
		writePrefs: (next) => {
			writeState({
				pair: {
					allowLan: next.allowLan,
					allowRemote: next.allowRemote,
					publicUrl: next.publicUrl,
					cloudRelayEnabled: next.cloudRelayEnabled
				},
				answerMode: next.answerMode,
				allowTerminal: next.allowTerminal,
				allowRemoteDesktop: next.allowRemoteDesktop,
				previewPorts: next.previewPorts
			});
			cloudRelay.syncPolicy({
				allowRemote: next.allowRemote,
				customPublicUrl: next.publicUrl,
				cloudRelayEnabled: next.cloudRelayEnabled
			});
			if (!next.allowRemoteDesktop) remoteDesktopRoutes.stopWorker();
			if (next.answerMode === "desktop") askBridge.delegateAll("panel-answer-mode-desktop");
		},
		revokeDevice: (deviceId, revoked) => e2eeRoutes.revokeDevice(deviceId, revoked),
		pairPayload: (base, code, alts) => pairPayload(base, code, alts),
		record: (line) => record(logFile, line),
		backendRegistry,
		pluginManager
	});
	try {
		ctx.inject(["connection"], (connCtx) => {
			const registry = connCtx?.connection?.fetch;
			if (registry === void 0 || typeof registry.register !== "function") {
				record(logFile, "panel routes skipped: connection.fetch unavailable");
				return;
			}
			for (const route of panel.routes) try {
				const dispose = registry.register(route);
				connCtx.effect(() => dispose, `dsh-mobile: panel ${String(route.path)}`);
			} catch (error) {
				record(logFile, `panel route ${String(route.path)} not registered: ${error instanceof Error ? error.message : String(error)}`);
			}
			record(logFile, "panel routes registered on connection.fetch");
		});
	} catch (error) {
		record(logFile, `panel registration failed: ${error instanceof Error ? error.message : String(error)}`);
	}
	const server = createServer((req, res) => {
		handle(req, res).catch(() => {
			try {
				if (!res.headersSent) send(res, 500, { error: "internal gateway error" });
				else res.destroy();
			} catch {}
		});
	});
	server.keepAliveTimeout = 65e3;
	server.headersTimeout = 7e4;
	server.requestTimeout = 0;
	server.on("upgrade", (req, socket, head) => {
		const prefs = pairPrefs();
		const local = isLocalRequest(req);
		if (local && !prefs.allowLan || !local && !prefs.allowRemote) {
			socket.write("HTTP/1.1 403 Forbidden\r\nConnection: close\r\n\r\n");
			socket.destroy();
			return;
		}
		if (!webConsoleRoutes.handleUpgrade(req, socket, head)) {
			socket.write("HTTP/1.1 404 Not Found\r\nConnection: close\r\n\r\n");
			socket.destroy();
		}
	});
	ctx.effect(function* () {
		server.on("error", (error) => {
			record(logFile, `listen failed on ${host}:${String(port)} ${error.code ?? ""} ${error.message}`);
		});
		server.listen(port, host, () => {
			const urls = lanAddresses().map((a) => `http://${hostPort(a, port)}/?t=<token>`);
			record(logFile, `listening on ${host}:${String(port)}; urls ${urls.join(" ")}`);
			process.stdout.write(`[dsh-mobile] listening on ${host}:${String(port)} token file ${statePath()}\n`);
			const initPrefs = pairPrefs();
			cloudRelay.syncPolicy({
				allowRemote: initPrefs.allowRemote,
				customPublicUrl: initPrefs.publicUrl,
				cloudRelayEnabled: initPrefs.cloudRelayEnabled
			});
		});
		yield () => {
			record(logFile, "disposing; releasing live asks, streams, terminals, e2ee, web-console, cloud-relay and listener");
			askBridge.delegateAll("plugin-dispose");
			cloudRelay.dispose();
			notifyMonitor?.dispose();
			bridgeBus.dispose();
			backendRoutes.disposeStreams();
			backendRegistry.dispose();
			sessionRoutes.disposeStreams();
			terminalRoutes.disposeTerminals();
			remoteDesktopRoutes.dispose();
			webConsoleRoutes.dispose();
			e2eeRoutes.dispose();
			server.close();
			server.closeAllConnections?.();
		};
	}, "mobile listener");
}
//#endregion
export { apply, internals, name };

//# sourceMappingURL=index.js.map