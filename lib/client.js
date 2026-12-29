window.__ModuleLoader__.load({
	id: "dsh-mobile-connect",
	factory: (require) => {
		var module = { exports: {} };
		var exports = module.exports;
		Object.defineProperty(exports, Symbol.toStringTag, { value: "Module" });
		let react = require("react");
		let react_jsx_runtime = require("react/jsx-runtime");
		//#region src/client/MobileSection.tsx
		/**
		* Agent Mobile 桌面设置面板：
		* 简洁优雅的分层设计——首屏聚焦扫码连接，下方精炼呈现连接方式、已连接设备与使用偏好，
		* 本机地址、预览端口、安全指纹等技术细节统一收纳至可折叠「高级设置」。
		* @module agent-mobile-gateway/client/MobileSection
		*/
		/** 适配深浅双色的宿主题变量，强调色对齐 #2F6BFF。 */
		const C = {
			card: "var(--dsw-alias-surface-card, var(--dsw-alias-bg-layer-3, rgba(127,127,127,0.07)))",
			cardSoft: "var(--dsw-alias-bg-layer-2, var(--dsw-alias-bg-layer-1, rgba(127,127,127,0.06)))",
			border: "var(--dsw-alias-border-l2, rgba(127,127,127,0.18))",
			divider: "var(--dsw-alias-border-l1, rgba(127,127,127,0.12))",
			fg: "var(--dsw-alias-label-primary, currentColor)",
			fgDim: "var(--dsw-alias-label-secondary, rgba(127,127,127,0.84))",
			fgFaint: "var(--dsw-alias-label-tertiary, rgba(127,127,127,0.64))",
			accent: "var(--dsw-alias-state-business-primary, #2F6BFF)",
			accentSoft: "rgba(47,107,255,0.12)",
			accentBorder: "rgba(47,107,255,0.28)",
			onAccent: "var(--dsw-alias-label-on-color, #FFFFFF)",
			ok: "var(--dsw-alias-state-success-primary, #10A366)",
			okBg: "rgba(16,163,102,0.12)",
			bad: "var(--dsw-alias-state-error-primary, #DC3545)",
			badBg: "rgba(220,53,69,0.10)",
			qrPlate: "#FFFFFF",
			mono: "ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace"
		};
		const ROUTE$1 = "/api/dsh-mobile/panel";
		async function extractHttpError(res) {
			const text = await res.text();
			if (text.length > 0) {
				try {
					const parsed = JSON.parse(text);
					if (parsed !== null && typeof parsed === "object" && !Array.isArray(parsed)) {
						const msg = parsed.error;
						if (typeof msg === "string" && msg.trim().length > 0) return new Error(msg.trim());
					}
				} catch {}
				return new Error(text.slice(0, 200));
			}
			return /* @__PURE__ */ new Error(`HTTP ${String(res.status)}`);
		}
		async function getJson(path) {
			const res = await fetch(path, {
				credentials: "same-origin",
				cache: "no-store"
			});
			if (!res.ok) throw await extractHttpError(res);
			return await res.json();
		}
		async function postJson(path, body) {
			const res = await fetch(path, {
				method: "POST",
				credentials: "same-origin",
				cache: "no-store",
				headers: { "content-type": "application/json; charset=utf-8" },
				body: JSON.stringify(body)
			});
			if (!res.ok) throw await extractHttpError(res);
			return await res.json();
		}
		function formatMb(bytes) {
			if (!Number.isFinite(bytes) || bytes <= 0) return "0 MB";
			const mb = bytes / (1024 * 1024);
			return mb >= 10 ? `${mb.toFixed(1)} MB` : `${mb.toFixed(2)} MB`;
		}
		function validatePublicUrlInput(raw) {
			const trimmed = raw.trim();
			if (trimmed === "") return {
				ok: true,
				url: ""
			};
			if (/\s/.test(trimmed)) return {
				ok: false,
				error: "外网地址不能包含空格"
			};
			if (!/^https?:\/\//i.test(trimmed)) return {
				ok: false,
				error: "外网地址需以 https:// 或 http:// 开头"
			};
			try {
				const u = new URL(trimmed);
				if (u.protocol !== "http:" && u.protocol !== "https:" || !u.hostname) return {
					ok: false,
					error: "外网地址格式不正确，请填写完整网址"
				};
				const cleanPath = u.pathname === "/" ? "" : u.pathname.replace(/\/+$/, "");
				return {
					ok: true,
					url: `${u.origin}${cleanPath}`
				};
			} catch {
				return {
					ok: false,
					error: "外网地址格式不正确，请填写完整网址"
				};
			}
		}
		function parsePortsInput(raw) {
			const parts = raw.split(/[,，\s]+/).map((s) => s.trim()).filter((s) => s.length > 0);
			const seen = /* @__PURE__ */ new Set();
			const ports = [];
			for (const part of parts) {
				if (!/^\d+$/.test(part)) return {
					ok: false,
					error: `端口号「${part}」不合法，请填写 1 到 65535 之间的数字`
				};
				const n = Number.parseInt(part, 10);
				if (!Number.isInteger(n) || n < 1 || n > 65535) return {
					ok: false,
					error: `端口号 ${String(n)} 超出范围（1-65535）`
				};
				if (!seen.has(n)) {
					seen.add(n);
					ports.push(n);
				}
				if (ports.length > 64) return {
					ok: false,
					error: "最多支持配置 64 个预览端口"
				};
			}
			return {
				ok: true,
				ports
			};
		}
		function Card(props) {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
				style: {
					border: `1px solid ${props.accent ? C.accentBorder : C.border}`,
					background: C.card,
					borderRadius: 16,
					padding: props.padding ?? "16px 18px",
					minWidth: 0
				},
				children: props.children
			});
		}
		function Hairline() {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", { style: {
				height: 1,
				background: C.divider,
				margin: "10px 0"
			} });
		}
		function SectionTitle(props) {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				style: {
					display: "flex",
					alignItems: "center",
					justifyContent: "space-between",
					gap: 10,
					marginBottom: 10,
					minWidth: 0
				},
				children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
					style: {
						fontSize: 13.5,
						fontWeight: 600,
						color: C.fg,
						letterSpacing: "0.01em"
					},
					children: props.title
				}), props.right]
			});
		}
		function StatusBadge(props) {
			const color = props.tone === "ok" ? C.ok : props.tone === "bad" ? C.bad : props.tone === "accent" ? C.accent : C.fgFaint;
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("span", {
				style: {
					display: "inline-flex",
					alignItems: "center",
					gap: 6,
					fontSize: 12,
					fontWeight: 500,
					color,
					background: props.tone === "ok" ? C.okBg : props.tone === "bad" ? C.badBg : props.tone === "accent" ? C.accentSoft : "rgba(127,127,127,0.12)",
					borderRadius: 999,
					padding: "4px 10px",
					flexShrink: 0,
					whiteSpace: "nowrap"
				},
				children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", { style: {
					width: 6,
					height: 6,
					borderRadius: 3,
					background: color,
					flexShrink: 0
				} }), props.text]
			});
		}
		function QuietDot(props) {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("span", {
				style: {
					display: "inline-flex",
					alignItems: "center",
					gap: 5,
					fontSize: 12,
					color: C.fgDim,
					whiteSpace: "nowrap"
				},
				children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", { style: {
					width: 6,
					height: 6,
					borderRadius: 3,
					background: props.color,
					flexShrink: 0
				} }), props.text]
			});
		}
		function Toggle(props) {
			const width = 40;
			const height = 22;
			const disabled = props.disabled === true;
			return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
				type: "button",
				role: "switch",
				"aria-checked": props.on,
				disabled,
				onClick: () => {
					if (!disabled) props.onChange(!props.on);
				},
				style: {
					width,
					height,
					borderRadius: height / 2,
					border: "none",
					padding: 0,
					fontFamily: "inherit",
					cursor: disabled ? "default" : "pointer",
					opacity: disabled ? .5 : 1,
					background: props.on ? C.accent : "rgba(127,127,127,0.32)",
					position: "relative",
					transition: "background .18s ease",
					flexShrink: 0
				},
				children: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", { style: {
					position: "absolute",
					top: 2.5,
					left: props.on ? 20.5 : 2.5,
					width: height - 5,
					height: height - 5,
					borderRadius: "50%",
					background: C.onAccent,
					boxShadow: "0 1px 2px rgba(0,0,0,0.22)",
					transition: "left .18s cubic-bezier(.34,1.4,.64,1)"
				} })
			});
		}
		function Btn(props) {
			const primary = props.primary === true;
			const ghost = props.ghost === true;
			const disabled = props.disabled === true;
			return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
				type: "button",
				disabled,
				onClick: props.onClick,
				style: {
					border: primary ? "none" : ghost ? "none" : `1px solid ${C.border}`,
					background: primary ? C.accent : ghost ? "transparent" : C.cardSoft,
					color: primary ? C.onAccent : ghost ? C.fgDim : C.fg,
					borderRadius: 10,
					padding: ghost ? "6px 10px" : "7px 14px",
					fontSize: 12.5,
					fontWeight: primary ? 500 : 400,
					fontFamily: "inherit",
					lineHeight: 1.4,
					cursor: disabled ? "default" : "pointer",
					opacity: disabled ? .5 : 1,
					flexShrink: 0,
					whiteSpace: "nowrap"
				},
				children: props.text
			});
		}
		function SettingRow(props) {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				style: {
					display: "flex",
					alignItems: "center",
					justifyContent: "space-between",
					gap: 14,
					padding: "2px 0",
					minWidth: 0
				},
				children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
					style: { minWidth: 0 },
					children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							fontSize: 13.5,
							fontWeight: 500,
							color: C.fg
						},
						children: props.title
					}), props.desc ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							fontSize: 12,
							color: C.fgFaint,
							marginTop: 2,
							lineHeight: 1.45
						},
						children: props.desc
					}) : null]
				}), props.right]
			});
		}
		function InfoItem(props) {
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				style: {
					display: "flex",
					alignItems: "center",
					justifyContent: "space-between",
					gap: 12,
					padding: "5px 0",
					fontSize: 12,
					minWidth: 0
				},
				children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
					style: {
						color: C.fgFaint,
						flexShrink: 0
					},
					children: props.label
				}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
					style: {
						color: C.fgDim,
						fontFamily: C.mono,
						overflowWrap: "anywhere",
						textAlign: "right"
					},
					children: props.value
				})]
			});
		}
		function countdown(secondsLeft) {
			const safe = Math.max(0, secondsLeft);
			const mm = Math.floor(safe / 60);
			const ss = safe % 60;
			return `${String(mm).padStart(2, "0")}:${String(ss).padStart(2, "0")}`;
		}
		function formatFriendlySeen(ts, now) {
			if (!Number.isFinite(ts) || ts <= 0) return "刚刚";
			const diffSec = Math.max(0, Math.floor((now - ts) / 1e3));
			if (diffSec < 60) return "刚刚";
			if (diffSec < 3600) return `${String(Math.floor(diffSec / 60))} 分钟前`;
			const d = new Date(ts);
			const cur = new Date(now);
			const pad = (n) => String(n).padStart(2, "0");
			const hm = `${pad(d.getHours())}:${pad(d.getMinutes())}`;
			if (d.getFullYear() === cur.getFullYear() && d.getMonth() === cur.getMonth() && d.getDate() === cur.getDate()) return `今天 ${hm}`;
			return `${pad(d.getMonth() + 1)}-${pad(d.getDate())} ${hm}`;
		}
		/** 局域网地址排序：IPv4 优先展示，IPv6 放后。 */
		function sortLanAddresses(list) {
			const ipv4 = [];
			const ipv6 = [];
			for (const addr of list) if (addr.includes("[")) ipv6.push(addr);
			else ipv4.push(addr);
			return [...ipv4, ...ipv6];
		}
		function MobileSection() {
			const [state, setState] = (0, react.useState)(null);
			const [error, setError] = (0, react.useState)("");
			const [busy, setBusy] = (0, react.useState)("");
			const [draftUrl, setDraftUrl] = (0, react.useState)("");
			const [urlDirty, setUrlDirty] = (0, react.useState)(false);
			const urlDirtyRef = (0, react.useRef)(false);
			const [draftPorts, setDraftPorts] = (0, react.useState)("");
			const [portsDirty, setPortsDirty] = (0, react.useState)(false);
			const portsDirtyRef = (0, react.useRef)(false);
			const [qrFailed, setQrFailed] = (0, react.useState)(false);
			const [copied, setCopied] = (0, react.useState)("");
			const [now, setNow] = (0, react.useState)(Date.now());
			const [showAdvanced, setShowAdvanced] = (0, react.useState)(false);
			const [backends, setBackends] = (0, react.useState)([]);
			const [templates, setTemplates] = (0, react.useState)([]);
			const [showAddCustom, setShowAddCustom] = (0, react.useState)(false);
			const [customId, setCustomId] = (0, react.useState)("");
			const [customLabel, setCustomLabel] = (0, react.useState)("");
			const [customCmd, setCustomCmd] = (0, react.useState)("");
			const [customArgs, setCustomArgs] = (0, react.useState)("acp");
			const [customAutoApprove, setCustomAutoApprove] = (0, react.useState)(false);
			const [customTplId, setCustomTplId] = (0, react.useState)("");
			const [updateInfo, setUpdateInfo] = (0, react.useState)(null);
			const [updateChannel, setUpdateChannel] = (0, react.useState)("stable");
			const [updateErr, setUpdateErr] = (0, react.useState)("");
			const updateCardRef = (0, react.useRef)(null);
			const refreshedExpiredCodeRef = (0, react.useRef)("");
			const copyTimerRef = (0, react.useRef)(null);
			const syncDraftsFromState = (0, react.useCallback)((next) => {
				if (!urlDirtyRef.current) setDraftUrl(next.publicUrl ?? "");
				if (!portsDirtyRef.current) {
					const list = Array.isArray(next.previewPorts) ? next.previewPorts : [];
					setDraftPorts(list.join(", "));
				}
			}, []);
			const loadBackends = (0, react.useCallback)(async (refresh = false) => {
				try {
					const res = await fetch(refresh ? `${ROUTE$1}/backends?refresh=1` : `${ROUTE$1}/backends`, {
						credentials: "same-origin",
						cache: "no-store"
					});
					if (!res.ok) return;
					const data = await res.json();
					if (Array.isArray(data.backends)) setBackends(data.backends);
					if (Array.isArray(data.templates)) setTemplates(data.templates);
				} catch {}
			}, []);
			const loadSelfUpdate = (0, react.useCallback)(async (force = false, channelOverride, silent = false) => {
				if (!silent) {
					setBusy("self-update-check");
					setUpdateErr("");
				}
				try {
					const qs = new URLSearchParams();
					if (force) qs.set("force", "1");
					if (channelOverride) qs.set("channel", channelOverride);
					const q = qs.toString();
					const res = await fetch(`${ROUTE$1}/self-update${q ? `?${q}` : ""}`, {
						credentials: "same-origin",
						cache: "no-store"
					});
					if (!res.ok) throw await extractHttpError(res);
					const data = await res.json();
					setUpdateInfo(data);
					if (!channelOverride && (data.channel === "stable" || data.channel === "dev")) setUpdateChannel(data.channel);
					if (!silent && data.error) setUpdateErr(data.error);
					else if (!data.error) setUpdateErr("");
				} catch (reason) {
					if (!silent) setUpdateErr(reason instanceof Error ? reason.message : String(reason));
				} finally {
					if (!silent) setBusy("");
				}
			}, []);
			const runSelfUpdate = (0, react.useCallback)(async () => {
				setBusy("self-update-run");
				setUpdateErr("");
				try {
					const res = await fetch(`${ROUTE$1}/self-update/run`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({ channel: updateChannel })
					});
					const data = await res.json().catch(() => null);
					if (data && typeof data.currentVersion === "string") setUpdateInfo(data);
					if (!res.ok || !data?.ok) {
						setUpdateErr(data?.error || `更新失败（HTTP ${String(res.status)}）`);
						return;
					}
					setUpdateErr("");
				} catch (reason) {
					setUpdateErr(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, [updateChannel]);
			const load = (0, react.useCallback)(async (clearErr = false) => {
				try {
					const next = await getJson(`${ROUTE$1}/state`);
					setState(next);
					if (clearErr) setError("");
					syncDraftsFromState(next);
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				}
			}, [syncDraftsFromState]);
			(0, react.useEffect)(() => {
				load(true);
				loadBackends(false);
				loadSelfUpdate(false, void 0, true);
				const poll = setInterval(() => {
					if (typeof document !== "undefined" && document.visibilityState === "hidden") return;
					load(false);
				}, 5e3);
				const clock = setInterval(() => {
					setNow(Date.now());
				}, 1e3);
				return () => {
					clearInterval(poll);
					clearInterval(clock);
					if (copyTimerRef.current !== null) {
						clearTimeout(copyTimerRef.current);
						copyTimerRef.current = null;
					}
				};
			}, [
				load,
				loadBackends,
				loadSelfUpdate
			]);
			const callBackendPost = (0, react.useCallback)(async (busyKey, subPath, body, onDone) => {
				setBusy(busyKey);
				try {
					const res = await fetch(`${ROUTE$1}${subPath}`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify(body)
					});
					if (!res.ok) throw await extractHttpError(res);
					const data = await res.json();
					if (Array.isArray(data.backends)) setBackends(data.backends);
					if (Array.isArray(data.templates)) setTemplates(data.templates);
					setError("");
					onDone?.();
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, []);
			const applyTemplateDraft = (0, react.useCallback)((tpl) => {
				setShowAddCustom(true);
				if (!tpl) {
					setCustomTplId("");
					setCustomId("");
					setCustomLabel("");
					setCustomCmd("");
					setCustomArgs("acp");
					setCustomAutoApprove(false);
					return;
				}
				setCustomTplId(tpl.id);
				setCustomId(tpl.id);
				setCustomLabel(tpl.label);
				setCustomCmd(tpl.command);
				setCustomArgs(tpl.args.join(" "));
				setCustomAutoApprove(tpl.autoApprove);
			}, []);
			const submitCustomBackend = (0, react.useCallback)(async () => {
				await callBackendPost("custom-save", "/backends/custom", {
					id: customId,
					label: customLabel,
					command: customCmd,
					argsText: customArgs,
					autoApprove: customAutoApprove,
					templateId: customTplId || void 0
				}, () => {
					setShowAddCustom(false);
					setCustomId("");
					setCustomLabel("");
					setCustomCmd("");
					setCustomArgs("acp");
					setCustomAutoApprove(false);
					setCustomTplId("");
				});
			}, [
				callBackendPost,
				customId,
				customLabel,
				customCmd,
				customArgs,
				customAutoApprove,
				customTplId
			]);
			const patch = (0, react.useCallback)(async (key, body, onSuccess) => {
				setBusy(key);
				try {
					const next = await postJson(`${ROUTE$1}/config`, body);
					setState(next);
					setError("");
					onSuccess?.(next);
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, []);
			const savePublicUrl = (0, react.useCallback)(async () => {
				const checked = validatePublicUrlInput(draftUrl);
				if (!checked.ok) {
					setError(checked.error);
					return;
				}
				await patch("url", { publicUrl: checked.url }, (next) => {
					urlDirtyRef.current = false;
					setUrlDirty(false);
					setDraftUrl(next.publicUrl ?? "");
				});
			}, [draftUrl, patch]);
			const savePreviewPorts = (0, react.useCallback)(async () => {
				const checked = parsePortsInput(draftPorts);
				if (!checked.ok) {
					setError(checked.error);
					return;
				}
				await patch("ports", { previewPorts: checked.ports }, (next) => {
					portsDirtyRef.current = false;
					setPortsDirty(false);
					const list = Array.isArray(next.previewPorts) ? next.previewPorts : [];
					setDraftPorts(list.join(", "));
				});
			}, [draftPorts, patch]);
			const rotate = (0, react.useCallback)(async () => {
				setBusy("code");
				try {
					const next = await postJson(`${ROUTE$1}/newcode`, {});
					setState(next);
					setQrFailed(false);
					setError("");
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, []);
			const toggleDeviceRevoke = (0, react.useCallback)(async (deviceId, revoked) => {
				setBusy(`dev:${deviceId}`);
				try {
					const next = await postJson(`${ROUTE$1}/devices/revoke`, {
						deviceId,
						revoked
					});
					setState(next);
					setError("");
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, []);
			const takeoverOnDesktop = (0, react.useCallback)(async () => {
				setBusy("takeover");
				try {
					const res = await fetch(`${ROUTE$1}/asks/takeover`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({})
					});
					if (!res.ok) throw await extractHttpError(res);
					const payload = await res.json();
					if (payload.state) setState(payload.state);
					else await load(false);
					setError("");
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, [load]);
			const decidePairRequest = (0, react.useCallback)(async (id, approve) => {
				setBusy(`pair:${id}`);
				try {
					const res = await fetch(`${ROUTE$1}/pair-requests/decide`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({
							id,
							approve
						})
					});
					if (!res.ok) throw await extractHttpError(res);
					const payload = await res.json();
					if (payload.state) setState(payload.state);
					else await load(false);
					setError("");
				} catch (reason) {
					setError(reason instanceof Error ? reason.message : String(reason));
				} finally {
					setBusy("");
				}
			}, [load]);
			const copy = (0, react.useCallback)(async (text, label) => {
				try {
					await navigator.clipboard.writeText(text);
					setCopied(label);
					if (copyTimerRef.current !== null) clearTimeout(copyTimerRef.current);
					copyTimerRef.current = setTimeout(() => {
						setCopied("");
					}, 1800);
				} catch {
					setCopied("");
				}
			}, []);
			const online = state?.phoneOnline === true;
			const secondsLeft = state === null ? 0 : Math.floor((state.expiresAt - now) / 1e3);
			const qrSrc = state === null || state.payload.length === 0 ? "" : `${ROUTE$1}/qr.svg?payload=${encodeURIComponent(state.payload)}`;
			(0, react.useEffect)(() => {
				setQrFailed(false);
			}, [qrSrc]);
			(0, react.useEffect)(() => {
				if (state === null) return;
				if (secondsLeft <= 0 && refreshedExpiredCodeRef.current !== state.code) {
					refreshedExpiredCodeRef.current = state.code;
					load(false);
				}
			}, [
				state,
				secondsLeft,
				load
			]);
			const currentAnswerMode = state?.answerMode === "desktop" ? "desktop" : "phone";
			const connectToken = state?.remotePayload && state.remotePayload.length > 0 ? state.remotePayload : state?.payload ?? "";
			const hasLanReady = state !== null && state.allowLan && state.lan.length > 0;
			const hasCustomWan = state !== null && state.allowRemote && state.publicUrl.trim().length > 0;
			const cloudRelay = state?.cloudRelay ?? null;
			const hasFreeRelayActive = state !== null && state.allowRemote && !hasCustomWan && cloudRelay?.enabled === true;
			const hasWanReady = hasCustomWan || hasFreeRelayActive && cloudRelay?.connected === true;
			const devices = Array.isArray(state?.devices) ? state.devices : [];
			const activeDeviceCount = devices.filter((d) => d.revoked !== true).length;
			const sortedLan = state !== null && Array.isArray(state.lan) ? sortLanAddresses(state.lan) : [];
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				style: {
					display: "flex",
					flexDirection: "column",
					gap: 14,
					minWidth: 0
				},
				children: [
					Array.isArray(state?.pendingPairRequests) && state.pendingPairRequests.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, {
						accent: true,
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, { title: `有 ${String(state.pendingPairRequests.length)} 台新手机请求连接` }), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
							style: {
								display: "flex",
								flexDirection: "column",
								gap: 10
							},
							children: state.pendingPairRequests.map((req) => /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									alignItems: "center",
									justifyContent: "space-between",
									gap: 12,
									flexWrap: "wrap",
									padding: "10px 12px",
									borderRadius: 12,
									background: C.cardSoft
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										alignItems: "center",
										gap: 12,
										minWidth: 0
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
										style: {
											fontFamily: C.mono,
											fontSize: 18,
											fontWeight: 700,
											letterSpacing: 3,
											color: C.accent,
											background: C.accentSoft,
											borderRadius: 10,
											padding: "4px 10px"
										},
										children: req.verifyCode
									}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: { minWidth: 0 },
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
											style: {
												fontSize: 13,
												fontWeight: 600,
												color: C.fg,
												overflowWrap: "anywhere"
											},
											children: req.deviceName
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												fontSize: 11.5,
												color: C.fgFaint
											},
											children: ["请核对手机上的 4 位数字 · 剩余 ", countdown(Math.floor((req.expiresAt - now) / 1e3))]
										})]
									})]
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										gap: 8
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
										text: "拒绝",
										disabled: busy === `pair:${req.id}`,
										onClick: () => {
											decidePairRequest(req.id, false);
										}
									}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
										text: busy === `pair:${req.id}` ? "处理中..." : "批准连接",
										primary: true,
										disabled: busy === `pair:${req.id}`,
										onClick: () => {
											decidePairRequest(req.id, true);
										}
									})]
								})]
							}, req.id))
						})]
					}) : null,
					Array.isArray(state?.pendingAsks) && state.pendingAsks.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Card, {
						accent: true,
						children: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: `有 ${String(state.pendingAsks.length)} 组提问正等待手机回答`,
							desc: state.pendingAsks[0]?.firstPrompt || state.pendingAsks[0]?.firstHeader || "可随时切回电脑直接作答",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
								text: busy === "takeover" ? "切换中..." : "在电脑上回答",
								primary: true,
								disabled: busy === "takeover",
								onClick: () => {
									takeoverOnDesktop();
								}
							})
						})
					}) : null,
					error.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
						role: "alert",
						style: {
							display: "flex",
							alignItems: "center",
							justifyContent: "space-between",
							gap: 10,
							border: `1px solid ${C.bad}`,
							background: C.badBg,
							color: C.bad,
							borderRadius: 12,
							padding: "9px 12px",
							fontSize: 12.5,
							lineHeight: 1.45,
							minWidth: 0,
							overflowWrap: "anywhere"
						},
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
							style: {
								minWidth: 0,
								overflowWrap: "anywhere"
							},
							children: error
						}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							onClick: () => {
								setError("");
							},
							style: {
								border: "none",
								background: "transparent",
								color: C.bad,
								fontSize: 15,
								fontFamily: "inherit",
								padding: "0 4px",
								cursor: "pointer",
								flexShrink: 0
							},
							"aria-label": "关闭提示",
							children: "×"
						})]
					}) : null,
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, {
						padding: "18px 20px",
						children: [
							/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									alignItems: "center",
									justifyContent: "space-between",
									gap: 12,
									flexWrap: "wrap"
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										alignItems: "center",
										gap: 11,
										minWidth: 0
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("svg", {
										viewBox: "0 0 64 64",
										width: "34",
										height: "34",
										fill: "none",
										"aria-hidden": "true",
										style: {
											flexShrink: 0,
											display: "block",
											borderRadius: 9
										},
										children: [
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("defs", { children: /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("radialGradient", {
												id: "amGatewayIconBg",
												cx: "50%",
												cy: "28%",
												r: "72%",
												children: [
													/* @__PURE__ */ (0, react_jsx_runtime.jsx)("stop", {
														offset: "0%",
														stopColor: "#2A2E39"
													}),
													/* @__PURE__ */ (0, react_jsx_runtime.jsx)("stop", {
														offset: "55%",
														stopColor: "#151821"
													}),
													/* @__PURE__ */ (0, react_jsx_runtime.jsx)("stop", {
														offset: "100%",
														stopColor: "#0B0C10"
													})
												]
											}) }),
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("rect", {
												x: "1",
												y: "1",
												width: "62",
												height: "62",
												rx: "16",
												fill: "url(#amGatewayIconBg)",
												stroke: "#FFFFFF",
												strokeOpacity: "0.16",
												strokeWidth: "1.4"
											}),
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("path", {
												d: "M12.5 22.5 L20.5 30 L12.5 37.5",
												stroke: "#FFFFFF",
												strokeWidth: "5.2",
												strokeLinecap: "round",
												strokeLinejoin: "round"
											}),
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("path", {
												d: "M26 40 H38",
												stroke: "#FFFFFF",
												strokeWidth: "5.2",
												strokeLinecap: "round"
											}),
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("path", {
												d: "M51.5 22.5 L43.5 30 L51.5 37.5",
												stroke: "#FFFFFF",
												strokeWidth: "5.2",
												strokeLinecap: "round",
												strokeLinejoin: "round"
											})
										]
									}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: { minWidth: 0 },
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
											style: {
												fontSize: 15,
												fontWeight: 600,
												color: C.fg,
												lineHeight: 1.25
											},
											children: "Agent Mobile"
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												fontSize: 12,
												color: C.fgFaint,
												marginTop: 2,
												overflowWrap: "anywhere"
											},
											children: [state?.host ?? "本机电脑", state?.version ? ` · v${state.version}` : ""]
										})]
									})]
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "inline-flex",
										alignItems: "center",
										gap: 8,
										flexWrap: "wrap"
									},
									children: [updateInfo?.restartRequired ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
										text: "已更新 · 请重启",
										tone: "ok"
									}) : updateInfo?.hasUpdate && updateInfo.latestVersion ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
										type: "button",
										onClick: () => {
											updateCardRef.current?.scrollIntoView({
												behavior: "smooth",
												block: "center"
											});
										},
										style: {
											border: "none",
											background: "transparent",
											padding: 0,
											cursor: "pointer",
											fontFamily: "inherit"
										},
										children: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
											text: `有新版本 v${updateInfo.latestVersion}`,
											tone: "accent"
										})
									}) : null, /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
										text: online ? "手机在线" : "等待连接",
										tone: online ? "ok" : "idle"
									})]
								})]
							}),
							/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}),
							/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									alignItems: "center",
									gap: 22,
									flexWrap: "wrap",
									paddingTop: 4,
									minWidth: 0
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
									style: {
										width: 176,
										height: 176,
										borderRadius: 14,
										background: qrSrc.length > 0 && !qrFailed ? C.qrPlate : C.cardSoft,
										border: `1px solid ${C.border}`,
										display: "flex",
										alignItems: "center",
										justifyContent: "center",
										padding: 10,
										boxSizing: "border-box",
										flexShrink: 0,
										boxShadow: qrSrc.length > 0 && !qrFailed ? "0 2px 10px rgba(0,0,0,0.08)" : "none"
									},
									children: qrSrc.length > 0 && !qrFailed ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("img", {
										alt: "Agent Mobile 连接二维码",
										src: qrSrc,
										width: 156,
										height: 156,
										onError: () => {
											setQrFailed(true);
										},
										style: {
											display: "block",
											width: 156,
											height: 156
										}
									}) : /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
										style: {
											fontSize: 12,
											color: C.fgFaint,
											textAlign: "center",
											lineHeight: 1.5,
											padding: 6
										},
										children: qrSrc.length === 0 ? "请先开启下方任意一种连接方式" : "二维码暂不可用，可点击右侧复制连接码"
									})
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										flex: "1 1 220px",
										minWidth: 0,
										display: "flex",
										flexDirection: "column",
										gap: 12
									},
									children: [
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", { children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
											style: {
												fontSize: 15,
												fontWeight: 600,
												color: C.fg
											},
											children: "用手机 App 扫一扫连接"
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
											style: {
												fontSize: 12.5,
												color: C.fgDim,
												marginTop: 4,
												lineHeight: 1.55
											},
											children: "同 Wi-Fi 或外出用流量均可自动连回电脑，全程端到端加密。"
										})] }),
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												alignItems: "center",
												gap: 14,
												flexWrap: "wrap"
											},
											children: [
												hasLanReady ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(QuietDot, {
													text: "局域网已就绪",
													color: C.ok
												}) : null,
												hasCustomWan ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(QuietDot, {
													text: "自建外网已就绪",
													color: C.accent
												}) : null,
												hasFreeRelayActive ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(QuietDot, {
													text: cloudRelay?.connected ? "免费云通道已就绪（纯文本）" : "免费云通道连接中",
													color: cloudRelay?.connected ? C.accent : C.fgFaint
												}) : null,
												!hasLanReady && !hasWanReady && !hasFreeRelayActive ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(QuietDot, {
													text: "未开启连接通道",
													color: C.bad
												}) : null
											]
										}),
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												alignItems: "center",
												gap: 8,
												flexWrap: "wrap",
												paddingTop: 2
											},
											children: [
												/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: copied === "invite" ? "已复制连接码" : "复制连接码",
													primary: true,
													disabled: connectToken.length === 0,
													onClick: () => {
														if (connectToken.length > 0) copy(connectToken, "invite");
													}
												}),
												/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: busy === "code" ? "刷新中..." : "刷新",
													disabled: busy === "code",
													onClick: () => {
														rotate();
													}
												}),
												/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
													style: {
														fontSize: 12,
														color: secondsLeft > 60 ? C.fgFaint : C.bad,
														fontFamily: C.mono,
														marginLeft: 2
													},
													children: countdown(secondsLeft)
												})
											]
										})
									]
								})]
							})
						]
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, { children: [
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, { title: "连接方式" }),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: "局域网直连",
							desc: "手机与电脑在同一 Wi-Fi 下高速直连",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
								on: state?.allowLan === true,
								disabled: busy === "lan",
								onChange: (next) => {
									patch("lan", { allowLan: next });
								}
							})
						}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: "外网访问",
							desc: "外出使用流量时通过公网地址连回电脑",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
								on: state?.allowRemote === true,
								disabled: busy === "remote",
								onChange: (next) => {
									patch("remote", { allowRemote: next });
								}
							})
						}),
						state !== null && state.allowRemote ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
							style: {
								marginTop: 12,
								display: "flex",
								flexDirection: "column",
								gap: 10,
								minWidth: 0
							},
							children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									padding: "10px 12px",
									borderRadius: 12,
									background: C.cardSoft,
									border: `1px solid ${hasFreeRelayActive && cloudRelay?.connected ? C.accentBorder : C.divider}`,
									display: "flex",
									flexDirection: "column",
									gap: 8
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
									title: "官方免费云通道（免配置 · 纯文本）",
									desc: hasCustomWan ? "已配置下方自建外网地址（支持发图与无限流量），免费云通道已自动暂停" : "无需域名或自建隧道，出门即可端到端加密纯文本对话；默认 15 MB/天、150 MB/月，不支持发图",
									right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
										on: state.cloudRelayEnabled !== false,
										disabled: busy === "cloud-relay" || hasCustomWan,
										onChange: (next) => {
											patch("cloud-relay", { cloudRelayEnabled: next });
										}
									})
								}), hasFreeRelayActive ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										alignItems: "center",
										justifyContent: "space-between",
										gap: 10,
										flexWrap: "wrap",
										fontSize: 12,
										color: C.fgDim
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(QuietDot, {
										text: cloudRelay?.connected ? "已连通官方中继 · 端到端加密盲转发" : cloudRelay?.lastError || "正在连接官方中继...",
										color: cloudRelay?.connected ? C.ok : cloudRelay?.lastError ? C.bad : C.fgFaint
									}), cloudRelay?.quota ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("span", {
										style: {
											fontFamily: C.mono,
											fontSize: 11.5,
											color: C.fgFaint
										},
										children: [
											"今日 ",
											formatMb(cloudRelay.quota.dailyUsedBytes),
											" / ",
											formatMb(cloudRelay.quota.dailyLimitBytes),
											" · ",
											"本月 ",
											formatMb(cloudRelay.quota.monthlyUsedBytes),
											" / ",
											formatMb(cloudRelay.quota.monthlyLimitBytes)
										]
									}) : null]
								}) : null]
							}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									gap: 8,
									minWidth: 0
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
									value: draftUrl,
									placeholder: "可选：填写自建外网地址（支持发图与无限流量，如 https://your-domain.com）",
									onChange: (event) => {
										urlDirtyRef.current = true;
										setUrlDirty(true);
										setDraftUrl(event.target.value);
									},
									onKeyDown: (event) => {
										if (event.key === "Enter" && !event.nativeEvent.isComposing) {
											event.preventDefault();
											savePublicUrl();
										}
									},
									style: {
										flex: 1,
										minWidth: 0,
										border: `1px solid ${urlDirty ? C.accentBorder : C.border}`,
										borderRadius: 10,
										background: C.cardSoft,
										color: C.fg,
										padding: "7px 11px",
										fontSize: 12.5,
										fontFamily: "inherit"
									}
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
									text: busy === "url" ? "保存中" : "保存",
									primary: urlDirty,
									disabled: busy === "url",
									onClick: () => {
										savePublicUrl();
									}
								})]
							})]
						}) : null
					] }),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, { children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, {
						title: "已连接设备",
						right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
							style: {
								fontSize: 12,
								color: C.fgFaint
							},
							children: activeDeviceCount > 0 ? `${String(activeDeviceCount)} 台可用` : "暂无设备"
						})
					}), devices.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							display: "flex",
							flexDirection: "column"
						},
						children: devices.map((dev, index) => {
							const revoked = dev.revoked === true;
							const itemBusy = busy === `dev:${dev.deviceId}`;
							return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", { children: [index > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}) : null, /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									alignItems: "center",
									justifyContent: "space-between",
									gap: 12,
									padding: "2px 0",
									minWidth: 0
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										minWidth: 0,
										flex: 1
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											display: "flex",
											alignItems: "center",
											gap: 7,
											flexWrap: "wrap"
										},
										children: [
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", { style: {
												width: 7,
												height: 7,
												borderRadius: 4,
												background: revoked ? C.bad : C.ok,
												flexShrink: 0
											} }),
											/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
												style: {
													fontSize: 13.5,
													fontWeight: 500,
													color: C.fg,
													overflowWrap: "anywhere"
												},
												children: dev.name || "未命名手机"
											}),
											revoked ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
												style: {
													fontSize: 11.5,
													color: C.bad
												},
												children: "已暂停"
											}) : null
										]
									}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											fontSize: 12,
											color: C.fgFaint,
											marginTop: 2,
											paddingLeft: 14
										},
										children: ["最近活跃：", formatFriendlySeen(dev.lastSeenAt, now)]
									})]
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
									text: itemBusy ? "处理中" : revoked ? "恢复" : "移除权限",
									ghost: !revoked,
									disabled: itemBusy,
									onClick: () => {
										toggleDeviceRevoke(dev.deviceId, !revoked);
									}
								})]
							})] }, dev.deviceId);
						})
					}) : /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							fontSize: 12.5,
							color: C.fgFaint,
							padding: "2px 0"
						},
						children: "扫码配对后，你的手机会显示在这里。"
					})] }),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, { children: [
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, {
							title: "多智能体引擎与增强插件",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
								style: {
									display: "inline-flex",
									alignItems: "center",
									gap: 8
								},
								children: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
									text: busy === "backends-refresh" ? "检测中" : "刷新检测",
									ghost: true,
									disabled: busy === "backends-refresh",
									onClick: () => {
										setBusy("backends-refresh");
										loadBackends(true).finally(() => {
											setBusy("");
										});
									}
								})
							})
						}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
							style: {
								display: "flex",
								flexDirection: "column"
							},
							children: backends.map((b, idx) => {
								const isDefault = b.id === "dsh";
								const isCustom = b.kind === "custom_acp";
								const plugin = b.companionPlugin ?? null;
								const toggleKey = `b-toggle:${b.id}`;
								const pluginKey = `b-plugin:${b.id}`;
								const delKey = `b-del:${b.id}`;
								const subLine = isDefault ? `默认宿主引擎 · 需保持启动${b.version ? ` · v${b.version}` : ""}` : !b.installed ? b.error || "电脑未检测到该引擎" : `${b.enabled ? "已开启" : "未开启"}${b.version ? ` · ${b.version}` : ""}${isCustom && b.command ? ` · ${b.command} ${(b.args ?? []).join(" ")}`.trimEnd() : ""}`;
								return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", { children: [idx > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}) : null, /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										flexDirection: "column",
										gap: 8,
										padding: "2px 0"
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											display: "flex",
											alignItems: "center",
											justifyContent: "space-between",
											gap: 12,
											minWidth: 0
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												minWidth: 0,
												flex: 1
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
												style: {
													display: "flex",
													alignItems: "center",
													gap: 7,
													flexWrap: "wrap"
												},
												children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
													style: {
														fontSize: 13.5,
														fontWeight: 500,
														color: C.fg
													},
													children: b.label
												}), isCustom ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
													style: {
														fontSize: 11,
														color: C.accent,
														background: C.accentSoft,
														borderRadius: 999,
														padding: "1px 8px"
													},
													children: "自定义 ACP"
												}) : null]
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
												style: {
													fontSize: 12,
													color: b.installed || isDefault ? C.fgFaint : C.bad,
													marginTop: 2,
													overflowWrap: "anywhere"
												},
												children: subLine
											})]
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "inline-flex",
												alignItems: "center",
												gap: 8,
												flexShrink: 0
											},
											children: [isCustom ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
												text: busy === delKey ? "移除中" : "移除",
												ghost: true,
												disabled: busy === delKey,
												onClick: () => {
													callBackendPost(delKey, "/backends/custom/delete", { id: b.id });
												}
											}) : null, isDefault ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
												text: "默认",
												tone: "accent"
											}) : /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
												on: b.enabled,
												disabled: !b.installed || busy === toggleKey,
												onChange: (next) => {
													callBackendPost(toggleKey, "/backends/toggle", {
														id: b.id,
														enabled: next
													});
												}
											})]
										})]
									}), plugin && plugin.supported ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											borderRadius: 12,
											border: `1px solid ${C.border}`,
											background: C.cardSoft,
											padding: "10px 12px",
											display: "flex",
											flexDirection: "column",
											gap: 8
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												alignItems: "center",
												justifyContent: "space-between",
												gap: 10,
												flexWrap: "wrap"
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
												style: { minWidth: 0 },
												children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
													style: {
														display: "flex",
														alignItems: "center",
														gap: 7,
														flexWrap: "wrap"
													},
													children: [
														/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
															style: {
																fontSize: 12.5,
																fontWeight: 500,
																color: C.fg
															},
															children: plugin.name
														}),
														/* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
															text: plugin.installed ? plugin.upToDate ? `已就绪 v${plugin.version}` : `可更新 v${plugin.version}` : "未安装",
															tone: plugin.installed ? "ok" : "idle"
														}),
														plugin.installed && plugin.liveConnected ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
															text: "实时已连",
															tone: "accent"
														}) : null
													]
												}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
													style: {
														fontSize: 11.5,
														color: C.fgFaint,
														marginTop: 3
													},
													children: Array.isArray(plugin.features) && plugin.features.length > 0 ? plugin.features.join(" · ") : "解锁毫秒级 Hook 同步、手机端重命名/归档/置顶/删除会话与远程工具审批"
												})]
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
												style: {
													display: "inline-flex",
													alignItems: "center",
													gap: 6
												},
												children: [!plugin.installed || !plugin.upToDate ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: busy === pluginKey ? "处理中" : plugin.installed ? "更新插件" : "一键安装",
													primary: true,
													disabled: busy === pluginKey,
													onClick: () => {
														callBackendPost(pluginKey, "/backends/plugin", {
															id: b.id,
															action: "install"
														});
													}
												}) : null, plugin.installed ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: busy === pluginKey ? "处理中" : "卸载",
													ghost: true,
													disabled: busy === pluginKey,
													onClick: () => {
														callBackendPost(pluginKey, "/backends/plugin", {
															id: b.id,
															action: "uninstall"
														});
													}
												}) : null]
											})]
										}), plugin.installed ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												alignItems: "center",
												justifyContent: "space-between",
												gap: 10,
												paddingTop: 6,
												borderTop: `1px solid ${C.divider}`
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
												style: {
													fontSize: 12,
													color: C.fgDim
												},
												children: "手机远程拦截审批非只读工具（离线/超时自动放行，不阻塞桌面端）"
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
												on: plugin.remoteApproval,
												disabled: busy === `${pluginKey}:cfg`,
												onChange: (next) => {
													callBackendPost(`${pluginKey}:cfg`, "/backends/plugin", {
														id: b.id,
														action: "config",
														remoteApproval: next
													});
												}
											})]
										}) : null]
									}) : null]
								})] }, b.id);
							})
						}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
							style: {
								display: "flex",
								flexDirection: "column",
								gap: 8
							},
							children: [
								/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										display: "flex",
										alignItems: "center",
										justifyContent: "space-between",
										gap: 8,
										flexWrap: "wrap"
									},
									children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
										style: {
											fontSize: 12.5,
											fontWeight: 500,
											color: C.fg
										},
										children: "接入更多 ACP 智能体"
									}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
										text: showAddCustom ? "收起表单" : "自定义添加",
										ghost: showAddCustom,
										onClick: () => {
											if (showAddCustom) setShowAddCustom(false);
											else applyTemplateDraft(null);
										}
									})]
								}),
								templates.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
									style: {
										display: "flex",
										flexWrap: "wrap",
										gap: 6
									},
									children: templates.map((tpl) => {
										const exists = backends.some((x) => x.id === tpl.id);
										return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
											type: "button",
											onClick: () => {
												applyTemplateDraft(tpl);
											},
											style: {
												border: `1px solid ${customTplId === tpl.id && showAddCustom ? C.accentBorder : C.border}`,
												background: customTplId === tpl.id && showAddCustom ? C.accentSoft : C.cardSoft,
												color: C.fg,
												borderRadius: 999,
												padding: "4px 11px",
												fontSize: 12,
												fontFamily: "inherit",
												cursor: "pointer"
											},
											children: exists ? `${tpl.label}（已添加）` : `+ ${tpl.label}`
										}, tpl.id);
									})
								}) : null,
								showAddCustom ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										marginTop: 4,
										padding: "12px",
										borderRadius: 12,
										border: `1px solid ${C.border}`,
										background: C.cardSoft,
										display: "flex",
										flexDirection: "column",
										gap: 8
									},
									children: [
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												gap: 8,
												flexWrap: "wrap"
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
												value: customId,
												placeholder: "英文标识 ID，如 gemini",
												onChange: (e) => {
													setCustomId(e.target.value);
												},
												style: {
													flex: 1,
													minWidth: 140,
													border: `1px solid ${C.border}`,
													borderRadius: 9,
													background: C.card,
													color: C.fg,
													padding: "6px 10px",
													fontSize: 12.5,
													fontFamily: C.mono
												}
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
												value: customLabel,
												placeholder: "显示名称，如 Gemini CLI",
												onChange: (e) => {
													setCustomLabel(e.target.value);
												},
												style: {
													flex: 1,
													minWidth: 160,
													border: `1px solid ${C.border}`,
													borderRadius: 9,
													background: C.card,
													color: C.fg,
													padding: "6px 10px",
													fontSize: 12.5,
													fontFamily: "inherit"
												}
											})]
										}),
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												gap: 8,
												flexWrap: "wrap"
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
												value: customCmd,
												placeholder: "启动命令或可执行文件路径，如 gemini",
												onChange: (e) => {
													setCustomCmd(e.target.value);
												},
												style: {
													flex: 1,
													minWidth: 160,
													border: `1px solid ${C.border}`,
													borderRadius: 9,
													background: C.card,
													color: C.fg,
													padding: "6px 10px",
													fontSize: 12.5,
													fontFamily: C.mono
												}
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
												value: customArgs,
												placeholder: "ACP 参数，如 --experimental-acp",
												onChange: (e) => {
													setCustomArgs(e.target.value);
												},
												style: {
													flex: 1,
													minWidth: 160,
													border: `1px solid ${C.border}`,
													borderRadius: 9,
													background: C.card,
													color: C.fg,
													padding: "6px 10px",
													fontSize: 12.5,
													fontFamily: C.mono
												}
											})]
										}),
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												alignItems: "center",
												justifyContent: "space-between",
												gap: 10,
												marginTop: 2
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
												style: {
													fontSize: 12,
													color: C.fgDim
												},
												children: "自动放行 ACP 工具执行权限"
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
												on: customAutoApprove,
												onChange: (next) => {
													setCustomAutoApprove(next);
												}
											})]
										}),
										/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "flex",
												justifyContent: "flex-end",
												gap: 8,
												marginTop: 2
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
												text: "取消",
												ghost: true,
												onClick: () => {
													setShowAddCustom(false);
												}
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
												text: busy === "custom-save" ? "保存中" : "保存引擎",
												primary: true,
												disabled: busy === "custom-save",
												onClick: () => {
													submitCustomBackend();
												}
											})]
										})
									]
								}) : null
							]
						})
					] }),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, { children: [
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, { title: "使用偏好" }),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: "提问优先端",
							desc: "决定需要确认的提问优先发给手机还是电脑",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
								style: {
									display: "inline-flex",
									border: `1px solid ${C.border}`,
									background: C.cardSoft,
									borderRadius: 999,
									padding: 2,
									gap: 2,
									flexShrink: 0
								},
								children: [{
									id: "phone",
									label: "手机"
								}, {
									id: "desktop",
									label: "电脑"
								}].map((opt) => {
									const active = currentAnswerMode === opt.id;
									const disabled = busy === "answerMode";
									return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
										type: "button",
										disabled,
										onClick: () => {
											if (active) return;
											patch("answerMode", { answerMode: opt.id });
										},
										style: {
											border: "none",
											borderRadius: 999,
											padding: "4px 13px",
											fontSize: 12,
											fontWeight: active ? 500 : 400,
											fontFamily: "inherit",
											background: active ? C.accent : "transparent",
											color: active ? C.onAccent : C.fgDim,
											cursor: disabled ? "default" : "pointer",
											opacity: disabled ? .5 : 1,
											whiteSpace: "nowrap"
										},
										children: opt.label
									}, opt.id);
								})
							})
						}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: "允许远程终端",
							desc: "允许已授权手机在会话目录打开命令行",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
								on: state?.allowTerminal !== false,
								disabled: busy === "allowTerminal",
								onChange: (next) => {
									patch("allowTerminal", { allowTerminal: next });
								}
							})
						}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Hairline, {}),
						/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SettingRow, {
							title: "允许远程桌面",
							desc: "默认关闭；开启后允许已授权手机查看并操控本机屏幕、剪贴板与窗口切换",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Toggle, {
								on: state?.allowRemoteDesktop === true,
								disabled: busy === "allowRemoteDesktop",
								onChange: (next) => {
									patch("allowRemoteDesktop", { allowRemoteDesktop: next });
								}
							})
						})
					] }),
					/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						ref: updateCardRef,
						children: /* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, { children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)(SectionTitle, {
							title: "插件版本与更新",
							right: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
								style: {
									display: "inline-flex",
									alignItems: "center",
									background: C.cardSoft,
									border: `1px solid ${C.border}`,
									borderRadius: 9,
									padding: 2,
									gap: 2
								},
								children: ["stable", "dev"].map((ch) => {
									const active = updateChannel === ch;
									const locked = busy === "self-update-check" || busy === "self-update-run";
									return /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
										type: "button",
										disabled: locked,
										onClick: () => {
											if (ch === updateChannel) return;
											setUpdateChannel(ch);
											loadSelfUpdate(true, ch, false);
										},
										style: {
											border: "none",
											borderRadius: 7,
											padding: "3px 9px",
											fontSize: 11.5,
											fontWeight: active ? 600 : 400,
											fontFamily: "inherit",
											cursor: locked ? "default" : "pointer",
											background: active ? C.accentSoft : "transparent",
											color: active ? C.accent : C.fgDim,
											opacity: locked ? .55 : 1,
											transition: "background .15s ease, color .15s ease"
										},
										children: ch === "stable" ? "正式版" : "开发版"
									}, ch);
								})
							})
						}), (() => {
							const curVer = state?.version ?? updateInfo?.currentVersion ?? "";
							const chLabel = updateChannel === "dev" ? "开发版" : "正式版";
							const isLocal = updateInfo?.installMode === "local_link";
							const isUpdating = busy === "self-update-run" || updateInfo?.updating === true;
							const isChecking = busy === "self-update-check";
							const sourceLabel = updateInfo?.source === "npmmirror" ? "npm 镜像" : updateInfo?.source === "npm" ? "npm" : updateInfo?.source === "github-dev" ? "GitHub 开发版" : updateInfo?.source === "github" ? "GitHub Release" : "";
							let descText = "点击右侧按钮检查 dsh-mobile-connect 最新版本";
							if (isUpdating) descText = `正在下载并安装 v${updateInfo?.latestVersion ?? ""}，请稍候...`;
							else if (updateInfo?.restartRequired) descText = `已安装 v${updateInfo.installedVersion ?? updateInfo.latestVersion ?? ""}，完全退出并重新打开 DeepSeek Harness 后生效`;
							else if (isLocal) descText = updateInfo?.latestVersion ? `当前通过本地开发目录软链加载（线上${chLabel}最新 v${updateInfo.latestVersion}），请在本机源码构建并重启` : "当前通过本地开发目录软链加载，请在本机源码构建并重启";
							else if (updateInfo?.hasUpdate && updateInfo.latestVersion) descText = `发现${chLabel} v${updateInfo.latestVersion}${sourceLabel ? `（来源：${sourceLabel}）` : ""}${updateInfo.summary ? ` · ${updateInfo.summary}` : ""}`;
							else if (updateInfo?.latestVersion) descText = `当前已是${chLabel}最新（线上 v${updateInfo.latestVersion}）`;
							return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
								style: {
									display: "flex",
									flexDirection: "column",
									gap: 10
								},
								children: [
									/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											display: "flex",
											alignItems: "center",
											justifyContent: "space-between",
											gap: 14,
											flexWrap: "wrap",
											minWidth: 0
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												minWidth: 0,
												flex: "1 1 240px"
											},
											children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
												style: {
													display: "flex",
													alignItems: "center",
													gap: 8,
													flexWrap: "wrap"
												},
												children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
													style: {
														fontSize: 13.5,
														fontWeight: 500,
														color: C.fg
													},
													children: curVer ? `dsh-mobile-connect v${curVer}` : "dsh-mobile-connect"
												}), updateInfo?.restartRequired ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
													text: `已装 v${updateInfo.installedVersion ?? ""} · 需重启`,
													tone: "ok"
												}) : isLocal ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
													text: "本地开发软链",
													tone: "idle"
												}) : updateInfo?.hasUpdate && updateInfo.latestVersion ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
													text: `可更新 v${updateInfo.latestVersion}`,
													tone: "accent"
												}) : updateInfo?.latestVersion ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(StatusBadge, {
													text: "已是最新",
													tone: "ok"
												}) : null]
											}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
												style: {
													fontSize: 12,
													color: C.fgFaint,
													marginTop: 4,
													lineHeight: 1.5,
													overflowWrap: "anywhere"
												},
												children: descText
											})]
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
											style: {
												display: "inline-flex",
												alignItems: "center",
												gap: 8,
												flexShrink: 0,
												flexWrap: "wrap"
											},
											children: [
												updateInfo?.releaseUrl && (updateInfo.hasUpdate || updateInfo.latestVersion) ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("a", {
													href: updateInfo.releaseUrl,
													target: "_blank",
													rel: "noreferrer",
													style: {
														fontSize: 12,
														color: C.fgDim,
														textDecoration: "none",
														padding: "6px 8px",
														borderRadius: 8
													},
													children: "更新日志"
												}) : null,
												/* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: isChecking ? "检查中..." : "检查更新",
													ghost: true,
													disabled: isChecking || isUpdating,
													onClick: () => {
														loadSelfUpdate(true, updateChannel, false);
													}
												}),
												updateInfo?.hasUpdate && updateInfo.canSelfUpdate && !updateInfo.restartRequired ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
													text: isUpdating ? "更新中..." : "立即更新",
													primary: true,
													disabled: isUpdating || isChecking,
													onClick: () => {
														runSelfUpdate();
													}
												}) : null
											]
										})]
									}),
									updateInfo?.restartRequired ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											borderRadius: 10,
											background: C.okBg,
											color: C.ok,
											padding: "8px 11px",
											fontSize: 12,
											lineHeight: 1.5
										},
										children: [
											"新版本 v",
											updateInfo.installedVersion ?? updateInfo.latestVersion,
											" 已写入配置集 ",
											updateInfo.profile || "desktop",
											"，重启 DeepSeek Harness 后即刻生效。"
										]
									}) : null,
									updateErr.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											borderRadius: 10,
											background: C.badBg,
											border: `1px solid ${C.bad}`,
											color: C.bad,
											padding: "8px 11px",
											fontSize: 12,
											lineHeight: 1.5,
											display: "flex",
											alignItems: "center",
											justifyContent: "space-between",
											gap: 10,
											flexWrap: "wrap"
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
											style: {
												flex: "1 1 200px",
												overflowWrap: "anywhere"
											},
											children: updateErr
										}), updateInfo?.manualCommand ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
											text: copied === "self-update-cmd" ? "已复制命令" : "复制手动更新命令",
											onClick: () => {
												copy(updateInfo.manualCommand, "self-update-cmd");
											}
										}) : null]
									}) : null,
									updateInfo && updateInfo.hasUpdate && !updateInfo.canSelfUpdate && !isLocal && updateInfo.manualCommand ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											borderRadius: 10,
											background: C.cardSoft,
											padding: "8px 11px",
											fontSize: 12,
											color: C.fgDim,
											display: "flex",
											alignItems: "center",
											justifyContent: "space-between",
											gap: 10,
											flexWrap: "wrap"
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
											style: {
												flex: "1 1 200px",
												overflowWrap: "anywhere"
											},
											children: updateInfo.cannotUpdateReason
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
											text: copied === "self-update-cmd" ? "已复制命令" : "复制更新命令",
											onClick: () => {
												copy(updateInfo.manualCommand, "self-update-cmd");
											}
										})]
									}) : null
								]
							});
						})()] })
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)(Card, {
						padding: "13px 18px",
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("button", {
							type: "button",
							onClick: () => {
								setShowAdvanced((v) => !v);
							},
							style: {
								width: "100%",
								border: "none",
								background: "transparent",
								padding: 0,
								display: "flex",
								alignItems: "center",
								justifyContent: "space-between",
								gap: 10,
								cursor: "pointer",
								fontFamily: "inherit",
								textAlign: "left"
							},
							children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
								style: {
									fontSize: 13.5,
									fontWeight: 500,
									color: C.fg
								},
								children: "高级设置"
							}), /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("span", {
								style: {
									display: "inline-flex",
									alignItems: "center",
									gap: 6,
									fontSize: 12,
									color: C.fgFaint
								},
								children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", { children: showAdvanced ? "收起" : "局域网地址、预览端口与安全信息" }), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("svg", {
									width: "14",
									height: "14",
									viewBox: "0 0 16 16",
									fill: "none",
									"aria-hidden": "true",
									style: {
										transform: showAdvanced ? "rotate(90deg)" : "rotate(0deg)",
										transition: "transform .18s ease",
										flexShrink: 0
									},
									children: /* @__PURE__ */ (0, react_jsx_runtime.jsx)("path", {
										d: "M6 3.5 L10.5 8 L6 12.5",
										stroke: "currentColor",
										strokeWidth: "1.6",
										strokeLinecap: "round",
										strokeLinejoin: "round"
									})
								})]
							})]
						}), showAdvanced ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
							style: {
								marginTop: 12,
								display: "flex",
								flexDirection: "column",
								gap: 14
							},
							children: [
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", { style: {
									height: 1,
									background: C.divider
								} }),
								sortedLan.length > 0 ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", { children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
									style: {
										fontSize: 12.5,
										fontWeight: 500,
										color: C.fg,
										marginBottom: 6
									},
									children: "本机局域网地址"
								}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
									style: {
										display: "flex",
										flexWrap: "wrap",
										gap: 6
									},
									children: sortedLan.slice(0, 4).map((addr) => /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
										type: "button",
										onClick: () => {
											copy(addr, `lan:${addr}`);
										},
										style: {
											border: `1px solid ${C.border}`,
											background: C.cardSoft,
											color: C.fgDim,
											borderRadius: 8,
											padding: "4px 9px",
											fontSize: 11.5,
											fontFamily: C.mono,
											cursor: "pointer"
										},
										children: copied === `lan:${addr}` ? "已复制" : addr
									}, addr))
								})] }) : null,
								/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", { children: [
									/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											display: "flex",
											alignItems: "center",
											justifyContent: "space-between",
											gap: 8,
											marginBottom: 4
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
											style: {
												fontSize: 12.5,
												fontWeight: 500,
												color: C.fg
											},
											children: "本机开发预览端口"
										}), portsDirty ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
											style: {
												fontSize: 11,
												color: C.accent
											},
											children: "未保存"
										}) : null]
									}),
									/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
										style: {
											fontSize: 11.5,
											color: C.fgFaint,
											marginBottom: 6
										},
										children: "逗号分隔（如 3000, 5173），留空则关闭预览代理"
									}),
									/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
										style: {
											display: "flex",
											gap: 8
										},
										children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("input", {
											value: draftPorts,
											placeholder: "例如 3000, 5173",
											onChange: (event) => {
												portsDirtyRef.current = true;
												setPortsDirty(true);
												setDraftPorts(event.target.value);
											},
											onKeyDown: (event) => {
												if (event.key === "Enter" && !event.nativeEvent.isComposing) {
													event.preventDefault();
													savePreviewPorts();
												}
											},
											style: {
												flex: 1,
												minWidth: 0,
												border: `1px solid ${portsDirty ? C.accentBorder : C.border}`,
												borderRadius: 10,
												background: C.cardSoft,
												color: C.fg,
												padding: "6px 10px",
												fontSize: 12.5,
												fontFamily: "inherit"
											}
										}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)(Btn, {
											text: busy === "ports" ? "保存中" : "保存",
											primary: portsDirty,
											disabled: busy === "ports",
											onClick: () => {
												savePreviewPorts();
											}
										})]
									})
								] }),
								state !== null ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
									style: {
										borderRadius: 10,
										background: C.cardSoft,
										padding: "8px 12px"
									},
									children: [
										/* @__PURE__ */ (0, react_jsx_runtime.jsx)(InfoItem, {
											label: "网关版本",
											value: `v${state.version}`
										}),
										/* @__PURE__ */ (0, react_jsx_runtime.jsx)(InfoItem, {
											label: "服务端口",
											value: String(state.port)
										}),
										state.e2eePub ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(InfoItem, {
											label: "电脑公钥指纹",
											value: state.e2eePub.slice(0, 12)
										}) : null,
										state.hostId ? /* @__PURE__ */ (0, react_jsx_runtime.jsx)(InfoItem, {
											label: "主机标识",
											value: state.hostId
										}) : null
									]
								}) : null
							]
						}) : null]
					})
				]
			});
		}
		//#endregion
		//#region src/client/AskTakeoverOverlay.tsx
		/**
		* 全局悬浮「电脑立即接管提问」提示条（挂载于 `shell.overlay`）。
		* 当 Agent Mobile 处于手机回答模式且有提问正挂起等待手机确认时，
		* 坐在电脑前的用户可一键立即交还桌面端原生提问卡片，无需切进设置翻找开关。
		* @module agent-mobile-gateway/client/AskTakeoverOverlay
		*/
		const ROUTE = "/api/dsh-mobile/panel";
		function batchKeyOf(items) {
			if (items.length === 0) return "";
			return items.map((x) => x.callId).sort().join(",");
		}
		function AskTakeoverOverlay() {
			const [pending, setPending] = (0, react.useState)([]);
			const [pairRequests, setPairRequests] = (0, react.useState)([]);
			const [dismissedKey, setDismissedKey] = (0, react.useState)("");
			const [busy, setBusy] = (0, react.useState)(false);
			const refresh = (0, react.useCallback)(async () => {
				try {
					const res = await fetch(`${ROUTE}/asks`, {
						credentials: "same-origin",
						cache: "no-store"
					});
					if (!res.ok) return;
					const data = await res.json();
					const next = Array.isArray(data.pending) ? data.pending : [];
					const nextPairs = Array.isArray(data.pairRequests) ? data.pairRequests : [];
					setPending(next);
					setPairRequests(nextPairs);
					if (next.length === 0) setDismissedKey("");
				} catch {}
			}, []);
			(0, react.useEffect)(() => {
				refresh();
				const timer = setInterval(() => {
					if (typeof document !== "undefined" && document.visibilityState === "hidden") return;
					refresh();
				}, 1e3);
				const onWake = () => {
					if (typeof document === "undefined" || document.visibilityState === "visible") refresh();
				};
				if (typeof document !== "undefined") document.addEventListener("visibilitychange", onWake);
				if (typeof window !== "undefined") window.addEventListener("focus", onWake);
				return () => {
					clearInterval(timer);
					if (typeof document !== "undefined") document.removeEventListener("visibilitychange", onWake);
					if (typeof window !== "undefined") window.removeEventListener("focus", onWake);
				};
			}, [refresh]);
			const takeover = (0, react.useCallback)(async (switchToDesktop) => {
				if (busy) return;
				setBusy(true);
				try {
					const res = await fetch(`${ROUTE}/asks/takeover`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify(switchToDesktop ? { switchToDesktop: true } : {})
					});
					if (res.ok) {
						const data = await res.json();
						const next = Array.isArray(data.pending) ? data.pending : [];
						setPending(next);
						if (next.length === 0) setDismissedKey("");
					} else await refresh();
				} catch {} finally {
					setBusy(false);
				}
			}, [busy, refresh]);
			const decidePair = (0, react.useCallback)(async (id, approve) => {
				if (busy) return;
				setBusy(true);
				try {
					const res = await fetch(`${ROUTE}/pair-requests/decide`, {
						method: "POST",
						credentials: "same-origin",
						cache: "no-store",
						headers: { "content-type": "application/json; charset=utf-8" },
						body: JSON.stringify({
							id,
							approve
						})
					});
					if (res.ok) {
						const data = await res.json();
						setPairRequests(Array.isArray(data.pairRequests) ? data.pairRequests : []);
					} else await refresh();
				} catch {} finally {
					setBusy(false);
				}
			}, [busy, refresh]);
			const firstPair = pairRequests[0];
			if (firstPair !== void 0) return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				role: "status",
				"aria-live": "polite",
				style: {
					position: "fixed",
					left: "50%",
					bottom: 92,
					transform: "translateX(-50%)",
					zIndex: 62,
					pointerEvents: "auto",
					width: "min(540px, calc(100vw - 32px))",
					boxSizing: "border-box",
					borderRadius: 16,
					border: "1px solid rgba(47, 107, 255, 0.42)",
					background: "var(--dsw-alias-surface-card, rgba(22, 25, 32, 0.95))",
					backdropFilter: "blur(16px)",
					boxShadow: "0 12px 32px rgba(0, 0, 0, 0.28)",
					padding: "12px 14px",
					display: "flex",
					flexDirection: "column",
					gap: 10,
					color: "var(--dsw-alias-label-primary, #F5F7FA)"
				},
				children: [
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
						style: {
							display: "flex",
							alignItems: "center",
							justifyContent: "space-between",
							gap: 10
						},
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
							style: {
								display: "flex",
								alignItems: "center",
								gap: 8,
								minWidth: 0,
								flexWrap: "wrap"
							},
							children: [
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
									style: {
										fontSize: 11,
										fontWeight: 600,
										color: "#2F6BFF",
										background: "rgba(47, 107, 255, 0.14)",
										borderRadius: 999,
										padding: "2px 8px",
										whiteSpace: "nowrap"
									},
									children: "远程配对申请"
								}),
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
									style: {
										fontSize: 13,
										fontWeight: 600
									},
									children: firstPair.deviceName
								}),
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
									style: {
										fontSize: 11.5,
										color: "var(--dsw-alias-label-secondary, #9AA4B2)"
									},
									children: firstPair.source === "remote" ? "经公网" : "局域网"
								})
							]
						}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
							style: {
								fontFamily: "ui-monospace, SFMono-Regular, Menlo, monospace",
								fontSize: 17,
								fontWeight: 700,
								letterSpacing: 3,
								color: "#2F6BFF",
								background: "rgba(47, 107, 255, 0.14)",
								borderRadius: 8,
								padding: "2px 9px"
							},
							children: firstPair.verifyCode
						})]
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							fontSize: 12,
							color: "var(--dsw-alias-label-secondary, #A7B0BE)"
						},
						children: "请确认新手机显示的 4 位核对码与右上角一致，再点击批准配对。"
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
						style: {
							display: "flex",
							alignItems: "center",
							justifyContent: "flex-end",
							gap: 8
						},
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							disabled: busy,
							onClick: () => {
								decidePair(firstPair.id, false);
							},
							style: {
								border: "1px solid var(--dsw-alias-border-l2, rgba(127,127,127,0.28))",
								background: "var(--dsw-alias-bg-layer-2, rgba(127,127,127,0.12))",
								color: "var(--dsw-alias-label-primary, #E5E9F0)",
								borderRadius: 10,
								padding: "6px 12px",
								fontSize: 12,
								fontWeight: 500,
								fontFamily: "inherit",
								cursor: busy ? "default" : "pointer"
							},
							children: "拒绝"
						}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							disabled: busy,
							onClick: () => {
								decidePair(firstPair.id, true);
							},
							style: {
								border: "1px solid #2F6BFF",
								background: "#2F6BFF",
								color: "#FFFFFF",
								borderRadius: 10,
								padding: "6px 14px",
								fontSize: 12,
								fontWeight: 600,
								fontFamily: "inherit",
								cursor: busy ? "default" : "pointer"
							},
							children: busy ? "处理中…" : "批准配对"
						})]
					})
				]
			});
			const currentKey = batchKeyOf(pending);
			if (pending.length === 0 || dismissedKey !== "" && dismissedKey === currentKey) return null;
			const first = pending[0];
			const totalQuestions = pending.reduce((acc, item) => acc + Math.max(1, item.questionCount), 0);
			const preview = (first?.firstPrompt || first?.firstHeader || "点击立即在电脑当前会话窗口展示问题卡片").trim();
			return /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
				role: "status",
				"aria-live": "polite",
				style: {
					position: "fixed",
					left: "50%",
					bottom: 92,
					transform: "translateX(-50%)",
					zIndex: 60,
					pointerEvents: "auto",
					width: "min(540px, calc(100vw - 32px))",
					boxSizing: "border-box",
					borderRadius: 16,
					border: "1px solid rgba(47, 107, 255, 0.38)",
					background: "var(--dsw-alias-surface-card, rgba(22, 25, 32, 0.94))",
					backdropFilter: "blur(16px)",
					boxShadow: "0 12px 32px rgba(0, 0, 0, 0.24)",
					padding: "12px 14px",
					display: "flex",
					flexDirection: "column",
					gap: 9,
					color: "var(--dsw-alias-label-primary, #F5F7FA)"
				},
				children: [
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
						style: {
							display: "flex",
							alignItems: "center",
							justifyContent: "space-between",
							gap: 10
						},
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
							style: {
								display: "flex",
								alignItems: "center",
								gap: 8,
								minWidth: 0,
								flexWrap: "wrap"
							},
							children: [
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
									style: {
										fontSize: 11,
										fontWeight: 600,
										color: "#2F6BFF",
										background: "rgba(47, 107, 255, 0.14)",
										borderRadius: 999,
										padding: "2px 8px",
										whiteSpace: "nowrap"
									},
									children: "Agent Mobile"
								}),
								/* @__PURE__ */ (0, react_jsx_runtime.jsx)("span", {
									style: {
										fontSize: 13,
										fontWeight: 600,
										color: "var(--dsw-alias-label-primary, #F5F7FA)"
									},
									children: pending.length > 1 ? `有 ${String(pending.length)} 组提问等待手机回答` : "提问正在手机端等待回答"
								}),
								totalQuestions > 1 ? /* @__PURE__ */ (0, react_jsx_runtime.jsxs)("span", {
									style: {
										fontSize: 11,
										color: "var(--dsw-alias-label-secondary, #9AA4B2)",
										background: "var(--dsw-alias-bg-layer-2, rgba(127,127,127,0.14))",
										borderRadius: 999,
										padding: "1px 7px",
										whiteSpace: "nowrap"
									},
									children: [
										"共 ",
										String(totalQuestions),
										" 题"
									]
								}) : null
							]
						}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							"aria-label": "暂时收起接管提示",
							onClick: () => {
								setDismissedKey(currentKey);
							},
							style: {
								border: "none",
								background: "transparent",
								color: "var(--dsw-alias-label-tertiary, #9AA4B2)",
								fontSize: 16,
								lineHeight: 1,
								padding: "2px 5px",
								cursor: "pointer",
								flexShrink: 0
							},
							children: "×"
						})]
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsx)("div", {
						style: {
							fontSize: 12,
							color: "var(--dsw-alias-label-secondary, #A7B0BE)",
							lineHeight: 1.45,
							overflow: "hidden",
							textOverflow: "ellipsis",
							whiteSpace: "nowrap"
						},
						title: preview,
						children: preview
					}),
					/* @__PURE__ */ (0, react_jsx_runtime.jsxs)("div", {
						style: {
							display: "flex",
							alignItems: "center",
							justifyContent: "flex-end",
							gap: 8,
							flexWrap: "wrap"
						},
						children: [/* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							disabled: busy,
							onClick: () => {
								takeover(true);
							},
							style: {
								border: "1px solid var(--dsw-alias-border-l2, rgba(127,127,127,0.28))",
								background: "var(--dsw-alias-bg-layer-2, rgba(127,127,127,0.12))",
								color: "var(--dsw-alias-label-primary, #E5E9F0)",
								borderRadius: 10,
								padding: "6px 11px",
								fontSize: 12,
								fontWeight: 500,
								fontFamily: "inherit",
								cursor: busy ? "default" : "pointer",
								opacity: busy ? .55 : 1
							},
							children: "切为电脑优先"
						}), /* @__PURE__ */ (0, react_jsx_runtime.jsx)("button", {
							type: "button",
							disabled: busy,
							onClick: () => {
								takeover(false);
							},
							style: {
								border: "1px solid #2F6BFF",
								background: "var(--dsw-alias-state-business-primary, #2F6BFF)",
								color: "#FFFFFF",
								borderRadius: 10,
								padding: "6px 13px",
								fontSize: 12,
								fontWeight: 600,
								fontFamily: "inherit",
								cursor: busy ? "default" : "pointer",
								opacity: busy ? .55 : 1
							},
							children: busy ? "正在交还…" : "在电脑上接管"
						})]
					})
				]
			});
		}
		//#endregion
		//#region src/client/index.ts
		/**
		* Agent Mobile 浏览器侧入口：注册设置面板「Agent Mobile」配对与权限控制页及桌面接管弹层。
		* @module agent-mobile-gateway/client
		*/
		const inject = ["slots"];
		function apply(ctx) {
			ctx.slots.inject("settings.section", () => ctx.slots.register({
				name: "settings.section",
				id: "dsh-mobile",
				order: 36,
				label: () => "Agent Mobile"
			}, MobileSection));
			ctx.slots.inject("shell.overlay", () => ctx.slots.register({
				name: "shell.overlay",
				id: "dsh-mobile-ask-takeover"
			}, AskTakeoverOverlay));
		}
		//#endregion
		exports.apply = apply;
		exports.inject = inject;
		return module.exports;
	}
});

//# sourceMappingURL=client.js.map