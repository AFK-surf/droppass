const host = globalThis.__mbhost;
const readEnv = host.env;
const shortDate = new Intl.DateTimeFormat("zh-CN", {
  month: "short", day: "numeric", hour: "2-digit", minute: "2-digit",
});
const fullDate = new Intl.DateTimeFormat("zh-CN", {
  year: "numeric", month: "short", day: "numeric", hour: "2-digit", minute: "2-digit",
});
const monthDay = new Intl.DateTimeFormat("zh-CN", { month: "short", day: "numeric" });
const DEFAULT_AFK_ISSUER = "https://auth.afk.surf";
const WORKER_FAULT_MESSAGE = "无法启动本地密钥库后台进程，请检查浏览器存储或隐私模式权限后重试。";

function readIssuer() {
  const raw = globalThis.document?.querySelector?.('meta[name="droppass-afk-id-issuer"]')?.content?.trim() ?? "";
  if (!raw) return DEFAULT_AFK_ISSUER;
  const trimmed = raw.replace(/\/+$/, "");
  if (trimmed.startsWith("https://") || trimmed.startsWith("http://127.0.0.1:") || trimmed.startsWith("http://localhost:")) {
    try {
      const parsed = new URL(trimmed);
      if (!parsed.username && !parsed.password && !parsed.search && !parsed.hash) return trimmed;
    } catch {}
  }
  return DEFAULT_AFK_ISSUER;
}

host.env = (name) => {
  if (name === "droppass:confirm-delete" || name.startsWith("droppass:confirm-delete:")) {
    const label = name.startsWith("droppass:confirm-delete:") ? name.slice("droppass:confirm-delete:".length).trim() : "";
    const prompt = label ? `确定要永久删除「${label}」吗？删除后无法恢复。` : "确定要永久删除这条记录吗？删除后无法恢复。";
    return globalThis.confirm(prompt) ? "yes" : "no";
  }
  if (name === "droppass:now-milliseconds") return String(Date.now());
  if (name === "droppass:version") return globalThis.__DROPPASS_VERSION || readEnv(name) || "";
  const date = /^droppass:date:(-?\d+)(?::(year|month-day))?$/.exec(name);
  if (!date) return readEnv(name);
  const instant = new Date(Number(date[1]) * 1000);
  if (!Number.isFinite(instant.getTime())) return "";
  return (date[2] === "month-day" ? monthDay : date[2] === "year" ? fullDate : shortDate).format(instant);
};

const postHost = host.post;
const requests = new Set();
let workerFault = null;
let port = null;
let worker = null;

function reply(message) {
  requests.delete(message.request);
  postHost("droppass:reply", JSON.stringify(message));
}

function failWorker(message = WORKER_FAULT_MESSAGE) {
  workerFault = message;
  for (const request of [...requests]) reply({ request, error: workerFault });
}

try {
  worker = new SharedWorker(new URL("./vault-worker.mjs", import.meta.url), { type: "module" });
  port = worker.port;
  port.onmessage = ({ data }) => {
    if (data.event === "ping") { port.postMessage({ pong: true }); return; }
    const download = data.result?.download;
    if (download) {
      const url = URL.createObjectURL(new Blob([download.data]));
      const link = document.createElement("a");
      link.href = url;
      link.download = download.name;
      link.click();
      URL.revokeObjectURL(url);
      reply({ request: data.request, result: { ignored: true } });
    } else {
      reply(data);
    }
  };
  port.onmessageerror = () => failWorker();
  worker.onerror = () => failWorker();
} catch {
  failWorker();
}

host.post = (channel, json, bytes) => {
  if (channel !== "droppass:command") return postHost(channel, json, bytes);
  const command = JSON.parse(json);
  if (workerFault || !port) {
    reply({ request: command.request, error: workerFault || WORKER_FAULT_MESSAGE });
    return;
  }
  requests.add(command.request);
  if (["enable-sync", "recover", "create-cloud"].includes(command.kind)) {
    authorizeAfk().then(jwt => port.postMessage({ ...command, jwt }),
      error => reply({ request: command.request, error: error.message }));
  } else {
    try { port.postMessage(command); }
    catch { failWorker(); }
  }
};

globalThis.addEventListener("pageshow", event => {
  if (event.persisted && port) {
    try { port.postMessage({ pong: true }); } catch {}
  }
});
globalThis.addEventListener("pagehide", event => {
  if (!event.persisted && port) {
    try { port.postMessage({ disconnect: true }); } catch {}
  }
});

async function authorizeAfk() {
  const popup = window.open("about:blank", "_blank", "popup,width=500,height=700");
  if (!popup) throw new Error("请允许 AFK ID 登录弹窗");
  const b64 = bytes => btoa(String.fromCharCode(...bytes)).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
  const random = () => b64(crypto.getRandomValues(new Uint8Array(32)));
  const state = random(), nonce = random(), verifier = random();
  const issuer = readIssuer();
  const shared = { client_id: "droppass", redirect_uri: location.origin + "/auth/callback", resource: location.origin };
  try {
    const challenge = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(verifier));
    const query = new URLSearchParams({ ...shared, nonce, state, response_type: "code", scope: "openid profile email offline_access",
      code_challenge_method: "S256", code_challenge: b64(new Uint8Array(challenge)) });
    popup.location.replace(issuer + "/oauth2/authorize?" + query);
    const deadline = Date.now() + 180000;
    while (!popup.closed && Date.now() < deadline) {
      await new Promise(resolve => setTimeout(resolve, 200));
      let url;
      try { url = new URL(popup.location.href); } catch { continue; }
      if (url.origin !== location.origin || url.pathname !== "/auth/callback") continue;
      const code = url.searchParams.get("code");
      if (url.searchParams.getAll("state").length !== 1 || url.searchParams.getAll("code").length !== 1 || url.searchParams.has("error") || url.searchParams.get("state") !== state || !code) throw new Error("AFK ID 回调验证失败");
      popup.close();
      const response = await fetch(issuer + "/oauth2/token", { method: "POST", redirect: "error", credentials: "omit",
        body: new URLSearchParams({ ...shared, code, grant_type: "authorization_code", code_verifier: verifier }) });
      if (!response.ok) throw new Error("AFK ID 登录失败");
      const { access_token } = await response.json();
      if (!access_token) throw new Error("AFK ID 未返回令牌");
      return access_token;
    }
    throw new Error("AFK ID 登录已取消或超时");
  } finally { popup.close(); }
}
