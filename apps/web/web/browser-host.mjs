const host = globalThis.__mbhost;
const readEnv = host.env;
const shortDate = new Intl.DateTimeFormat("en-US", {
  month: "short", day: "numeric", hour: "numeric", minute: "2-digit",
});
const fullDate = new Intl.DateTimeFormat("en-US", {
  year: "numeric", month: "short", day: "numeric", hour: "numeric", minute: "2-digit",
});
const monthDay = new Intl.DateTimeFormat("en-US", { month: "short", day: "numeric" });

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
const worker = new SharedWorker("./vault-worker.mjs", { type: "module" });
const port = worker.port;
const requests = new Set();
let workerFault = null;
function reply(message) {
  requests.delete(message.request);
  postHost("droppass:reply", JSON.stringify(message));
}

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
worker.onerror = () => {
  workerFault = "The vault worker could not start";
  for (const request of requests) reply({ request, error: workerFault });
};

host.post = (channel, json, bytes) => {
  if (channel !== "droppass:command") return postHost(channel, json, bytes);
  const command = JSON.parse(json);
  if (workerFault) {
    reply({ request: command.request, error: workerFault });
    return;
  }
  requests.add(command.request);
  if (["enable-sync", "recover", "create-cloud"].includes(command.kind)) {
    authorizeAfk().then(jwt => port.postMessage({ ...command, jwt }),
      error => reply({ request: command.request, error: error.message }));
  } else port.postMessage(command);
};

globalThis.addEventListener("pageshow", event => {
  if (event.persisted) port.postMessage({ pong: true });
});
globalThis.addEventListener("pagehide", event => {
  if (!event.persisted) port.postMessage({ disconnect: true });
});

async function authorizeAfk() {
  const popup = window.open("about:blank", "_blank", "popup,width=500,height=700");
  if (!popup) throw new Error("请允许 AFK ID 登录弹窗");
  const b64 = bytes => btoa(String.fromCharCode(...bytes)).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
  const random = () => b64(crypto.getRandomValues(new Uint8Array(32)));
  const state = random(), nonce = random(), verifier = random();
  const issuer = "https://auth.afk.surf";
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
