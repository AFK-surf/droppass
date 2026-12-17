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
  if (name === "droppass:confirm-delete") return globalThis.confirm("This will permanently delete this secret. This action cannot be undone.") ? "yes" : "no";
  if (name === "droppass:now-milliseconds") return String(Date.now());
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
  port.postMessage(command);
};

globalThis.addEventListener("pageshow", event => {
  if (event.persisted) port.postMessage({ pong: true });
});
globalThis.addEventListener("pagehide", event => {
  if (!event.persisted) port.postMessage({ disconnect: true });
});
