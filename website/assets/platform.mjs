import { installBase, macosAvailable } from "./distribution.mjs";

const host = globalThis.__mbhost;
const forward = host.post;
const readEnv = host.env;
const reduceMotion = matchMedia("(prefers-reduced-motion: reduce)");
const initialTheme = localStorage.getItem("dp-theme") || "";
const windows = navigator.platform.startsWith("Win");
const macosPending = navigator.platform.startsWith("Mac") && !macosAvailable;
const installCommand = windows || macosPending ? "" : `curl --proto-redir =https -fsSL ${installBase}/install.sh | bash`;
host.env = name => {
  if (name === "droppass:website-theme") return initialTheme;
  if (name === "droppass:website-install-command") return installCommand;
  if (name === "droppass:website-platform-notice") return macosPending ? "Droppass for macOS is coming soon." : "";
  if (name === "droppass:website-install-label") return installCommand.toUpperCase();
  if (name === "droppass:website-reduced-motion") return reduceMotion.matches ? "1" : "0";
  return readEnv(name);
};

host.post = (channel, data, bytes) => {
  if (channel !== "droppass:website-theme") return forward(channel, data, bytes);
  if (localStorage.getItem("dp-theme") !== data) localStorage.setItem("dp-theme", data);
};
