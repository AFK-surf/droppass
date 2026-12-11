import { installBase } from "./distribution.mjs";

const host = globalThis.__mbhost;
const forward = host.post;
const readEnv = host.env;
const reduceMotion = matchMedia("(prefers-reduced-motion: reduce)");
const initialTheme = localStorage.getItem("dp-theme") || "";
const windows = navigator.platform.startsWith("Win");
const installer = windows
  ? "https://github.com/AFK-surf/droppass-releases/releases/latest"
  : `${installBase}/install.sh`;
const installCommand = windows ? "" : `curl --proto-redir =https -fsSL ${installer} | bash`;
host.env = name => {
  if (name === "droppass:website-theme") return initialTheme;
  if (name === "droppass:website-installer") return installer;
  if (name === "droppass:website-install-command") return installCommand;
  if (name === "droppass:website-install-label") return installCommand.toUpperCase();
  if (name === "droppass:website-reduced-motion") return reduceMotion.matches ? "1" : "0";
  return readEnv(name);
};

host.post = (channel, data, bytes) => {
  if (channel !== "droppass:website-theme") return forward(channel, data, bytes);
  if (localStorage.getItem("dp-theme") !== data) localStorage.setItem("dp-theme", data);
};
