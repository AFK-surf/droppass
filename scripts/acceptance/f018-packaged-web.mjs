import assert from "node:assert/strict"
import { randomBytes } from "node:crypto"
import { spawn, execFile } from "node:child_process"
import { createServer, request as httpRequest } from "node:http"
import { createConnection } from "node:net"
import { mkdtemp, rm } from "node:fs/promises"
import { createRequire } from "node:module"
import { tmpdir } from "node:os"
import { resolve } from "node:path"
import { promisify } from "node:util"

const [origin, executablePath, cli] = process.argv.slice(2)
if (!origin || !executablePath || !cli) {
  throw new Error("Usage: node scripts/web-e2e.mjs <isolated-origin> <chromium-executable> <droppass-cli>")
}
const { chromium } = createRequire(import.meta.url)(process.env.DROPPASS_PLAYWRIGHT_PACKAGE || "playwright")
const browser = await chromium.launch({ executablePath, args: ["--use-angle=swiftshader", "--enable-unsafe-swiftshader"] })
const cliRoot = await mkdtemp(resolve(tmpdir(), "pr7cli-"))
const password = "isolated cloud fixture"
async function rpc(page, kind, args = {}, { allowSyncError = false } = {}) {
  const { result, error } = await page.evaluate(({ kind, args }) => new Promise(resolve => {
    const worker = window.fixtureVaultWorker
    const request = ++window.fixtureRequestId
    function reply({ data }) {
      if (data.request !== request) return
      worker.removeEventListener("message", reply)
      resolve(data)
    }
    worker.addEventListener("message", reply)
    worker.postMessage({ request, kind, ...args })
  }), { kind, args })
  if (error) throw new Error(error)
  if (result?.syncError && !allowSyncError) throw new Error(result.syncError)
  return result
}
function control(page, name) {
  return page.locator(`#a11y [aria-label="${name}"]`).first()
}
async function activate(page, name, pointer = false) {
  const button = control(page, name)
  await button.waitFor({ state: "attached", timeout: 15000 })
  await page.waitForFunction(name => {
    const element = document.querySelector(`#a11y [aria-label="${CSS.escape(name)}"]`);
    return element && !element.disabled && element.getAttribute("aria-disabled") !== "true";
  }, name);
  if (pointer) {
    const box = await button.boundingBox();
    assert.ok(box?.width && box?.height, `No pointer target for ${name}`);
    await page.mouse.click(box.x + box.width / 2, box.y + box.height / 2);
  } else {
    await button.evaluate(el => el.click());
  }
}
async function enter(page, label, value, replace = false) {
  const field = control(page, label)
  await field.waitFor({ state: "attached", timeout: 15000 })
  // Re-focus the accessibility control even if the browser moved focus to it
  // while mirroring an earlier canvas frame.
  await page.bringToFront()
  await field.evaluate(element => { element.blur(); element.focus() })
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, {
    polling: 50, timeout: 10000,
  }).catch(async error => {
    const focused = await page.evaluate(() => document.activeElement?.id);
    throw new Error(`Browser IME did not focus for ${label} (active element: ${focused || "none"})`, { cause: error });
  })
  if (replace) await page.keyboard.press(process.platform === "darwin" ? "Meta+A" : "Control+A")
  await page.keyboard.insertText(value)
}
async function createPage(context, pageOrigin = origin) {
  const page = await context.newPage()
  await page.addInitScript(() => {
    const NativeWorker = window.SharedWorker
    window.fixtureRequestId = -100000
    window.fixtureEvents = []
    window.fixtureReplies = []
    window.fixtureCommands = []
    window.SharedWorker = class extends NativeWorker {
      constructor(url, options) {
        super(url, options)
        if (String(url).endsWith("vault-worker.mjs")) {
          window.fixtureVaultWorker = this.port
          const send = this.port.postMessage.bind(this.port)
          this.port.postMessage = (message, ...args) => {
            window.fixtureCommands.push({ kind: message.kind, id: message.id, request: message.request, name: message.draft?.name })
            return send(message, ...args)
          }
          this.port.addEventListener("message", ({ data }) => {
            if (data.event) window.fixtureEvents.push(data)
            if (data.request) window.fixtureReplies.push(data)
          })
        }
      }
    }
  })
  const requests = new Set();
  page.on("request", request => requests.add(request.url()));
  page.on("requestfinished", request => requests.delete(request.url()));
  page.on("requestfailed", request => requests.delete(request.url()));
  const response = await page.goto(pageOrigin + "/", { waitUntil: "commit" });
  page.on("pageerror", error => console.error("Browser error:", error.message));
  assert.match(response.headers()["content-security-policy"], /script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'/)
  await page.waitForFunction(() => window.__invarReady || window.__bootError, null, { timeout: 30000 }).catch(error => {
    console.error("Outstanding browser asset requests", [...requests]);
    throw error;
  })
  assert.equal(await page.evaluate(() => window.__invarReady), true)
  return page
}
async function verifySocketAuthentication(page, id) {
  const results = await page.evaluate(id => {
    const url = new URL("/v1/vaults/" + id + "/events", location.href);
    url.protocol = url.protocol === "https:" ? "wss:" : "ws:";
    return Promise.all(["wrong", "binary", "silent"].map(mode => new Promise((resolve, reject) => {
      // The server starts the deadline at upgrade. Dispatch of the browser's
      // open event can lag when the UI and Wasm worker are busy.
      const started = performance.now();
      const socket = new WebSocket(url);
      let opened = false;
      let messages = 0;
      const deadline = setTimeout(() => {
        socket.close();
        reject(new Error("Unauthenticated WebSocket stayed open: " + mode));
      }, 20000);
      socket.addEventListener("open", () => {
        opened = true;
        if (mode === "wrong") socket.send(btoa("0".repeat(32)));
        if (mode === "binary") socket.send(new Uint8Array(32));
      });
      socket.addEventListener("message", () => { messages += 1; });
      socket.addEventListener("close", () => {
        clearTimeout(deadline);
        resolve({ mode, opened, messages, elapsed: performance.now() - started });
      });
    })));
  }, id);
  for (const result of results) {
    assert.equal(result.opened, true, result.mode);
    assert.equal(result.messages, 0, result.mode);
  }
  assert.ok(results.find(result => result.mode === "silent").elapsed >= 14000);
  console.log("Invalid or missing first-frame bearer closed the socket without notifications");
}
// Playwright does not observe SharedWorker network requests through a page's
// routing API. Observe and disconnect those requests on an isolated proxy.
async function browserTransport() {
  const appends = [];
  const blocked = new Set();
  const held = new Map();
  const streams = new Set();
  const proxy = createServer(async (incoming, outgoing) => {
    const target = new URL(incoming.url, origin);
    if (held.has(target.pathname)) await held.get(target.pathname)(incoming);
    if (blocked.has(target.pathname)) {
      incoming.socket.destroy();
      return;
    }
    const upstream = httpRequest(target, { method: incoming.method, headers: incoming.headers }, response => {
      outgoing.writeHead(response.statusCode, response.headers);
      response.pipe(outgoing);
    });
    upstream.on("error", () => outgoing.destroy());
    if (target.pathname.endsWith("/append")) {
      const chunks = [];
      for await (const chunk of incoming) chunks.push(chunk);
      const body = Buffer.concat(chunks);
      appends.push({ path: target.pathname, authorization: incoming.headers.authorization, body: JSON.parse(body) });
      upstream.end(body);
    } else {
      incoming.pipe(upstream);
    }
  });
  proxy.on("upgrade", (incoming, socket, head) => {
    const target = new URL(origin);
    const upstream = createConnection({ host: target.hostname, port: Number(target.port) });
    streams.add(socket);
    socket.on("close", () => { streams.delete(socket); upstream.destroy(); });
    socket.on("error", () => upstream.destroy());
    upstream.on("error", () => socket.destroy());
    upstream.on("close", () => socket.destroy());
    upstream.on("connect", () => {
      const headers = [];
      for (let i = 0; i < incoming.rawHeaders.length; i += 2) {
        headers.push(incoming.rawHeaders[i] + ": " + incoming.rawHeaders[i + 1]);
      }
      upstream.write(incoming.method + " " + incoming.url + " HTTP/" + incoming.httpVersion + "\r\n" + headers.join("\r\n") + "\r\n\r\n");
      if (head.length) upstream.write(head);
      socket.pipe(upstream).pipe(socket);
    });
  });
  await new Promise(resolve => proxy.listen(0, "127.0.0.1", resolve));
  return {
    appends, blocked, held, origin: "http://127.0.0.1:" + proxy.address().port,
    close() {
      for (const stream of streams) stream.destroy();
      proxy.closeAllConnections();
      return new Promise(resolve => proxy.close(resolve));
    },
  };
}
let native, relay, transport
try {
  transport = await browserTransport();
  const first = await createPage(await browser.newContext(), transport.origin)
  await first.bringToFront();
  await activate(first, "Enable sync", true)
  await enter(first, "Master password", password)
  await activate(first, "Create Vault", true)
  const createdReply = await first.waitForFunction(() => {
    const command = window.fixtureCommands.find(entry => entry.kind === "create-cloud");
    return command && window.fixtureReplies.find(entry => entry.request === command.request);
  }).then(handle => handle.jsonValue()).catch(async error => {
    console.error("Create Vault controls", await first.locator("#a11y").textContent());
    console.error("Create Vault commands", await first.evaluate(() => window.fixtureCommands.map(({ kind }) => kind)));
    throw error;
  });
  if (createdReply.error) throw new Error(createdReply.error);
  const created = createdReply.result;
  assert.equal(created.cloud, true);
  assert.equal(created.unlocked, true);
  await control(first, "New Item").waitFor({ state: "attached", timeout: 30000 });
  const vaultRoute = "/v1/vaults/" + created.id;
  const pullPath = vaultRoute + "/pull";
  let releasePull;
  let startedPull;
  const reachedNetwork = new Promise(resolve => { startedPull = resolve });
  const waitForRelease = new Promise(resolve => { releasePull = resolve });
  transport.held.set(pullPath, () => { startedPull(); return waitForRelease });
  await first.screenshot({ path: "f018-ready.png" });
  try {
    await activate(first, "Sync Now");
    const syncing = control(first, "Syncing…");
    let deadline;
    try {
      await Promise.race([reachedNetwork, new Promise((_, fail) => {
        deadline = setTimeout(() => fail(new Error("Sync request did not reach pull gate")), 10000);
      })]);
    } finally { clearTimeout(deadline); }
    await syncing.waitFor({state: "attached", timeout: 15000});
    assert.equal(await syncing.evaluate(el => el.disabled || el.getAttribute("aria-disabled") === "true"), true);
    await first.screenshot({ path: "f018-syncing.png" });
    transport.blocked.add(pullPath);
  } finally {
    releasePull();
    transport.held.delete(pullPath);
  }
  await control(first, "Retry Sync").waitFor({state: "attached", timeout: 15000});
  await first.screenshot({ path: "f018-offline.png" });
  transport.blocked.delete(pullPath);
  await activate(first, "Retry Sync");
  await control(first, "Sync Now").waitFor({state: "attached", timeout: 15000});
  console.log("F018: Sync Now → disabled Syncing → Retry Sync → Sync Now");

} finally {
  native?.kill()
  relay?.closeAllConnections()
  await browser.close()
  if (transport) await transport.close()
  if (relay) await new Promise(resolve => relay.close(resolve))
  await rm(cliRoot, { recursive: true, force: true })
}
