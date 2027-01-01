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
  const streams = new Set();
  const proxy = createServer(async (incoming, outgoing) => {
    const target = new URL(incoming.url, origin);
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
    appends, blocked, origin: "http://127.0.0.1:" + proxy.address().port,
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
  const authentication = verifySocketAuthentication(first, created.id);
  authentication.catch(() => {});
  await activate(first, "New Item")
  await activate(first, "GitHub")
  await activate(first, "Account Login")
  await enter(first, "Item name", "Browser fixture item", true)
  await enter(first, "Enter password", "browser-fixture-only")
  await activate(first, "Save")
  const added = await (await first.waitForFunction(() =>
    window.fixtureReplies.find(({ result }) => result?.items?.some(item => item.name === "Browser fixture item"))?.result
  )).jsonValue().catch(async error => {
    console.error(await first.evaluate(() => ({
      commands: window.fixtureCommands.map(({ kind, name }) => ({ kind, name })),
      errors: window.fixtureReplies.filter(reply => reply.error).map(reply => reply.error),
      items: window.fixtureReplies.flatMap(reply => reply.result?.items?.map(item => item.name) || []).slice(-5),
    })))
    throw error
  })
  assert.equal(added.items.length, 1)
  const item = added.items[0]
  console.log("Browser created cloud vault and appended an encrypted item")
  const sibling = await createPage(first.context(), transport.origin);
  await control(sibling, "Browser fixture item").waitFor({ state: "attached", timeout: 15000 });
  const revealsBefore = await sibling.evaluate(() => window.fixtureReplies.filter(reply => reply.result?.field).length);
  assert.equal((await rpc(first, "read", { id: item.id, field: "password" })).field, "browser-fixture-only");
  assert.equal(await sibling.evaluate(() => window.fixtureReplies.filter(reply => reply.result?.field).length), revealsBefore);
  await rpc(first, "lock");
  await sibling.waitForFunction(() => window.fixtureEvents.some(event => event.event === "state" && event.result?.unlocked === false));
  await control(sibling, "Master password").waitFor({ state: "attached", timeout: 15000 });
  await rpc(first, "unlock", { password });
  await control(sibling, "Browser fixture item").waitFor({ state: "attached", timeout: 15000 });
  await sibling.close();
  await first.bringToFront();
  console.log("A second tab shared one unlock and lock state without receiving the first tab’s decrypted field reply");

  const vaultRoute = "/v1/vaults/" + created.id;
  const { authorization } = transport.appends.find(append => append.path === vaultRoute + "/append");
  assert.ok(authorization?.startsWith("Bearer "), "fixture append omitted vault authentication");
  const vaultPath = origin + "/v1/vaults/" + created.id;
  const snapshot = await first.request.post(vaultPath + "/compact", {
    headers: { authorization }, data: { snapshot: randomBytes(16).toString("hex") },
  });
  assert.equal(snapshot.status(), 200, "MinIO-backed vault compaction");
  const compacted = await first.request.get(vaultPath + "/pull?after=0", { headers: { authorization } });
  assert.equal(compacted.status(), 200);
  const compactedPage = await compacted.json();
  assert.ok(compactedPage.snapshot, "second browser must begin from a compacted snapshot");
  const second = await createPage(await browser.newContext())
  await activate(second, "Connect")
  await enter(second, "Vault ID", created.id)
  await enter(second, "Master password", password)
  await activate(second, "Connect Vault")
  await control(second, "Browser fixture item").waitFor({ state: "attached", timeout: 30000 })
  const revealed = await rpc(second, "read", { id: item.id, field: "password" })
  assert.equal(revealed.field, "browser-fixture-only")
  await rpc(second, "lock")
  console.log("Independent browser context restored metadata from the compacted snapshot and verified the encrypted blob digest")
  const env = { ...process.env, DROPPASS_DATA_DIR: cliRoot }
  const { agent_code: issuedCode } = await rpc(first, "agent-code")
  assert.ok(issuedCode?.code, "expected registration code from web worker")
  await promisify(execFile)(cli, ["connect", created.id, "--backend", origin, "--code", issuedCode.code, "--agent-name", "Browser Fixture CLI", "--agent-description", "Verifies browser remote approval"], { env })
  native = spawn(cli, ["get", "--id", item.id, "--fields", "password", "--json"], { env })
  let stdout = "", stderr = ""
  native.stdout.on("data", bytes => { stdout += bytes })
  native.stderr.on("data", bytes => { stderr += bytes })
  const exited = new Promise(resolve => native.on("close", resolve))
  const promptHandle = await first.waitForFunction(() => window.fixtureEvents.find(event => event.event === "prompt"))
  const { prompt } = await promptHandle.jsonValue()
  assert.equal(prompt.agent, "Browser Fixture CLI")
  assert.equal(prompt.requested, item.id)
  await first.bringToFront()
  const approvalButton = control(first, "Allow")
  try {
    await approvalButton.waitFor({ state: "attached", timeout: 10000 })
  } catch (error) {
    console.error("Approval page controls:", await first.locator("#a11y").textContent())
    if (process.env.DROPPASS_APPROVAL_SCREENSHOT) await first.screenshot({ path: process.env.DROPPASS_APPROVAL_SCREENSHOT })
    throw error
  }
  if (process.env.DROPPASS_APPROVAL_SCREENSHOT) await first.screenshot({ path: process.env.DROPPASS_APPROVAL_SCREENSHOT })
  await activate(first, "Allow")
  const decision = await (await first.waitForFunction(id =>
    window.fixtureCommands.find(command => command.kind === "decide" && command.id === id),
    prompt.id, { timeout: 10000 })).jsonValue()
  const reply = await (await first.waitForFunction(request =>
    window.fixtureReplies.find(reply => reply.request === request), decision.request, { timeout: 15000 })).jsonValue()
  assert.equal(reply.error, undefined)
  assert.equal(await exited, 0, stderr)
  assert.equal(JSON.parse(stdout).password, "browser-fixture-only")
  await authentication;
  console.log("Native CLI verified the encrypted browser approval and read the requested credential")
  const before = await first.evaluate(() => window.fixtureEvents.filter(event => event.event === "prompt").length);
  const repeated = await promisify(execFile)(cli, ["get", "--id", item.id, "--fields", "password", "--json"], { env });
  assert.equal(JSON.parse(repeated.stdout).password, "browser-fixture-only");
  assert.equal(await first.evaluate(() => window.fixtureEvents.filter(event => event.event === "prompt").length), before);
  const grants = (await rpc(first, "grant-list")).authorizations;
  assert.equal(grants.length, 1);
  assert.equal(grants[0].item, item.id);
  assert.deepEqual((await rpc(first, "grant-revoke", { id: grants[0].id })).authorizations, []);
  console.log("Browser reused the stored scoped authorization and removed it on revoke");

  let brokenReceives = 0;
  let relayRequests = 0;
  relay = createServer((incoming, outgoing) => {
    relayRequests++;
    if (incoming.url.endsWith("/receive") && brokenReceives < 3) {
      brokenReceives++;
      incoming.socket.destroy();
      return;
    }
    const target = new URL(incoming.url, origin);
    const upstream = httpRequest(target, { method: incoming.method, headers: incoming.headers }, response => {
      outgoing.writeHead(response.statusCode, response.headers);
      response.pipe(outgoing);
    });
    upstream.on("error", () => outgoing.destroy());
    incoming.pipe(upstream);
  });
  await new Promise(resolve => relay.listen(0, "127.0.0.1", resolve));
  const relayURL = "http://127.0.0.1:" + relay.address().port;
  const cliCall = promisify(execFile);
  await cliCall(cli, ["connect", created.id, "--backend", relayURL, "--agent-name", "Browser Fixture CLI", "--agent-description", "Verifies browser remote metadata approval"], { env });
  const beforeStatus = relayRequests;
  const status = JSON.parse((await cliCall(cli, ["status", "--json"], { env })).stdout);
  assert.deepEqual(status, {connected: true, mode: "remote", backend_url: relayURL, vault_id: created.id});
  assert.equal(relayRequests, beforeStatus, "remote status must use only local configuration");
  const browse = cliCall(cli, ["list", "--json", "--provider", "github"], { env });
  browse.catch(() => {});
  await first.waitForFunction(() => window.fixtureEvents.filter(event => event.event === "prompt").length > 1);
  await first.bringToFront();
  await activate(first, "Allow");
  const listing = JSON.parse((await browse).stdout);
  assert.equal(brokenReceives, 3, "CLI reconnected beyond the first receive disconnect");
  assert.equal(listing.type, "list_secrets_result");
  assert.equal(listing.total, 1);
  assert.equal(listing.secrets[0].id, item.id);
  const search = JSON.parse((await cliCall(cli, ["search", "Browser fixture", "--provider", "github", "--json"], { env })).stdout);
  assert.equal(search.secrets[0].id, item.id);
  assert.equal(await first.evaluate(() => window.fixtureEvents.filter(event => event.event === "prompt").length), 2);
  const filtered = [
    ["list", "--provider", "github", "--limit", "1", "--offset", "1"],
    ["list", "--provider", "github", "--tags", "nonexistent-tag"],
    ["search", "Browser fixture", "--provider", "github", "--limit", "1", "--page", "2"],
    ["search", "Browser fixture", "--provider", "github", "--tags", "nonexistent-tag"],
  ];
  for (const args of filtered) {
    const result = JSON.parse((await cliCall(cli, [...args, "--json"], { env })).stdout);
    assert.equal(result.status, "ok", args.join(" "));
    assert.equal(result.total, args.includes("--tags") ? 0 : 1, args.join(" "));
    assert.equal(Object.hasOwn(result, "secrets"), false, args.join(" "));
  }
  console.log("Packaged remote status JSON, tag filters and list/search pagination passed");
  console.log("Browser approved CLI metadata listing, search reused the grant, and receive recovered from three disconnects");

  await rpc(second, "unlock", { password });
  const pullPath = vaultRoute + "/pull";
  const appendPath = vaultRoute + "/append";
  const localName = "Offline browser change";
  const remoteName = "Peer change compacted into snapshot";
  transport.blocked.add(pullPath);
  transport.blocked.add(appendPath);
  const local = await rpc(first, "save", { draft: { name: localName, fields: [] } }, { allowSyncError: true });
  assert.ok(local.syncError);
  assert.ok(local.items.some(item => item.name === localName));
  await rpc(second, "save", { draft: { name: remoteName, fields: [] } });
  const peerSnapshot = await second.request.post(vaultPath + "/compact", {
    headers: { authorization }, data: { snapshot: randomBytes(16).toString("hex") },
  });
  assert.equal(peerSnapshot.status(), 200, "compact the peer change while the first browser is offline");
  transport.blocked.delete(pullPath);
  // Keep append blocked so a subsequent re-read of the server cannot hide a lost local edit.
  const replayed = await rpc(first, "sync", {}, { allowSyncError: true });
  assert.ok(replayed.syncError, "append remained disconnected after restoring the snapshot");
  assert.ok(replayed.items.some(item => item.name === remoteName), "apply the newer remote snapshot");
  assert.ok(replayed.items.some(item => item.name === localName), "replay the unacknowledged local outbox");
  const beforeReplay = transport.appends.length;
  transport.blocked.delete(appendPath);
  await rpc(first, "sync");
  const retried = transport.appends.slice(beforeReplay).find(append => append.path === appendPath);
  assert.equal(retried?.body.after, compactedPage.head, "keep the nonzero applied cursor captured when the edit was queued");
  const converged = await rpc(second, "sync");
  assert.ok(converged.items.some(item => item.name === localName));
  console.log("Browser replayed an offline operation over a MinIO snapshot and later synchronized it");

  const localPage = await createPage(await browser.newContext(), transport.origin);
  const localVault = await rpc(localPage, "create", { password });
  const localDraft = value => ({
    name: "Local vault item", fields: [{ key: "password", kind: "password", label: "Password", value }],
  });
  const localEntry = (await rpc(localPage, "save", { draft: localDraft("retired-fixture-value") })).items[0];
  await rpc(localPage, "save", { id: localEntry.id, draft: localDraft("current-fixture-value") });
  const localPath = origin + "/v1/vaults/" + localVault.id;
  const attached = await rpc(localPage, "enable-sync");
  assert.equal(attached.cloud, true);
  const localHeaders = transport.appends.find(append => append.path === "/v1/vaults/" + localVault.id + "/append");
  assert.ok(localHeaders.authorization?.startsWith("Bearer "));
  const joinedLog = await localPage.request.get(localPath + "/pull?after=0", {
    headers: { authorization: localHeaders.authorization },
  });
  assert.equal(joinedLog.status(), 200);
  const { changes } = await joinedLog.json();
  const links = changes.flatMap(batch => batch.mutations).filter(mutation => mutation.blob);
  assert.equal(links.length, 1, "upload only the blob referenced by the current item");
  assert.equal(links[0].record.field, attached.items[0].fields[0].blob);
  console.log("Browser enabled sync for a local vault without publishing a retired encrypted blob");

  await first.bringToFront();
  await activate(first, "Settings");
  await enter(first, created.id, created.id);
  await activate(first, "Delete Vault Everywhere");
  const removal = await (await first.waitForFunction(() => {
    const command = window.fixtureCommands.find(entry => entry.kind === "delete-remote");
    return command && window.fixtureReplies.find(entry => entry.request === command.request);
  })).jsonValue();
  assert.equal(removal.error, undefined);
  assert.equal(removal.result.unlocked, false);
  const peerAfterDeletion = await rpc(second, "sync", {}, { allowSyncError: true });
  assert.match(peerAfterDeletion.syncError, /vault.*(not found|deleted)/i);
  console.log("Browser deleted the vault everywhere and the second device reported the removed cloud vault");

} finally {
  native?.kill()
  relay?.closeAllConnections()
  await browser.close()
  if (transport) await transport.close()
  if (relay) await new Promise(resolve => relay.close(resolve))
  await rm(cliRoot, { recursive: true, force: true })
}
