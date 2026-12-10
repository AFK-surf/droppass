import assert from "node:assert/strict"
import { randomBytes } from "node:crypto"
import { spawn, execFile } from "node:child_process"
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
async function activate(page, name) {
  const button = control(page, name)
  await button.waitFor({ state: "attached", timeout: 15000 })
  await page.waitForFunction(name => {
    const element = document.querySelector(`#a11y [aria-label="${CSS.escape(name)}"]`);
    return element && !element.disabled && element.getAttribute("aria-disabled") !== "true";
  }, name);
  await button.evaluate(el => el.click())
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
async function createPage(context) {
  const page = await context.newPage()
  await page.addInitScript(() => {
    const NativeWorker = window.Worker
    window.fixtureRequestId = -100000
    window.fixtureEvents = []
    window.fixtureReplies = []
    window.fixtureCommands = []
    window.Worker = class extends NativeWorker {
      postMessage(message, ...args) {
        window.fixtureCommands.push({ kind: message.kind, id: message.id, request: message.request, name: message.draft?.name })
        return super.postMessage(message, ...args)
      }
      constructor(url, options) {
        super(url, options)
        if (String(url).endsWith("vault-worker.mjs")) {
          window.fixtureVaultWorker = this
          this.addEventListener("message", ({ data }) => {
            if (data.event) window.fixtureEvents.push(data)
            if (data.request) window.fixtureReplies.push(data)
          })
        }
      }
    }
  })
  const response = await page.goto(origin + "/")
  assert.match(response.headers()["content-security-policy"], /script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'/)
  await page.waitForFunction(() => window.__invarReady || window.__bootError)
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
let native
try {
  const first = await createPage(await browser.newContext())
  await first.bringToFront();
  await activate(first, "Enable sync")
  await enter(first, "Master password", password)
  await activate(first, "Create Vault")
  const createdReply = await (await first.waitForFunction(() => {
    const command = window.fixtureCommands.find(entry => entry.kind === "create-cloud");
    return command && window.fixtureReplies.find(entry => entry.request === command.request);
  })).jsonValue().catch(async error => {
    console.error("Create Vault controls", await first.locator("#a11y").textContent());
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
  const append = first.context().waitForEvent("request", {
    predicate: request => request.url() === origin + "/v1/vaults/" + created.id + "/append",
    timeout: 30000,
  });
  append.catch(() => {});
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
  const { authorization } = await (await append).allHeaders();
  assert.ok(authorization?.startsWith("Bearer "), "fixture append omitted vault authentication");
  const vaultPath = origin + "/v1/vaults/" + created.id;
  const snapshot = await first.request.post(vaultPath + "/compact", {
    headers: { authorization }, data: { snapshot: randomBytes(16).toString("hex") },
  });
  assert.equal(snapshot.status(), 200, "MinIO-backed vault compaction");
  const compacted = await first.request.get(vaultPath + "/pull?after=0", { headers: { authorization } });
  assert.equal(compacted.status(), 200);
  assert.ok((await compacted.json()).snapshot, "second browser must begin from a compacted snapshot");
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
  await promisify(execFile)(cli, ["connect", created.id, "--backend", origin, "--agent-name", "Browser Fixture CLI", "--agent-description", "Verifies browser remote approval"], { env })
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

  await rpc(second, "unlock", { password });
  const pullURL = url => url.origin === new URL(origin).origin && url.pathname === "/v1/vaults/" + created.id + "/pull";
  const appendURL = new URL(vaultPath + "/append").href;
  const disconnected = route => route.abort("internetdisconnected");
  const localName = "Offline browser change";
  const remoteName = "Peer change compacted into snapshot";
  await first.context().route(pullURL, disconnected);
  await first.context().route(appendURL, disconnected);
  const local = await rpc(first, "save", { draft: { name: localName, fields: [] } }, { allowSyncError: true });
  assert.ok(local.syncError);
  assert.ok(local.items.some(item => item.name === localName));
  await rpc(second, "save", { draft: { name: remoteName, fields: [] } });
  const peerSnapshot = await second.request.post(vaultPath + "/compact", {
    headers: { authorization }, data: { snapshot: randomBytes(16).toString("hex") },
  });
  assert.equal(peerSnapshot.status(), 200, "compact the peer change while the first browser is offline");
  await first.context().unroute(pullURL, disconnected);
  // Keep append blocked so a subsequent re-read of the server cannot hide a lost local edit.
  const replayed = await rpc(first, "sync", {}, { allowSyncError: true });
  assert.ok(replayed.syncError, "append remained disconnected after restoring the snapshot");
  assert.ok(replayed.items.some(item => item.name === remoteName), "apply the newer remote snapshot");
  assert.ok(replayed.items.some(item => item.name === localName), "replay the unacknowledged local outbox");
  await first.context().unroute(appendURL, disconnected);
  await rpc(first, "sync");
  const converged = await rpc(second, "sync");
  assert.ok(converged.items.some(item => item.name === localName));
  console.log("Browser replayed an offline operation over a MinIO snapshot and later synchronized it");

  const localPage = await createPage(await browser.newContext());
  const localVault = await rpc(localPage, "create", { password });
  const localDraft = value => ({
    name: "Local vault item", fields: [{ key: "password", kind: "password", label: "Password", value }],
  });
  const localEntry = (await rpc(localPage, "save", { draft: localDraft("retired-fixture-value") })).items[0];
  await rpc(localPage, "save", { id: localEntry.id, draft: localDraft("current-fixture-value") });
  const localPath = origin + "/v1/vaults/" + localVault.id;
  const firstCloudAppend = localPage.context().waitForEvent("request", {
    predicate: request => request.url() === localPath + "/append", timeout: 30000,
  });
  firstCloudAppend.catch(() => {});
  const attached = await rpc(localPage, "enable-sync");
  assert.equal(attached.cloud, true);
  const localHeaders = await (await firstCloudAppend).allHeaders();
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
} finally {
  native?.kill()
  await browser.close()
  await rm(cliRoot, { recursive: true, force: true })
}
