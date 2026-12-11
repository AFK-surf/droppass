import { createServer } from "node:http"
import { readFile } from "node:fs/promises"
import { createRequire } from "node:module"
import { resolve } from "node:path"

const { chromium } = createRequire(resolve("old/web/package.json"))("playwright")
const files = {
  "/": ["index.html", "text/html"],
  "/boot.mjs": ["boot.mjs", "text/javascript"],
  "/browser-host.mjs": ["browser-host.mjs", "text/javascript"],
  "/host.js": ["host.js", "text/javascript"],
  "/pion_host_bridge.mjs": ["pion_host_bridge.mjs", "text/javascript"],
  "/pion_wasm_rt_web.min.mjs": ["pion_wasm_rt_web.min.mjs", "text/javascript"],
  "/droppass_web.wasm": ["droppass_web.wasm", "application/wasm"],
  "/vault-sync.mjs": ["vault-sync.mjs", "text/javascript"],
  "/vault-worker.mjs": ["vault-worker.mjs", "text/javascript"],
  "/encrypted-store.mjs": ["encrypted-store.mjs", "text/javascript"],
  "/droppass_web_crypto.wasm": ["droppass_web_crypto.wasm", "application/wasm"],
  "/inter.woff2": ["inter.woff2", "font/woff2"],
}
const source = await readFile("new/server/src/droppass/web_http.gleam", "utf8")
const policy = source.match(/^const content_security_policy = "([^"]+)"/m)[1]
const server = createServer(async (request, response) => {
  const asset = files[new URL(request.url, "http://localhost").pathname]
  if (!asset) { response.writeHead(404).end(); return }
  const bytes = await readFile(resolve(process.env.DROPPASS_WEB_ASSETS || "pr7-web-entry", asset[0]))
  response.writeHead(200, {
    "Content-Type": asset[1],
    "Content-Security-Policy": policy,
    "X-Content-Type-Options": "nosniff",
  }).end(bytes)
})
await new Promise(resolve => server.listen(0, "127.0.0.1", resolve))
function control(page, name) {
  return page.locator(`#a11y [aria-label="${name}"]`).first()
}
async function activate(page, name) {
  const button = control(page, name)
  await button.waitFor({ state: "attached", timeout: 60000 })
  await page.waitForFunction(name => {
    const element = document.querySelector(`#a11y [aria-label="${CSS.escape(name)}"]`);
    return element && !element.disabled && element.getAttribute("aria-disabled") !== "true";
  }, name);
  await button.evaluate(el => el.click())
  await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
}
async function enter(page, label, value, replace = false) {
  const field = control(page, label)
  await field.waitFor({ state: "attached", timeout: 60000 })
  // Re-focus the accessibility control even if the browser moved focus to it
  // while mirroring an earlier canvas frame.
  await page.bringToFront()
  await field.evaluate(element => { element.blur(); element.focus() })
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, { timeout: 2000 }).catch(async () => {
    const rect = await field.boundingBox();
    if (rect) await page.mouse.click(rect.x + rect.width / 2, rect.y + rect.height / 2)
  })
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, {
    polling: 50, timeout: 60000,
  }).catch(async error => {
    const focused = await page.evaluate(() => document.activeElement?.id);
    throw new Error(`Browser IME did not focus for ${label} (active element: ${focused || "none"})`, { cause: error });
  })
  if (replace) await page.keyboard.press(process.platform === "darwin" ? "Meta+A" : "Control+A")
  await page.keyboard.insertText(value)
}

let browser
try {
  browser = await chromium.launch({ executablePath: process.argv[2], args: ["--use-angle=swiftshader", "--enable-unsafe-swiftshader"] })
  const context = await browser.newContext({ viewport: { width: 1280, height: 900 }, acceptDownloads: true })
  const page = await context.newPage()
  page.setDefaultTimeout(120000)
  await page.addInitScript(() => {
    window.fixtureItems = [];
    for (const type of ["Worker", "SharedWorker"]) {
      const Native = window[type]
      window[type] = class extends Native {
        constructor(...args) {
          super(...args)
          const port = this.port || this
          this.addEventListener("error", error => console.error("Fixture vault worker failed", error.message))
          port.addEventListener("message", ({ data }) => {
            if (data.error) { window.fixtureError = data.error; console.error("Fixture vault command failed", data.error) }
            else if (data.result?.destination === "detail") window.fixtureDetail = data.result.field;
            else if (data.result?.items) window.fixtureItems = data.result.items.map(({name, method}) => ({name, method}));
          })
        }
      }
    }
  })
  page.on("console", message => { if (message.type() === "error") console.error(message.text()) })
  page.on("pageerror", error => console.error(error.message))
  page.on("requestfailed", request => console.error(request.url(), request.failure()))
  await page.goto(`http://127.0.0.1:${server.address().port}/`)
  await page.waitForFunction(() => window.__invarReady || window.__bootError, null, { timeout: 120000 })
  await control(page, "Create Vault").waitFor({ state: "attached" });
  if (!await control(page, "Master password").count()) {
    await page.mouse.click(850, 398);
  }
  if (await page.evaluate(() => document.activeElement?.id === "ime-pw")) {
    await page.keyboard.insertText("fixture-vault-password");
  } else {
    await enter(page, "Master password", "fixture-vault-password");
  }
  await activate(page, "Create Vault")
  await control(page, "New Item").waitFor({ state: "attached", timeout: 120000 })
  console.log("Synthetic local vault created")
  await activate(page, "New Item")
  await activate(page, "GitHub")
  await activate(page, "Account Login")
  await enter(page, "Item name", "Fixture GitHub account", true)
  await enter(page, "Enter Username", "lin@example.com")
  await enter(page, "Enter password", "fixture-account-password")
  await activate(page, "Save")
  await page.waitForFunction(() => window.fixtureItems.some(item => item.name === "Fixture GitHub account" && !item.method), null, { timeout: 60000 })
  await activate(page, "Fixture GitHub account")
  await control(page, "Edit").waitFor({ state: "attached" })
  console.log("Manual GitHub Account Login saved")
  const output = resolve(process.argv[3])
  async function frames() {
    await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
  }
  await page.screenshot({ path: output + "/password-before.png" })
  await activate(page, "Reveal or hide Password")
  await page.waitForFunction(() => window.fixtureDetail === "fixture-account-password")
  await frames()
  await page.screenshot({ path: output + "/password-revealed.png" })
  await activate(page, "Reveal or hide Password")
  await frames()
  await page.screenshot({ path: output + "/password-hidden.png" })
  console.log("F026 collected masked, revealed and re-masked app frames")

  const element = (role, name) => page.locator(`#a11y [role="${role}"][aria-label="${name}"]`).first()
  async function escapeCloses(panel, name) {
    await panel.waitFor({ state: "attached", timeout: 15000 })
    await page.keyboard.press("Escape")
    await panel.waitFor({ state: "detached", timeout: 15000 })
    console.log("F024 Escape closed " + name)
  }
  await activate(page, "Setup Agent")
  await escapeCloses(element("dialog", "Connect an AI agent"), "Setup Agent")
  await activate(page, "Agents")
  await escapeCloses(control(page, "Refresh"), "Agents")
  await activate(page, "Settings")
  await activate(page, "Manage Vaults")
  await escapeCloses(element("dialog", "Manage Vaults"), "Manage Vaults")
  await page.keyboard.press("Escape")
  await activate(page, "All Items")
  await page.setViewportSize({ width: 390, height: 844 })
  await activate(page, "Back to list")
  await activate(page, "Collections")
  await escapeCloses(element("dialog", "Collections & tools"), "compact Collections")
  await activate(page, "New Item")
  await escapeCloses(element("dialog", "New Secret"), "New Secret")
} catch (error) {
  if (browser) {
    const page = browser.contexts()[0]?.pages()[0]
    if (page) console.error(JSON.stringify(await page.evaluate(() => ({ items: window.fixtureItems, error: window.fixtureError, labels: [...document.querySelectorAll("#a11y [aria-label]")].map(el => el.getAttribute("aria-label")) }))))
  }
  throw error
} finally {
  await browser?.close()
  await new Promise(resolve => server.close(resolve))
}
