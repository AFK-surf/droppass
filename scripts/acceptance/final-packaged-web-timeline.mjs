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
            else if (data.result?.activity) window.fixtureActivity = data.result.activity.rows
            else if (data.result?.items) window.fixtureItems = data.result.items.map(({name, method, tags, url}) => ({name, method, tags, url}));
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
  await activate(page, "Edit")
  await enter(page, "Item name", "Fixture edited account", true)
  await enter(page, "https://...", "https://example.com", true)
  await enter(page, "tag1, tag2, tag3", "acceptance, edited", true)
  await enter(page, "Enter Username", "test@example.com", true)
  await activate(page, "Save")
  await page.waitForFunction(() => window.fixtureItems.some(item =>
    item.name === "Fixture edited account" && item.url === "https://example.com" &&
      JSON.stringify(item.tags) === JSON.stringify(["acceptance", "edited"])
  ), null, { timeout: 60000 })
  await activate(page, "Fixture edited account")
  await context.grantPermissions(["clipboard-read", "clipboard-write"])
  await activate(page, "Copy Username")
  await page.waitForFunction(async () => await navigator.clipboard.readText() === "test@example.com", null, { timeout: 60000 })
  await page.waitForFunction(() => {
    const rows = window.fixtureActivity ?? []
    return rows.some(row => /creat/i.test(row.action)) && rows.some(row => /updat|edit/i.test(row.action))
  }, null, {timeout: 60000})
  console.log("Item timeline loaded both creation and edit events")
  await activate(page, "acceptance")
  await control(page, "Fixture edited account").waitFor({state: "attached", timeout: 60000})
  await page.setViewportSize({ width: 420, height: 900 })
  await activate(page, "Collections")
  await activate(page, "acceptance")
  await control(page, "Fixture edited account").waitFor({state: "attached", timeout: 60000})
  console.log("Tagged item visible after wide and compact Collections navigation")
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
