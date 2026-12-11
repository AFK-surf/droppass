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
  await context.addInitScript(() => {
    window.fixtureItems = [];
    for (const type of ["Worker", "SharedWorker"]) {
      const Native = window[type]
      window[type] = class extends Native {
        constructor(...args) {
          super(...args)
          const port = this.port || this
          const send = port.postMessage.bind(port)
          port.postMessage = (data, ...args) => {
            if (data?.kind === "touch") window.fixtureTouches = (window.fixtureTouches ?? 0) + 1
            return send(data, ...args)
          }
          this.addEventListener("error", error => console.error("Fixture vault worker failed", error.message))
          port.addEventListener("message", ({ data }) => {
            if (data.error) { window.fixtureError = data.error; console.error("Fixture vault command failed", data.error) }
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
  const sibling = await context.newPage()
  await sibling.goto(page.url())
  await control(sibling, "New Item").waitFor({ state: "attached", timeout: 120000 })
  const started = Date.now()
  await new Promise(resolve => setTimeout(resolve, 45000))
  await sibling.bringToFront()
  const before = await sibling.evaluate(() => window.fixtureTouches ?? 0)
  await activate(sibling, "Settings")
  await control(sibling, "Default sync server URL").waitFor({ state: "attached", timeout: 15000 })
  await sibling.keyboard.press("Escape")
  await control(sibling, "Default sync server URL").waitFor({ state: "detached", timeout: 15000 })
  await sibling.waitForFunction(before => (window.fixtureTouches ?? 0) > before, before, { timeout: 15000 })
  const activity = Date.now()
  console.log("Real Escape key dismissed Settings and emitted touch from the second tab")
  const locked = tab => control(tab, "Unlock with Password").waitFor({ state: "attached", timeout: 390000 })
  await Promise.all([locked(page), locked(sibling)])
  const elapsed = Math.round((Date.now() - activity) / 1000)
  if (elapsed < 285) throw new Error("Second-tab activity did not reset the shared idle deadline: " + elapsed)
  console.log("Both tabs locked " + elapsed + " seconds after activity in the second tab (activity " + Math.round((activity - started) / 1000) + " seconds into the idle interval)")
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
