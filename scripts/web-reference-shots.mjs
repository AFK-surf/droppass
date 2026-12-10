import assert from "node:assert/strict"
import { mkdir, readFile, writeFile } from "node:fs/promises"
import { createServer } from "node:http"
import { createRequire } from "node:module"
import { resolve, extname } from "node:path"

const [assetDirectory, outputDirectory, executablePath, onlyTheme, onlyLayout, onlyState] = process.argv.slice(2)
if (!assetDirectory || !outputDirectory || !executablePath) {
  throw new Error("Usage: node scripts/web-reference-shots.mjs <built-reference-assets> <output> <chromium> [theme] [layout] [state]")
}
const { chromium } = createRequire(import.meta.url)(process.env.DROPPASS_PLAYWRIGHT_PACKAGE || "playwright")
const assets = resolve(assetDirectory)
const output = resolve(outputDirectory)
const original = await readFile(resolve(assets, "index.html"), "utf8")
const modules = [...original.matchAll(/<script\s+type="module"\s*>(.*?)<\/script>/gs)]
assert.equal(modules.length, 1)
const html = original.replace(modules[0][0], '<script type="module" src="./reference-boot.mjs"></script>')
const fixture = `
const originalEnv = globalThis.__mbhost.env;
const originalPost = globalThis.__mbhost.post;
globalThis.__mbhost.post = (channel, value, bytes) => {
  if (channel === "droppass:reference-ready") { globalThis.__referenceReady = value; return; }
  return originalPost(channel, value, bytes);
};
const query = new URLSearchParams(location.search);
const now = Date.now();
globalThis.__mbhost.env = (name) => {
  if (name === "droppass:reference-state") return query.get("state") || "";
  if (name === "droppass:reference-compact") return query.get("compact") === "yes" ? "yes" : "no";
  if (name === "droppass:now-milliseconds") return String(now);
  if (name === "droppass:confirm-delete") return globalThis.confirm("This will permanently delete this secret. This action cannot be undone.") ? "yes" : "no";
  return originalEnv(name);
};
`
const routes = new Map([["/", html], ["/reference-boot.mjs", fixture + modules[0][1]]])
const mime = { ".html": "text/html", ".mjs": "text/javascript", ".js": "text/javascript",
  ".wasm": "application/wasm", ".woff2": "font/woff2" }
const server = createServer(async (request, response) => {
  const path = new URL(request.url, "http://localhost").pathname
  if (!routes.has(path) && !/^\/[a-zA-Z0-9_.-]+$/.test(path)) { response.writeHead(404).end(); return }
  try {
    const data = routes.get(path) ?? await readFile(resolve(assets, "." + path))
    response.writeHead(200, {
      "Content-Type": path === "/" ? "text/html" : mime[extname(path)] || "application/octet-stream",
      "Content-Security-Policy": "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src 'self' data:",
    }).end(data)
  } catch { response.writeHead(404).end() }
})
await new Promise(resolve => server.listen(0, "127.0.0.1", resolve))
const origin = `http://127.0.0.1:${server.address().port}`
const states = [
  "create-vault", "locked-vault", "empty-vault", "items", "item-detail", "item-edit",
  "agents", "agents-populated", "settings", "vault-manager", "setup-agent",
  "authorization", "authorization-choice", "authorization-details", "service-picker",
  "service-method", "add-account", "add-custom", "field-menu", "trash-detail",
  "danger-zone", "create-form", "connect-form", "favorites", "tags", "trash",
  "collections", "delete-confirmation",
]
const frame = page => page.evaluate(() => new Promise(resolve =>
  requestAnimationFrame(() => requestAnimationFrame(resolve))))
const control = (page, label) => page.locator(`#a11y [aria-label="${label}"]`).first()
async function click(page, label) {
  const node = control(page, label)
  await node.waitFor({ state: "attached", timeout: 5000 })
  await node.evaluate(el => el.click())
  await frame(page)
}
async function enter(page, text, replace = false) {
  const field = control(page, "Item name")
  await field.focus()
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, { timeout: 5000 })
  if (replace) await page.keyboard.press(process.platform === "darwin" ? "Meta+A" : "Control+A")
  await page.keyboard.insertText(text)
  await frame(page)
}
const browse = compact => compact ? ["Collections"] : []
async function drive(page, state, compact, width, height) {
  switch (state) {
    case "items": await click(page, "Example workspace"); if (compact) await click(page, "Back to list"); break
    case "item-detail": await click(page, "Example workspace"); break
    case "item-edit": await click(page, "Example workspace"); await click(page, "Edit"); break
    case "collections":
      await click(page, "Example workspace"); await click(page, "Back to list"); await click(page, "Collections"); break
    case "favorites":
    case "tags":
    case "trash":
    case "trash-detail":
    case "delete-confirmation":
      for (const label of browse(compact)) await click(page, label)
      await click(page, ({ favorites: "Favorites", tags: "Example tag" })[state] || "Trash")
      if (state === "trash-detail" || state === "delete-confirmation") await click(page, "Example workspace")
      break
    case "setup-agent":
      if (compact) { await click(page, "Collections"); await click(page, "Setup Agent") }
      break
    case "create-form": await click(page, "Create New Vault"); break
    case "connect-form": await click(page, "Connect Vault"); break
    case "authorization-details": await click(page, "More details"); break
    case "service-picker":
    case "service-method":
    case "add-account":
    case "add-custom":
    case "field-menu":
      await click(page, "New Item")
      if (state === "service-method" || state === "add-account") await click(page, "GitHub")
      if (state === "add-account") { await click(page, "Account Login"); await enter(page, "GitHub Login", true) }
      if (state === "add-custom" || state === "field-menu") {
        await page.mouse.move(width / 2, height / 2); await page.mouse.wheel(0,1200); await frame(page)
        await click(page, "Custom");
        if (state === "field-menu") await enter(page, "Example workspace", true)
      }
      if (state === "field-menu") await click(page, "add another field")
      break
    case "danger-zone":
      await page.mouse.move(width * 0.7,height / 2); await page.mouse.wheel(0,900); await frame(page); break
    case "create-vault":
    case "locked-vault":
      await control(page, "Master password").waitFor({ state: "attached" })
      break
  }
}
const dialogs = []
let browser
let failed = 0
try {
  browser = await chromium.launch({ executablePath, args: ["--use-angle=swiftshader", "--enable-unsafe-swiftshader"] })
  await mkdir(output, { recursive: true })
  for (const colorScheme of (onlyTheme ? [onlyTheme] : ["light", "dark"])) {
    for (const [layout, width, height] of [["wide",1280,900],["compact",390,844]]) {
      if (onlyLayout && layout !== onlyLayout) continue
      const context = await browser.newContext({ colorScheme, viewport: {width,height}, deviceScaleFactor: 2, reducedMotion:"reduce" })
      const page = await context.newPage()
      const capture = await context.newCDPSession(page)
      try {
        const first = onlyState || states[0];
        await page.goto(`${origin}/?state=${first}&compact=${layout === "compact" ? "yes" : "no"}`)
        await page.waitForFunction(() => window.__invarReady || window.__bootError, null, {timeout: 30000})
        assert.equal(await page.evaluate(() => window.__bootError), undefined)
        for (const state of (onlyState ? [onlyState] : states)) {
          if (state === "collections" && layout === "wide") continue
          try {
            if (state !== first) await page.evaluate(state => window.__mbhost.post("droppass:reference-state", state), state)
            await page.waitForFunction(state => window.__referenceReady === state, state, {timeout: 5000})
            await frame(page)
            await drive(page,state,layout === "compact",width,height)
            await page.mouse.move(width-1,height-1)
            const shot = await capture.send("Page.captureScreenshot", {format:"png",fromSurface:true,captureBeyondViewport:false})
            await writeFile(resolve(output,`${colorScheme}-${layout}-${state}.png`),Buffer.from(shot.data,"base64"))
            if (state === "delete-confirmation") {
              const confirmed = page.waitForEvent("dialog", {timeout:5000})
              await control(page,"Delete Forever").evaluate(el => { setTimeout(() => el.click(),0) })
              const dialog = await confirmed
              assert.equal(dialog.type(), "confirm")
              dialogs.push({colorScheme,layout,message:dialog.message()})
              await dialog.dismiss()
            }
            console.log(colorScheme,layout,state)
          } catch (error) {
            failed++
            console.error(colorScheme,layout,state,error.message.split("\n")[0],await page.locator("#a11y").textContent({timeout:750}).catch(()=>""))
          }
        }
      } finally { await context.close() }
    }
  }
} finally {
  await browser?.close()
  await new Promise(resolve => server.close(resolve))
  await writeFile(resolve(output,"native-dialogs.json"),JSON.stringify(dialogs,null,2))
}
process.exitCode = failed > 0 ? 1 : 0
