import { mkdir, readFile } from "node:fs/promises"
import { createRequire } from "node:module"
import { resolve } from "node:path"
import { pathToFileURL } from "node:url"

const [workspace, output, executablePath] = process.argv.slice(2)
const old = resolve(workspace, "old/web")
const require = createRequire(resolve(old, "package.json"))
const { chromium } = require("playwright")
const { transformSync } = require("esbuild")
async function readCatalog(file) {
  const source = await readFile(resolve(old, "src/common", file), "utf8")
  const { code } = transformSync(source, { loader: "ts", format: "esm" })
  return import("data:text/javascript;base64," + Buffer.from(code).toString("base64"))
}
const { AUTH_METHOD_CATALOG } = await readCatalog("auth-method-catalog.ts")
const { getServiceInfo } = await readCatalog("service-catalog.ts")
const { createServer } = await import(pathToFileURL(require.resolve("vite").replace("index.cjs", "dist/node/index.js")))
const { default: react } = await import(pathToFileURL(require.resolve("@vitejs/plugin-react")))
const vite = await createServer({
  root: old, configFile: false, plugins: [react()],
  resolve: { alias: { "@common": resolve(old, "src/common") } },
  server: { host: "127.0.0.1", port: 0 },
})
await vite.listen()
const origin = `http://127.0.0.1:${vite.httpServer.address().port}`
let browser
try {
  browser = await chromium.launch({ executablePath })
  await mkdir(output, { recursive: true })
  for (const colorScheme of ["light", "dark"]) {
    for (const [layout, width, height] of [["", 1280, 900], ["compact-", 390, 844]]) {
      const context = await browser.newContext({ colorScheme, viewport: { width, height }, deviceScaleFactor: 2 })
      try {
        await context.route("**/*", route => new URL(route.request().url()).origin === origin ? route.continue() : route.abort())
        await context.route("**/src/common/runtime-profile.ts*", route => route.fulfill({
          contentType: "application/javascript",
          body: `const capabilities = { embeddedBrowserAuth: true, privilegedHttp: true, nativeOauthCallback: true, touchId: false };
            export function getRuntimeProfile() { return { environment: "desktop", capabilities }; }
            export function hasRuntimeCapability(key) { return Boolean(capabilities[key]); }`,
        }))
        const page = await context.newPage()
        const button = name => page.getByRole("button", { name, exact: true })
        await page.goto(origin)
        await page.getByPlaceholder("Master password").fill("ExampleFixturePassword")
        await button("Create Vault").click()
        for (const method of AUTH_METHOD_CATALOG) {
          const filename = `${colorScheme}-${layout}auth-method-${method.id}.png`
          const service = getServiceInfo(method.serviceId).name
          await button("New Item").click()
          await page.locator(".service-card-name").getByText(service, { exact: true }).click()
          const manual = method.id === "generic-manual" || method.id === "website-manual"
          if (method.id !== "generic-manual") {
            const card = page.locator(".service-card-name").getByText(method.name, { exact: true })
            if (method.id !== "website-manual" || await card.count()) await card.click()
          }
          if (manual) {
            await page.getByPlaceholder("Item name").waitFor()
          } else {
            await page.locator(".auth-method-flow").waitFor()
          }
          await page.evaluate(() => document.fonts.ready)
          await page.mouse.move(width - 1, height - 1)
          const path = resolve(output, filename)
          await page.screenshot({ path, animations: "disabled" })
          console.log(colorScheme, layout || "wide", method.id)
          if (manual) {
            await page.reload()
            await page.getByPlaceholder("Master password").fill("ExampleFixturePassword")
            await button("Unlock with Password").click()
            continue
          }
          await page.keyboard.press("Escape")
          if (await page.locator(".auth-method-flow").count()) {
            await button("Cancel").click()
            await page.keyboard.press("Escape")
          }
        }
      } finally {
        await context.close()
      }
    }
  }
} finally {
  await browser?.close()
  await vite.close()
}
