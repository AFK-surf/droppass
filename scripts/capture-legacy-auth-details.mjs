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
const { listAuthMethodFieldSchema } = await readCatalog("auth-method-field-schema.ts")
const { createServer } = await import(pathToFileURL(require.resolve("vite").replace("index.cjs", "dist/node/index.js")))
const storageState = {
  cookies: [{ name: "fixture", value: "***", domain: "example.com", path: "/", httpOnly: true }],
  origins: [{ origin: "https://example.com", localStorage: [{ name: "sample", value: "***" }] }],
}
const values = {
  email: "lin@example.com", plan_type: "pro", account_id: "fixture-account", issuer: "https://auth.openai.com",
  client_id: "fixture-client", token_type: "fine-grained", usage_summary: "5h 75% · Weekly 80%",
  primary_used_percent: "25", primary_window_seconds: "18000", secondary_used_percent: "20",
  secondary_window_seconds: "604800", has_credits: "true", credits_balance: "7",
}
function fixtureFields(method) {
  const schema = listAuthMethodFieldSchema(method.id)
  if (!schema.length) return [{ key: "username", label: "Username", type: "string", value: "lin@example.com" }]
  const now = Date.now()
  return schema.map(({ key, label, type, sensitive, hidden }) => {
    const field = { key, label, type, hidden }
    if (sensitive) {
      return { ...field, blob_id: key, preview: type === "website_auth" ? JSON.stringify(storageState) : "fixt...cret" }
    }
    const timed = {
      expires_at: new Date(now + 86_400_000).toISOString(),
      primary_reset_at: new Date(now + 7_200_000).toISOString(),
      secondary_reset_at: new Date(now + 604_800_000).toISOString(),
      last_usage_sync_at: new Date(now).toISOString(),
    }
    return { ...field, value: timed[key] ?? values[key] ?? "Fixture account" }
  })
}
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
        await context.addInitScript(() => {
          let api
          Object.defineProperty(window, "api", {
            configurable: true,
            get: () => api,
            set(value) {
              api = {
                ...value,
                readBlob: async () => ({ data: "fixture-secret" }),
                netFetch: async (url, options) => {
                  const responses = {
                    "https://api.openai.com/v1/models": { data: [{ id: "fixture-model-a" }, { id: "fixture-model-b" }] },
                    "https://api.anthropic.com/v1/models?limit=1000": { data: [{ id: "fixture-model-a" }, { id: "fixture-model-b" }] },
                    "https://api.linear.app/graphql": { data: { viewer: { name: "Fixture account", email: "lin@example.com" }, teams: { nodes: [{ name: "Design" }] } } },
                    "https://api.notion.com/v1/users/me": { name: "Fixture integration", bot: { workspace_name: "Test space" } },
                    "https://api.notion.com/v1/search": { results: [{ id: "fixture-page" }], has_more: false },
                    "https://api.notion.com/v1/users?page_size=1": { results: [] },
                    "https://api.vercel.com/v2/user": { user: { username: "fixture-vercel", email: "lin@example.com" } },
                    "https://api.vercel.com/v5/user/tokens": { tokens: [{ suffix: "secret", scopes: [{ type: "team" }] }] },
                    "https://sentry.io/api/0/auth/": { user: { name: "Fixture Sentry", email: "lin@example.com" }, scopes: ["project:read"] },
                    "https://api.github.com/user": { login: "fixture-user" },
                  }
                  const response = responses[url]
                  const headers = url.includes("api.github.com") ? { "x-oauth-scopes": "repo, read:user" } : {}
                  return { data: { status: response ? 200 : 404, body: JSON.stringify(response ?? {}), headers } }
                },
              }
            },
          })
        })
        const page = await context.newPage()
        const button = name => page.getByRole("button", { name, exact: true })
        await page.goto(origin)
        await page.getByPlaceholder("Master password").fill("ExampleFixturePassword")
        await button("Create Vault").click()
        for (const method of AUTH_METHOD_CATALOG) {
          const input = {
            name: "Fixture account", auth_method: method.id, tags: [], favorite: false,
            url: method.defaultUrl ?? (method.serviceId === "website" ? "https://example.com/login" : ""),
            fields: fixtureFields(method),
          }
          const id = await page.evaluate(async input => {
            const response = await window.api.dispatchAppState({ type: "createSecret", input })
            if (response.error || response.data?.kind !== "secret" || !response.data.value?.id) {
              throw Error(JSON.stringify(response))
            }
            return response.data.value.id
          }, input)
          const entry = page.locator(".item-entry-name").getByText("Fixture account", { exact: true })
          await entry.waitFor()
          await page.evaluate(() => document.fonts.ready)
          const shot = kind => page.screenshot({
            path: resolve(output, `${colorScheme}-${layout}auth-${kind}-${method.id}.png`),
            animations: "disabled",
          })
          await page.mouse.move(width - 1, height - 1)
          await shot("list")
          await entry.click()
          await page.getByRole("heading", { name: "Fixture account", exact: true }).waitFor()
          await page.getByText("Checking key...").waitFor({ state: "hidden" })
          await page.mouse.move(width - 1, height - 1)
          await shot("detail")
          console.log(colorScheme, layout || "wide", method.id)
          await page.evaluate(async id => {
            const response = await window.api.dispatchAppState({ type: "deleteSecret", id })
            if (response.error) throw Error(JSON.stringify(response))
          }, id)
          await entry.waitFor({ state: "hidden" })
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
