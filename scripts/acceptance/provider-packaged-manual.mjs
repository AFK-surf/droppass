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
            else if (data.result?.items) window.fixtureItems = data.result.items;
          })
        }
      }
    }
  })
  await context.route("**/*", route => route.request().url().startsWith(`http://127.0.0.1:${server.address().port}/`) ? route.continue() : route.abort())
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
  const methods = [
    ["OpenAI", "OpenAI Credentials", "openai-api-key", "My account", "sk-...", "api_key"],
    ["Anthropic", "Anthropic Credentials", "anthropic-api-key", "My account", "sk-ant-api03-...", "api_key"],
    ["Linear", "Linear Credentials", "linear-api-key", "My account", "lin_api_...", "api_key"],
    ["Notion", "Notion Credentials", "notion-integration-token", "My account", "ntn_...", "token"],
    ["Vercel", "Vercel Credentials", "vercel-api-token", "My account", "xxxxxxxxxxxxxxxxxxxxxxxx", "api_token"],
    ["Sentry", "Sentry Credentials", "sentry-auth-token", "My account", "sntrys_...", "auth_token"],
    ["GitHub", "GitHub Access", "github-pat", "My GitHub Account", "github_pat_...", "access_token"],
    ["Slack", "Slack Access", "slack-bot-token", "My Slack Workspace", "xoxb-...", "bot_token"],
    ["Google Calendar", "OAuth Client Credentials", "google-calendar-oauth-client", "My Google Calendar", "GOCSPX-...", "client_secret", "xxxxxxxxx.apps.googleusercontent.com"],
    ["AWS", "Access Keys", "aws-access-keys", "My AWS Account", "wJalrXUtnFEMI/K7MDENG/bPxRfiCY...", "secret_access_key", "AKIAIOSFODNN7EXAMPLE"],
  ];
  const expectedSetup = {
    "openai-api-key": "https://platform.openai.com/api-keys",
    "anthropic-api-key": "https://console.anthropic.com/account/keys",
    "linear-api-key": "https://linear.app/settings/account/security",
    "notion-integration-token": "https://www.notion.so/profile/integrations/internal",
    "vercel-api-token": "https://vercel.com/account/tokens",
    "sentry-auth-token": "https://sentry.io/settings/account/api/auth-tokens/",
    "github-pat": "https://github.com/settings/personal-access-tokens/new",
    "slack-bot-token": "https://api.slack.com/apps",
    "google-calendar-oauth-client": "https://console.cloud.google.com/apis/credentials",
    "aws-access-keys": "https://console.aws.amazon.com/iam/home#/security_credentials"
  };
  for (const [service, flow, method, nameField, secretField, key, identifier] of methods) {
    const name = `Synthetic ${service} credential`;
    await activate(page, "New Item");
    await activate(page, service);
    await activate(page, flow);
    await page.evaluate(() => { window.open = () => null });
    await activate(page, service === "GitHub" ? "Create Fine-grained Token on GitHub" : "Open setup page");
    await page.waitForFunction(url => window.__opened?.at(-1) === url, expectedSetup[method], {timeout:5000});
    await enter(page, nameField, name, true);
    if (identifier) await enter(page, identifier, "synthetic-fixture-identifier", true);
    await enter(page, secretField, "synthetic-fixture-value", true);
    await activate(page, service === "Google Calendar" ? "Save & Authorize Later" : "Connect");
    await page.waitForFunction(({name,method,key}) => {
      const item = window.fixtureItems.find(item => item.name === name && item.method === method);
      const secret = item?.fields.find(field => field.key === key);
      return secret?.value === null && typeof secret.blob === "string" && secret.blob.length > 0;
    }, {name,method,key}, {timeout:10000});
    console.log(method, "setup link and packaged Web save with a masked secret descriptor passed");
  }
} finally {
  await browser?.close()
  await new Promise(resolve => server.close(resolve))
}
