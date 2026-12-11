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
  await button.waitFor({ state: "attached", timeout: 15000 })
  await page.waitForFunction(name => {
    const element = document.querySelector(`#a11y [aria-label="${CSS.escape(name)}"]`);
    return element && !element.disabled && element.getAttribute("aria-disabled") !== "true";
  }, name);
  await button.evaluate(el => el.click())
  await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
}
async function enter(page, label, value, replace = false) {
  const field = control(page, label)
  await field.waitFor({ state: "attached", timeout: 15000 })
  // Re-focus the accessibility control even if the browser moved focus to it
  // while mirroring an earlier canvas frame.
  await page.bringToFront()
  await field.evaluate(element => { element.blur(); element.focus() })
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, { timeout: 2000 }).catch(async () => {
    const rect = await field.boundingBox();
    if (rect) await page.mouse.click(rect.x + rect.width / 2, rect.y + rect.height / 2)
  })
  await page.waitForFunction(() => document.activeElement?.matches("#ime, #ime-pw"), null, {
    polling: 50, timeout: 10000,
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
  const resultDirectory = resolve("pr8-import-fixtures")
  await page.addInitScript(() => {
    window.fixtureMethods = [];
    for (const type of ["Worker", "SharedWorker"]) {
      const Native = window[type]
      window[type] = class extends Native {
        constructor(...args) {
          super(...args)
          const port = this.port || this
          this.addEventListener("error", error => console.error("Fixture vault worker failed", error.message))
          port.addEventListener("message", ({ data }) => {
            if (data.error) console.error("Fixture vault command failed", data.error)
            else if (data.result?.items) window.fixtureMethods.push(data.result.items.map(item => item.method));
          })
        }
      }
    }
  })
  page.on("console", message => { if (message.type() === "error") console.error(message.text()) })
  page.on("pageerror", error => console.error(error.message))
  page.on("requestfailed", request => console.error(request.url(), request.failure()))
  await page.goto(`http://127.0.0.1:${server.address().port}/`)
  await page.waitForFunction(() => window.__invarReady || window.__bootError, null, { timeout: 65000 })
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
  await activate(page, "New Item").catch(async error => {
    console.error(await page.locator("#a11y").textContent());
    throw error;
  })
  await activate(page, "Import 1PUX")
  const picker = page.waitForEvent("filechooser", { timeout: 10000 })
  await activate(page, "Choose 1PUX file")
  await (await picker).setFiles(resolve(resultDirectory, "valid.1pux"))
  await control(page, "Import").waitFor({ state: "attached" })
  if (process.env.DROPPASS_TEST_TWO_IMPORT_TABS) {
    const other = await page.context().newPage()
    await other.goto("http://127.0.0.1:" + server.address().port + "/")
    await other.waitForFunction(() => window.__invarReady)
    await activate(other, "New Item")
    await activate(other, "Import 1PUX")
    const rejected = other.waitForEvent("filechooser", { timeout: 10000 })
    await activate(other, "Choose 1PUX file")
    await (await rejected).setFiles(resolve(resultDirectory, "invalid.1pux"))
    await control(other, "Choose 1PUX file").waitFor({ state: "attached" })
    await other.close()
    await page.bringToFront()
  }
  await activate(page, "Import")
  await activate(page, "Done")
  await activate(page, "Synthetic 1PUX import")
  const downloading = page.waitForEvent("download", { timeout: 10000 })
  await activate(page, "Save File")
  const attachment = await downloading
  const bytes = await readFile(await attachment.path())
  if (attachment.suggestedFilename() !== "receipt.bin" || String([...bytes]) !== "0,255,42,10") throw new Error("Browser download corrupted attachment")
  const capture = await page.context().newCDPSession(page)
  const screenshot = async name => {
    await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
    const shot = await capture.send("Page.captureScreenshot", { format: "png", fromSurface: true })
    await (await import("node:fs/promises")).writeFile(resolve(resultDirectory, name), Buffer.from(shot.data, "base64"))
  }
  await screenshot("browser-1pux-attachment.png")
  await page.context().grantPermissions(["clipboard-read", "clipboard-write"])
  await activate(page, "Copy Vault ID")
  const copiedId = await page.evaluate(() => navigator.clipboard.readText())
  if (!/^[a-f0-9]{32}$/.test(copiedId)) throw new Error("Sidebar did not copy the full synthetic vault ID")
  if (process.env.DROPPASS_TEST_EDIT_CREDENTIALS) {
    await activate(page, "Edit")
    await activate(page, "Change auth method")
    await page.keyboard.press("Escape")
    await control(page, "GitHub · GitHub Access").waitFor({ state: "detached", timeout: 4000 })
    await activate(page, "Change auth method")
    await activate(page, "GitHub · GitHub Access")
    await enter(page, "github_pat_...", "github_pat_fixture_only").catch(async error => {
      await screenshot("browser-edit-credentials-failure.png")
      console.error(await page.locator("#a11y").textContent());
      throw error;
    })
    await activate(page, "Connect")
    await activate(page, "Save")
    await page.waitForFunction(() => window.fixtureMethods.at(-1)?.includes("github-pat")).catch(async error => {
      console.error("Authentication methods from the Worker:", await page.evaluate(() => window.fixtureMethods));
      throw error;
    })
    await control(page, "Copy Personal Access Token").waitFor({ state: "attached" })
    const editButton = control(page, "Edit");
    await editButton.waitFor({ state: "attached" });
    const editBox = await editButton.boundingBox();
    if (editBox?.width && editBox?.height) {
      await page.mouse.click(editBox.x + editBox.width / 2, editBox.y + editBox.height / 2);
    } else {
      await activate(page, "Edit");
    }
    await activate(page, "Edit credentials").catch(async error => {
      await screenshot("browser-edit-credentials-after-save.png");
      console.error(await page.locator("#a11y").textContent());
      throw error;
    })
    await page.keyboard.press("Escape")
    await control(page, "Connect").waitFor({ state: "detached", timeout: 4000 })
    await activate(page, "Change auth method")
    await activate(page, "No auth method")
    await activate(page, "Save")
    await page.waitForFunction(() => window.fixtureMethods.at(-1)?.includes(null))
    await control(page, "Edit").waitFor({ state: "attached" })
    const kept = page.waitForEvent("download", { timeout: 10000 })
    const saveFile = control(page, "Save File")
    await saveFile.waitFor({ state: "attached" })
    const downloadBox = await saveFile.boundingBox()
    if (downloadBox?.width && downloadBox?.height) {
      await page.mouse.click(downloadBox.x + downloadBox.width / 2, downloadBox.y + downloadBox.height / 2)
    } else {
      await activate(page, "Save File")
    }
    const retained = await kept.catch(async error => {
      await screenshot("browser-edit-credentials-download-failure.png")
      console.error(await page.locator("#a11y").textContent())
      throw error
    })
    const retainedBytes = await readFile(await retained.path())
    if (retained.suggestedFilename() !== "receipt.bin" || !retainedBytes.equals(bytes)) throw new Error("Credential edit changed a custom attachment")
    console.log("Authentication method change, guide dismissal and removal preserved a custom attachment")
  }

  await activate(page, "Edit")
  await activate(page, "Move to Trash")
  await activate(page, "Trash")
  await screenshot("browser-trash-badge.png")
  await activate(page, "Settings")
  await screenshot("browser-vault-id-settings.png")
  await page.keyboard.press("Escape")
  await activate(page, "Synthetic 1PUX import")
  for (const accept of [false, true]) {
    const pending = page.waitForEvent("dialog", { timeout: 10000 })
    const pressed = activate(page, "Delete Forever")
    const dialog = await pending
    if (dialog.type() !== "confirm" ||
        dialog.message() !== "This will permanently delete this secret. This action cannot be undone.") {
      throw new Error(`Unexpected native delete confirmation: ${dialog.type()} ${dialog.message()}`)
    }
    if (accept) await dialog.accept()
    else await dialog.dismiss()
    await pressed
  }
  await control(page, "Synthetic 1PUX import").waitFor({ state: "detached", timeout: 10000 })
  console.log("Native delete confirmation was cancelled, accepted, and then removed the record")
  console.log(JSON.stringify({ filePicker: true, filename: attachment.suggestedFilename(), bytes: bytes.length }))
} finally {
  await browser?.close()
  await new Promise(resolve => server.close(resolve))
}
