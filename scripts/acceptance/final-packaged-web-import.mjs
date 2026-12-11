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
let browser
try {
  browser = await chromium.launch({ executablePath: process.argv[2], args: ["--use-angle=swiftshader", "--enable-unsafe-swiftshader"] })
  const page = await browser.newPage()
  page.setDefaultTimeout(120000)
  const faults = []
  page.on("pageerror", error => faults.push(error.message))
  page.on("console", message => {
    if (message.text().includes("violates the following Content Security Policy")) faults.push(message.text())
  })
  await page.goto(`http://127.0.0.1:${server.address().port}/`)
  await page.waitForFunction(() => window.__invarReady || window.__bootError)
  const result = await page.evaluate(() => ({
    ready: window.__invarReady,
    error: window.__bootError,
    date: window.__mbhost.env("droppass:date:1797020033:year"),
  }))
  console.log(JSON.stringify({ ...result, faults }))
  if (!result.ready || faults.length || !result.date.includes("2026")) process.exitCode = 1
  const valid = (await readFile("pr8-import-fixtures/valid.1pux")).toString("base64")
  const invalid = (await readFile("pr8-import-fixtures/invalid.1pux")).toString("base64")
  const vault = await page.evaluate(async ({ valid, invalid }) => {
    const shared = new SharedWorker("./vault-worker.mjs", { type: "module" })
    const worker = shared.port
    const command = (request, kind, password, args = {}) => new Promise((resolve, reject) => {
      worker.onmessage = ({ data }) => { if (data.request === request) resolve(data) }
      shared.onerror = reject
      worker.postMessage({ request, kind, password, ...args })
    })
    const cloudSetup = await command(20, "create-cloud", "fixture-vault-password")
    const stateAfterFailure = await command(21, "load", "", {
      approval_minutes: 5, multiple_approval_methods: [],
    })
    const failedSetupLocked = Boolean(cloudSetup.error)
      && stateAfterFailure.result?.unlocked === false
      && stateAfterFailure.result?.id === null
    const { result: created, error } = await command(1, "create", "fixture-vault-password")
    if (error) throw new Error(error)
    const denied = await command(2, "unlock", "wrong-fixture-password")
    const unlocked = await command(3, "unlock", "fixture-vault-password")
    const { result: saved, error: saveError } = await command(4, "save", "", {
      draft: { name: "Worker fixture", fields: [{ key: "password", kind: "password", label: "Password", value: "fixture-private-field" }] },
    })
    if (saveError) throw new Error(saveError)
    const item = saved.items[0]
    const revealed = await command(5, "read", "", { id: item.id, field: "password" })
    const edited = await command(6, "save", "", {
      id: item.id,
      draft: { name: "Edited worker fixture", fields: [{ key: "password", kind: "password", label: "Password", keep: true }] },
    })
    if (edited.error) throw new Error(edited.error)
    await command(7, "trash", "", { id: item.id, value: true })
    const removed = await command(8, "delete", "", { id: item.id })
    const broken = await command(101, "import-preview", "", { name: "invalid.1pux", archive: invalid })
    const stale = await command(102, "import-apply")
    const review = await command(103, "import-preview", "", { name: "valid.1pux", archive: valid })
    const imported = await command(104, "import-apply")
    const importedItem = imported.result?.items?.[0]
    if (!importedItem) throw new Error(JSON.stringify(imported))
    const attachment = importedItem.fields.find(field => field.kind === "file")
    const downloaded = await command(109, "export", "", { id: importedItem.id, field: attachment?.key })
    const file = downloaded.result?.download
    if (file?.name !== "receipt.bin" || String([...file.data]) !== "0,255,42,10") {
      throw new Error("Export did not preserve the file name and original bytes")
    }
    const password = await command(105, "read", "", { id: importedItem.id, field: "password" })
    await command(120, "import-preview", "", { name: "valid.1pux", archive: valid })
    const activeRepeat = await command(121, "import-apply")
    if (activeRepeat.result?.import_status?.skipped !== 1 || activeRepeat.result?.items?.length !== 1) {
      throw new Error("1PUX did not skip the active duplicate")
    }
    if (importedItem.name !== "Synthetic 1PUX import" || !importedItem.tags?.includes("fixture")) {
      throw new Error("1PUX title or tags were not mapped")
    }
    await command(106, "trash", "", { id: importedItem.id, value: true })
    await command(107, "import-preview", "", { name: "valid.1pux", archive: valid })
    const repeated = await command(108, "import-apply")
    if (broken.result?.import_status?.kind !== "error" || stale.result?.import_status?.kind !== "error" ||
        review.result?.import_status?.archived !== 1 || review.result?.import_status?.attachments !== 1 ||
        imported.result?.import_status?.created !== 1 || !importedItem.favorite ||
        importedItem.fields.some(field => field.key === "one_password_source_key") ||
        password.result?.field !== "synthetic 1PUX password" ||
        repeated.result?.import_status?.skipped !== 1 || repeated.result?.items?.length !== 1) {
      throw new Error("1PUX storage validation failed")
    }
    const first = created.id
    const second = (await command(110, "create", "second-fixture-password", { name: "Second fixture" })).result
    if (!second?.unlocked || second.vaults?.length !== 2) throw new Error("A second vault did not join the registry")
    await command(111, "rename", "", { name: "Renamed second" })
    const settings = { appearance: "dark", sync_server: location.origin, approval_minutes: 15, auto_lock_minutes: 60 }
    const settingsReply = await command(112, "preferences", "", { preferences: settings })
    if (settingsReply.result?.settings?.appearance !== "dark") throw new Error("Settings were not saved")
    const rejectedServer = await command(119, "preferences", "", {
      preferences: { ...settings, appearance: "light", sync_server: "https://external.example.test" },
    })
    if (rejectedServer.error !== "The browser vault uses this site's sync server") {
      throw new Error("A cross-origin sync server was not rejected clearly")
    }
    const switched = await command(113, "switch", "", { id: first })
    if (switched.result?.id !== first || switched.result?.unlocked) throw new Error("Switch must lock the previous session")
    const firstAgain = await command(114, "unlock", "fixture-vault-password")
    if (firstAgain.result?.items?.[0]?.id !== importedItem.id) throw new Error("Switch did not recover the first vault")
    await command(115, "switch", "", { id: second.id })
    const secondAgain = await command(116, "unlock", "second-fixture-password")
    if (secondAgain.result?.settings?.auto_lock_minutes !== 60 ||
        secondAgain.result?.settings?.appearance !== "dark" || secondAgain.result?.settings?.sync_server !== location.origin ||
        !secondAgain.result?.vaults?.some(row => row.name === "Renamed second")) {
      throw new Error("Vault name or idle preference did not persist")
    }
    const incorrect = await command(117, "remove", "", { confirmation: first })
    if (!incorrect.error) throw new Error("Removed a vault with the wrong confirmation")
    const removedSecond = await command(118, "remove", "", { confirmation: second.id })
    if (removedSecond.result?.vaults?.length !== 1 || removedSecond.result?.id !== first || removedSecond.result?.unlocked) {
      throw new Error("Removal did not lock and select the remaining vault")
    }
    worker.postMessage({ disconnect: true })
    worker.close()
    const { openEncryptedStore, readEncryptedRecord } = await import("./encrypted-store.mjs")
    const db = await openEncryptedStore()
    const bootstrap = await readEncryptedRecord(db, [created.id, "bootstrap"])
    const active = await readEncryptedRecord(db, ["vault", "active"])
    db.close()
    const decoder = new TextDecoder()
    return {
      bootstrapBytes: bootstrap.length,
      failedSetupLocked,
      correctId: decoder.decode(active) === created.id,
      wrongPasswordRejected: Boolean(denied.error),
      unlocked: unlocked.result?.unlocked === true,
      recordRoundTrip: item.fields[0].value === null && revealed.result?.field === "fixture-private-field" && edited.result?.items[0].name === "Edited worker fixture" && removed.result?.items.length === 0,
      passwordStored: decoder.decode(bootstrap).includes("fixture-vault-password"),
    }
  }, { valid, invalid })
  console.log(JSON.stringify(vault))
  console.log("Multi-vault creation, rename, per-vault preferences, switch, and confirmed removal passed")
  console.log("1PUX rejected invalid input, skipped an archived row, mapped tags and password, preserved attachment bytes, and skipped active and Trash duplicates")
  if (!vault.failedSetupLocked || !vault.correctId || !vault.wrongPasswordRejected || !vault.unlocked || !vault.recordRoundTrip || vault.bootstrapBytes === 0 || vault.passwordStored) process.exitCode = 1
} finally {
  await browser?.close()
  server.close()
}
