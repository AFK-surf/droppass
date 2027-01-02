import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { pathToFileURL } from "node:url";
import { crc32 } from "node:zlib";

const text = new TextDecoder();
const nonce = () => randomBytes(12).toString("base64");
const identifier = () => randomBytes(16).toString("hex");

function buildStoredZip(entries) {
  const localParts = [];
  const centralParts = [];
  let offset = 0;
  for (const [name, raw] of entries) {
    const nameBytes = Buffer.from(name);
    const data = Buffer.isBuffer(raw) ? raw : Buffer.from(raw);
    const crc = crc32(data) >>> 0;
    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0);
    local.writeUInt16LE(20, 4);
    local.writeUInt32LE(crc, 14);
    local.writeUInt32LE(data.length, 18);
    local.writeUInt32LE(data.length, 22);
    local.writeUInt16LE(nameBytes.length, 26);
    localParts.push(local, nameBytes, data);

    const central = Buffer.alloc(46);
    central.writeUInt32LE(0x02014b50, 0);
    central.writeUInt16LE(20, 4);
    central.writeUInt16LE(20, 6);
    central.writeUInt32LE(crc, 16);
    central.writeUInt32LE(data.length, 20);
    central.writeUInt32LE(data.length, 24);
    central.writeUInt16LE(nameBytes.length, 28);
    central.writeUInt32LE(offset, 42);
    centralParts.push(central, nameBytes);
    offset += local.length + nameBytes.length + data.length;
  }
  const centralSize = centralParts.reduce((sum, part) => sum + part.length, 0);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(centralSize, 12);
  eocd.writeUInt32LE(offset, 16);
  return Buffer.concat([...localParts, ...centralParts, eocd]);
}

// Exercise the worker's plugin ABI, including ownership of the two buffers.
function invokeWasm(wasm, operation, payload) {
  const input = wasm.pion_plugin_alloc(payload.length);
  if (!input) throw new Error("Could not allocate the vault request");
  new Uint8Array(wasm.memory.buffer, input, payload.length).set(payload);
  payload.fill(0);
  const output = Number(wasm[operation](BigInt(input), payload.length));
  if (!output) throw new Error("Vault cryptography did not return a result");
  try {
    const header = new DataView(wasm.memory.buffer, output, 8);
    const success = header.getInt32(0, true);
    const bytes = new Uint8Array(wasm.memory.buffer, output + 8, header.getInt32(4, true));
    if (!success) throw new Error(text.decode(bytes));
    return bytes.slice();
  } finally {
    wasm.pion_plugin_free(output);
  }
}

test("Web Crypto plugin opens encrypted records, plans replay and resets shared idle expiry", async t => {
  const { DROPPASS_WEB_CRYPTO_WASM, PION_WASM_RT_PATH } = process.env;
  assert.ok(DROPPASS_WEB_CRYPTO_WASM && PION_WASM_RT_PATH, "Set DROPPASS_WEB_CRYPTO_WASM and PION_WASM_RT_PATH");
  const { createPionRuntime } = await import(pathToFileURL(PION_WASM_RT_PATH));
  const runtime = createPionRuntime();
  const { instance } = await WebAssembly.instantiate(await readFile(DROPPASS_WEB_CRYPTO_WASM), runtime.imports);
  const wasm = instance.exports;
  runtime.bindExports(wasm);
  const invoke = (op, body) => invokeWasm(wasm, op, Buffer.from(JSON.stringify(body)));
  const json = (op, body) => JSON.parse(text.decode(invoke(op, body)));
  const password = Buffer.from("fixture vault password");
  const created = invokeWasm(wasm, "create_vault", Buffer.concat([randomBytes(32 + 16 + 12), password]));
  const vault = text.decode(created.subarray(0, 32));
  const bootstrap = created.subarray(32);
  assert.match(vault, /^[0-9a-f]{32}$/);
  assert.ok(bootstrap.length > 0);
  wasm.lock_vault();
  const length = Buffer.alloc(4);
  length.writeUInt32LE(bootstrap.length);
  const unlocked = invokeWasm(wasm, "unlock_vault", Buffer.concat([length, Buffer.from(vault), bootstrap, password]));
  assert.deepEqual(unlocked, created.subarray(0, 32));
  const session = json("vault_browser_session", { kind: "commit", cloud: false });
  assert.equal(session.id, vault);
  assert.equal(session.bearer, undefined);

  const id = identifier();
  const value = "fixture secret";
  const { ciphertext, blobs } = json("change_record", {
    operation: "save", id, now: 1, nonce: nonce(),
    draft: { name: "Fixture", fields: [{ kind: "password", value, blob: identifier(), nonce: nonce() }] },
  });
  const read = () => invoke("change_record", {
    operation: "read", id, field: "password", ciphertext, blob_ciphertext: blobs[0].ciphertext,
  });
  assert.equal(text.decode(read()), value);

  await t.test("conflict copy rebinds the entry and attachment to independent identifiers", () => {
    const copy = identifier(), next = identifier();
    const { result } = json("profile4_step", {
      operation: "fork", item: id, copy, value: ciphertext, origin: "https://sync.example",
      entropy: randomBytes(64).toString("base64"), responses: [],
      blobs: [{ old: blobs[0].id, next, value: blobs[0].ciphertext }],
    });
    assert.equal(result.blobs[0].blob, next);
    const readCopy = data => invoke("change_record", {
      operation: "read", id: copy, field: "password", ciphertext: result.value, blob_ciphertext: data,
    });
    assert.equal(text.decode(readCopy(result.blobs[0].value)), value);
    assert.throws(() => readCopy(blobs[0].ciphertext));
    assert.equal(text.decode(read()), value);
  });

  await t.test("Profile 4 generates an encrypted device seed and yields only v4 AFK exchange", () => {
    const config = { origin: "https://sync.example", entropy: randomBytes(1024).toString("base64"), responses: [] };
    const { result: seed } = json("profile4_step", { ...config, operation: "seed" });
    const login = { ...config, operation: "login", seed, jwt: "fixture" };
    const { http, fingerprint } = json("profile4_step", login);
    assert.equal(http.url, config.origin + "/v4/auth/afk-id");
    const body = JSON.parse(Buffer.from(http.body, "base64").toString());
    assert.match(body.device_id, /^[a-f0-9]{32}$/);
    assert.equal(body.token, "fixture");
    assert.throws(() => json("profile4_step", { ...login, responses: [{ fingerprint, status: 401, body: "e30=" }] }));

    // P1: First-time signup must return and encrypt the 24-word recovery phrase
    // even if GET /v4/vaults fails (503) after AccountKeyset has committed.
    const responses = [];
    const seen = [];
    let stepResult = null;
    for (let i = 0; i < 8; i++) {
      const out = json("profile4_step", { ...login, responses });
      if (out.result) {
        stepResult = out.result;
        break;
      }
      const req = out.http;
      seen.push(`${req.method} ${new URL(req.url).pathname}`);
      let status = 503;
      let respBody = { error: "upstream_unavailable" };
      const headers = [];
      if (req.method === "POST" && req.url.endsWith("/v4/auth/afk-id")) {
        status = 201;
        respBody = { session_token: "tok_signup", sub: "usr_signup", device_id: body.device_id, expires_at: 2000000000, org_ids: [] };
      } else if (req.method === "GET" && req.url.endsWith("/keyset")) {
        status = 404;
        respBody = { error: "not_found" };
      } else if (req.method === "PUT" && req.url.endsWith("/keyset")) {
        const sent = JSON.parse(Buffer.from(req.body, "base64").toString());
        status = 201;
        respBody = {
          sub: "usr_signup",
          key_version: 1,
          recovery_pub: sent.recovery_pub,
          body_cbor: sent.body_cbor,
          signature: sent.signature,
        };
        headers.push({ name: "etag", value: "ks-etag-1" });
      } else if (req.method === "GET" && req.url.endsWith("/v4/vaults")) {
        status = 503;
        respBody = { error: "upstream_unavailable" };
      }
      responses.push({
        fingerprint: out.fingerprint,
        status,
        headers,
        body: Buffer.from(JSON.stringify(respBody)).toString("base64"),
      });
    }
    assert.ok(stepResult, `login should return recovery result on vault 503, saw: ${seen.join(", ")}`);
    assert.equal(stepResult.binding, "", "binding empty when vault discovery failed");
    assert.equal(stepResult.remote, "", "remote empty when vault discovery failed");
    assert.equal(stepResult.phrase.trim().split(/\s+/).length, 24, "24-word recovery phrase returned despite vault 503");
    assert.ok(stepResult.backup && stepResult.backup.length > 0, "encrypted backup returned despite vault 503");
    assert.ok(stepResult.vault_error && stepResult.vault_error.length > 0, "vault_error surfaced");
  });

  await t.test("a reusable remote grant records a lease that revocation and item edits erase", () => {
    const agent = "SHA256:fixture-agent";
    const grant = (grants, extra) => json("change_record", { now: 100, nonce: nonce(), ciphertext: grants, ...extra });
    const saved = json("change_record", {
      operation: "grant-save", agent, item: id, fields: [], name: "fixture agent", now: 100, nonce: nonce(),
      ciphertext: "", selected: [{ id, name: "Fixture", grant: identifier() }],
    }).ciphertext;
    const signed = { operation: "metadata", item: "Fixture", by_id: false, fields: [] };
    const request = { operation: "grant-lease", signed, agent, item: id, item_name: "Fixture", fields: [] };
    const lease = identifier();
    const issued = grant(saved, { ...request, lease });
    assert.equal(issued.lease.id, lease);
    assert.ok(issued.lease.expires === null || issued.lease.expires > 100);
    assert.deepEqual(issued.leases, []);
    // A one-time read or another agent's grant never carries a lease.
    assert.equal(grant(saved, { ...request, lease: identifier(), agent: "SHA256:other" }).lease, null);
    // A second lease for the same grant replaces and erases the first.
    const replaced = grant(issued.ciphertext, { ...request, lease: identifier() });
    assert.deepEqual(replaced.leases, [{ id: lease, op: "delete" }]);
    // Reusing a grant updates last_used_at without extending its deadline or patching the lease.
    const renewed = json("change_record", { operation: "grant-renew", agent, item: id, fields: [], now: 160, nonce: nonce(),
      ciphertext: issued.ciphertext });
    assert.deepEqual(renewed.leases, []);
    assert.equal(renewed.authorizations[0].expires_at, issued.lease.expires, "reuse preserves original deadline");
    assert.equal(renewed.authorizations[0].last_used_at, 160, "reuse updates last_used_at");
    const edited = grant(issued.ciphertext, { operation: "grant-forget-items", targets: [id] });
    assert.deepEqual(edited.leases, [{ id: lease, op: "delete" }]);
    assert.deepEqual(grant(edited.ciphertext, { operation: "grant-forget-items", targets: [id] }).leases, []);
    const listed = grant(issued.ciphertext, { operation: "grant-list" }).authorizations;
    const revoked = grant(issued.ciphertext, { operation: "grant-revoke-agent", target: agent });
    assert.equal(listed.length, 1);
    assert.deepEqual(revoked.leases, [{ id: lease, op: "delete" }]);
    assert.deepEqual(revoked.authorizations, []);
  });

  await t.test("vault_one_password_import previews, seals, stores and reads credentials, whitespace, fail-closed objects and attachments", () => {
    const topAttachment = Buffer.from([0x00, 0xff, 0x2a, 0x0a]);
    const secAttachment = Buffer.from([0x0d, 0x25, 0x63, 0xc8]);
    const manifest = JSON.stringify({
      accounts: [{
        attrs: { uuid: "acct-wasm" },
        vaults: [{
          attrs: { uuid: "vault-wasm" },
          items: [
            { uuid: "archived-wasm", state: "archived", overview: { title: "Archived" } },
            {
              uuid: "active-wasm",
              categoryUuid: "001",
              favIndex: 1,
              overview: { title: "Wasm Acme", url: "https://acme.example", tags: ["Ops"] },
              file: { path: "files/top-wasm___receipt.bin", attrs: { documentId: "top-wasm", fileName: "receipt.bin" } },
              details: {
                notesPlain: "  line one\n\tline two\n",
                loginFields: [
                  { designation: "username", fieldType: "T", value: "lin@example.com" },
                  { designation: "password", fieldType: "P", value: "  s3cr3t-pass  " },
                  { designation: "", fieldType: "P", value: "   " },
                ],
                sections: [{
                  title: "Vault",
                  fields: [
                    { title: "PIN", value: { concealed: "482910" } },
                    { title: "Authenticator", value: { totp: "otpauth://totp/Example:lin@example.com?secret=JBSWY3DPEHPK3PXP" } },
                    { title: "Deploy Key", value: { sshKey: { privateKey: "-----BEGIN OPENSSH PRIVATE KEY-----\nsynthetic-ssh-secret\n-----END OPENSSH PRIVATE KEY-----" } } },
                    { title: "Corporate Card", value: { creditCardNumber: "4111-2222-3333-4444" } },
                    { title: "Recovery File", value: { file: { documentId: "sec-wasm", fileName: "recovery.bin", filePath: "/files/sec-wasm___recovery.bin" } } },
                  ],
                }],
              },
            },
          ],
        }],
      }],
    });
    const archive = buildStoredZip([
      ["export.data", manifest],
      ["files/top-wasm___receipt.bin", topAttachment],
      ["files/sec-wasm___recovery.bin", secAttachment],
    ]);
    const owner = 1;
    const review = json("vault_one_password_import", {
      kind: "preview", owner, name: "synthetic.1pux", archive: archive.toString("base64"),
    });
    assert.deepEqual(review, {
      kind: "review", name: "synthetic.1pux", file_count: 1, onepassword_count: 1, apple_csv_count: 0, chrome_csv_count: 0,
      accounts: 1, vaults: 1, items: 1, archived: 1, attachments: 1,
      new_count: 1, exact_match_count: 0, in_trash_count: 0, skipped_invalid: [], differs: [], merge_groups: [],
    });
    const step = json("vault_one_password_import", { kind: "begin", owner, entries: [] });
    assert.equal(step.kind, "seal");
    assert.equal(step.position, 1);
    assert.equal(step.total, 1);

    const importedId = identifier();
    const fieldRandoms = Array.from({ length: step.fields }, () => ({ blob: identifier(), nonce: nonce() }));
    const sealed = json("vault_one_password_import", {
      kind: "seal", owner, id: importedId, now: 200, nonce: nonce(), fields: fieldRandoms,
    });
    const done = json("vault_one_password_import", { kind: "stored", owner, success: true });
    assert.deepEqual(done, { kind: "complete", created: 1, skipped: 0, failed: 0, first: importedId });

    const shown = json("change_record", { operation: "show", id: importedId, ciphertext: sealed.ciphertext });
    const blobMap = new Map(sealed.blobs.map(b => [b.id, b.ciphertext]));
    const byKey = new Map(shown.fields.map(f => [f.key, f]));
    assert.equal(byKey.get("username").value, "lin@example.com");

    // Sensitive fields (including 1PUX notesPlain) must be stored as blobs and redacted in metadata.
    const serializedItem = JSON.stringify(shown);
    for (const secret of ["s3cr3t-pass", "line one", "line two", "482910", "JBSWY3DPEHPK3PXP", "synthetic-ssh-secret", "4111-2222-3333-4444"]) {
      assert.equal(serializedItem.includes(secret), false, `metadata leaked ${secret}`);
    }
    const readImported = fieldKey => {
      const f = byKey.get(fieldKey);
      assert.ok(f && f.blob, `expected blob field ${fieldKey}`);
      return invoke("change_record", {
        operation: "read", id: importedId, field: fieldKey,
        ciphertext: sealed.ciphertext, blob_ciphertext: blobMap.get(f.blob),
      });
    };
    assert.equal(text.decode(readImported("notes")), "  line one\n\tline two\n");
    assert.equal(text.decode(readImported("password")), "  s3cr3t-pass  ");
    assert.equal(text.decode(readImported("password_2")), "   ");
    assert.equal(text.decode(readImported("vault_pin")), "482910");
    assert.ok(text.decode(readImported("vault_authenticator")).includes("JBSWY3DPEHPK3PXP"));
    assert.ok(text.decode(readImported("vault_deploy_key")).includes("synthetic-ssh-secret"));
    assert.ok(text.decode(readImported("vault_corporate_card")).includes("4111-2222-3333-4444"));
    assert.deepEqual(Buffer.from(readImported("attachment_receipt_bin")), topAttachment);
    assert.deepEqual(Buffer.from(readImported("attachment_recovery_bin")), secAttachment);

    // Repeating the same archive with the stored item and blobs classifies as ExactMatch and skips.
    const needBlobs = json("vault_one_password_import", {
      kind: "preview", owner, name: "synthetic.1pux", archive: archive.toString("base64"),
      entries: [{ id: importedId, ciphertext: sealed.ciphertext }],
    });
    assert.equal(needBlobs.kind, "need-blobs");
    assert.ok(needBlobs.blobs.length > 0);
    const repeatReview = json("vault_one_password_import", {
      kind: "preview-blobs", owner,
      blobs: needBlobs.blobs.map(spec => ({ ...spec, ciphertext: blobMap.get(spec.blob) })),
    });
    assert.equal(repeatReview.kind, "review");
    assert.equal(repeatReview.exact_match_count, 1);
    assert.deepEqual(repeatReview.differs, []);
    const repeated = json("vault_one_password_import", {
      kind: "begin", owner, entries: [{ id: importedId, ciphertext: sealed.ciphertext }],
    });
    assert.deepEqual(repeated, { kind: "complete", created: 0, skipped: 1, failed: 0, first: "" });
  });

  await t.test("vault_one_password_import recovery copy isolates ports, rejects stale snapshots, never leaks plaintext, and clears on lock", () => {
    const recoverySecret = "wasm-recovery-secret-47";
    const sourceKey = "1password:acct-rec:vault-rec:item-rec";
    const legacyManifest = JSON.stringify({
      accounts: [{
        attrs: { uuid: "acct-rec" },
        vaults: [{
          attrs: { uuid: "vault-rec" },
          items: [{
            uuid: "item-rec",
            categoryUuid: "001",
            overview: { title: "Wasm Recovery", url: "https://user:url-secret@rec.example/login?tok=leak" },
            details: { loginFields: [{ designation: "username", fieldType: "T", value: "lin@example.com" }] },
          }],
        }],
      }],
    });
    const fullManifest = JSON.stringify({
      accounts: [{
        attrs: { uuid: "acct-rec" },
        vaults: [{
          attrs: { uuid: "vault-rec" },
          items: [{
            uuid: "item-rec",
            categoryUuid: "001",
            overview: { title: "Wasm Recovery", url: "https://user:url-secret@rec.example/login?tok=leak" },
            details: {
              loginFields: [
                { designation: "username", fieldType: "T", value: "lin@example.com" },
                { designation: "password", fieldType: "P", value: recoverySecret },
              ],
            },
          }],
        }],
      }],
    });
    const legacyArchive = buildStoredZip([["export.data", legacyManifest]]);
    const fullArchive = buildStoredZip([["export.data", fullManifest]]);

    // Import legacy item (missing password).
    json("vault_one_password_import", { kind: "preview", owner: 10, name: "legacy.1pux", archive: legacyArchive.toString("base64"), entries: [] });
    const legacyStep = json("vault_one_password_import", { kind: "begin", owner: 10, entries: [] });
    const legacyId = identifier();
    const legacySealed = json("vault_one_password_import", {
      kind: "seal", owner: 10, id: legacyId, now: 210, nonce: nonce(),
      fields: Array.from({ length: legacyStep.fields }, () => ({ blob: identifier(), nonce: nonce() })),
    });
    json("vault_one_password_import", { kind: "stored", owner: 10, success: true });
    const entries = [{ id: legacyId, ciphertext: legacySealed.ciphertext }];

    // Two ports preview the full archive independently.
    const reviewA = json("vault_one_password_import", {
      kind: "preview", owner: 11, name: "full.1pux", archive: fullArchive.toString("base64"), entries,
    });
    const reviewB = json("vault_one_password_import", {
      kind: "preview", owner: 12, name: "full.1pux", archive: fullArchive.toString("base64"), entries,
    });
    assert.equal(reviewA.kind, "review");
    assert.equal(reviewA.differs.length, 1);
    assert.equal(reviewA.differs[0].selected, false);
    assert.equal(reviewA.differs[0].safe_site, "rec.example");
    assert.deepEqual(reviewA.differs[0].diff_fields, ["Password"]);
    const reviewJson = JSON.stringify(reviewA);
    assert.equal(reviewJson.includes(recoverySecret), false, "review DTO leaked password");
    assert.equal(reviewJson.includes("url-secret"), false, "review DTO leaked URL userinfo");
    assert.equal(reviewJson.includes("leak"), false, "review DTO leaked URL query");
    assert.equal(reviewB.differs[0].selected, false);

    // Port 11 opts in; Port 12 stays unchecked and skips.
    const selectedA = json("vault_one_password_import", { kind: "select", owner: 11, source_key: sourceKey, selected: true });
    assert.equal(selectedA.differs[0].selected, true);
    const doneB = json("vault_one_password_import", { kind: "begin", owner: 12, entries });
    assert.deepEqual(doneB, { kind: "complete", created: 0, skipped: 1, failed: 0, first: "" });

    // Port 11 applies and creates a fresh recovery copy.
    const stepA = json("vault_one_password_import", { kind: "begin", owner: 11, entries });
    assert.equal(stepA.kind, "seal");
    const recoveryId = identifier();
    const recoverySealed = json("vault_one_password_import", {
      kind: "seal", owner: 11, id: recoveryId, now: 220, nonce: nonce(),
      fields: Array.from({ length: stepA.fields }, () => ({ blob: identifier(), nonce: nonce() })),
    });
    const doneA = json("vault_one_password_import", { kind: "stored", owner: 11, success: true });
    assert.deepEqual(doneA, { kind: "complete", created: 1, skipped: 0, failed: 0, first: recoveryId });

    // Third import with both legacy and recovery entries -> ExactMatch.
    const bothEntries = [...entries, { id: recoveryId, ciphertext: recoverySealed.ciphertext }];
    const recBlobs = new Map(recoverySealed.blobs.map(b => [b.id, b.ciphertext]));
    const thirdNeed = json("vault_one_password_import", {
      kind: "preview", owner: 13, name: "full.1pux", archive: fullArchive.toString("base64"), entries: bothEntries,
    });
    assert.equal(thirdNeed.kind, "need-blobs");
    const thirdReview = json("vault_one_password_import", {
      kind: "preview-blobs", owner: 13,
      blobs: thirdNeed.blobs.map(spec => ({ ...spec, ciphertext: recBlobs.get(spec.blob) })),
    });
    assert.equal(thirdReview.exact_match_count, 1);
    assert.deepEqual(thirdReview.differs, []);

    // Stale snapshot rejected when entries change after preview.
    assert.throws(
      () => json("vault_one_password_import", { kind: "begin", owner: 13, entries }),
      /changed since preview/,
    );
  });

  await t.test("vault_one_password_import handles multi-file Apple + Chrome CSV, exact origin reconciliation, row_id selection, lock clear, and zero plaintext in JS/DTO", () => {
    const appleCsv = Buffer.from(
      "\uFEFFTitle,URL,Username,Password,Notes,OTPAuth\r\n" +
      "Web Apple,https://apple-web.example/login,lin@example.com,\"  web-apple-pw  \",\"web-note-secret\",otpauth://totp/Web:lin@example.com?secret=WEBSECRET32\r\n" +
      ",,,,,\r\n",
      "utf8",
    );
    const chromeCsv = Buffer.from(
      "name,url,username,password,note\n" +
      "Web Chrome,https://chrome-web.example/signin,sam@example.com,web-chrome-pw-1,chrome-note-secret\n",
      "utf8",
    );
    const files = [
      { name: "apple.csv", archive: appleCsv.toString("base64") },
      { name: "chrome.csv", archive: chromeCsv.toString("base64") },
    ];

    const preview = json("vault_one_password_import", { kind: "preview", owner: 20, files, entries: [] });
    assert.equal(preview.kind, "review");
    assert.equal(preview.file_count, 2);
    assert.equal(preview.apple_csv_count, 1);
    assert.equal(preview.chrome_csv_count, 1);
    assert.equal(preview.new_count, 2);
    assert.equal(preview.skipped_invalid.length, 1);
    assert.equal(preview.skipped_invalid[0].file_name, "apple.csv");
    assert.equal(preview.skipped_invalid[0].line, 3);
    const previewJson = JSON.stringify(preview);
    for (const secret of ["web-apple-pw", "web-note-secret", "WEBSECRET32", "web-chrome-pw-1", "chrome-note-secret"]) {
      assert.equal(previewJson.includes(secret), false, `CSV preview DTO leaked ${secret}`);
    }

    // Apply both CSV items via encrypted seal loop.
    const storedEntries = [];
    const storedBlobs = new Map();
    let step = json("vault_one_password_import", { kind: "begin", owner: 20, entries: [] });
    while (step.kind === "seal") {
      const id = identifier();
      const sealed = json("vault_one_password_import", {
        kind: "seal", owner: 20, id, now: 300, nonce: nonce(),
        fields: Array.from({ length: step.fields }, () => ({ blob: identifier(), nonce: nonce() })),
      });
      storedEntries.push({ id, ciphertext: sealed.ciphertext });
      for (const blob of sealed.blobs) storedBlobs.set(`${id}:${blob.id}`, blob.ciphertext);
      step = json("vault_one_password_import", { kind: "stored", owner: 20, success: true });
    }
    assert.equal(step.kind, "complete");
    assert.equal(step.created, 2);
    assert.equal(step.skipped, 0);

    // Re-previewing identical CSVs passes only encrypted entries & candidate blobs from JS to Wasm -> ExactMatch.
    const needBlobs = json("vault_one_password_import", { kind: "preview", owner: 21, files, entries: storedEntries });
    assert.equal(needBlobs.kind, "need-blobs");
    assert.ok(needBlobs.blobs.length >= 2);
    const exactReview = json("vault_one_password_import", {
      kind: "preview-blobs", owner: 21,
      blobs: needBlobs.blobs.map(spec => ({ ...spec, ciphertext: storedBlobs.get(`${spec.item}:${spec.blob}`) })),
    });
    assert.equal(exactReview.exact_match_count, 2);
    assert.equal(exactReview.new_count, 0);
    assert.deepEqual(exactReview.differs, []);

    // Differing Chrome CSV triggers Differs with non-empty row_id and empty source_key, zero plaintext in DTO.
    const updatedChrome = Buffer.from(
      "name,url,username,password,note\n" +
      "Web Chrome,https://chrome-web.example/other,sam@example.com,web-chrome-pw-2,chrome-note-secret\n",
      "utf8",
    );
    const diffNeed = json("vault_one_password_import", {
      kind: "preview", owner: 22,
      files: [{ name: "chrome-v2.csv", archive: updatedChrome.toString("base64") }],
      entries: storedEntries,
    });
    assert.equal(diffNeed.kind, "need-blobs");
    const diffReview = json("vault_one_password_import", {
      kind: "preview-blobs", owner: 22,
      blobs: diffNeed.blobs.map(spec => ({ ...spec, ciphertext: storedBlobs.get(`${spec.item}:${spec.blob}`) })),
    });
    assert.equal(diffReview.differs.length, 1);
    assert.equal(diffReview.differs[0].source_key, "");
    assert.ok(diffReview.differs[0].row_id.length > 0);
    assert.equal(diffReview.differs[0].selected, false);
    assert.equal(JSON.stringify(diffReview).includes("web-chrome-pw-2"), false);

    // Opt in via row_id and verify recovery copy creation.
    const selected = json("vault_one_password_import", {
      kind: "select", owner: 22, row_id: diffReview.differs[0].row_id, selected: true,
    });
    assert.equal(selected.differs[0].selected, true);
    const recStep = json("vault_one_password_import", { kind: "begin", owner: 22, entries: storedEntries });
    assert.equal(recStep.kind, "seal");

    // Locking the vault invalidates and clears staged CSV previews.
    wasm.lock_vault();
    json("vault_one_password_import", { kind: "discard" });
    assert.throws(
      () => json("vault_one_password_import", { kind: "begin", owner: 22, entries: storedEntries }),
      /Unlock the vault first/,
    );
    // Re-unlock so subsequent tests in this suite continue cleanly.
    invokeWasm(wasm, "unlock_vault", Buffer.concat([length, Buffer.from(vault), bootstrap, password]));
    json("vault_browser_session", { kind: "commit", cloud: false });
    assert.throws(
      () => json("vault_one_password_import", { kind: "begin", owner: 22, entries: storedEntries }),
      /Choose an import file first/,
    );
  });

  await t.test("vault_one_password_import supports opt-in complementary merge, aligned field identifiers, zero plaintext DTO, and lock clear", () => {
    const chromeCsv = Buffer.from(
      "name,url,username,password,note\n" +
      ",https://web-merge.example/signin,lin@example.com,\"  web-merge-pw  \",\n",
      "utf8",
    );
    const appleCsv = Buffer.from(
      "Title,URL,Username,Password,Notes,OTPAuth\n" +
      "Web Merge Portal,https://web-merge.example/login,lin@example.com,\"  web-merge-pw  \",\"web-merge-note\",otpauth://totp/WebMerge:lin@example.com?secret=WEBMERGESECRET\n",
      "utf8",
    );
    const files = [
      { name: "chrome.csv", archive: chromeCsv.toString("base64") },
      { name: "apple.csv", archive: appleCsv.toString("base64") },
    ];

    const preview = json("vault_one_password_import", { kind: "preview", owner: 30, files, entries: [] });
    assert.equal(preview.kind, "review");
    assert.equal(preview.new_count, 2);
    assert.deepEqual(preview.differs, []);
    assert.equal(preview.merge_groups.length, 1);
    assert.equal(preview.merge_groups[0].selected, false);
    assert.equal(preview.merge_groups[0].name, "Web Merge Portal");
    assert.equal(preview.merge_groups[0].safe_site, "web-merge.example");
    assert.equal(preview.merge_groups[0].source_summary, "Chrome CSV + Apple CSV");
    assert.equal(preview.merge_groups[0].row_count, 2);
    assert.ok(preview.merge_groups[0].added_fields.includes("Notes"));
    assert.ok(preview.merge_groups[0].added_fields.includes("Authenticator"));
    assert.ok(preview.merge_groups[0].added_fields.includes("URL 2"));
    const previewJson = JSON.stringify(preview);
    for (const secret of ["web-merge-pw", "web-merge-note", "WEBMERGESECRET", "lin@example.com"]) {
      assert.equal(previewJson.includes(secret), false, `merge preview DTO leaked ${secret}`);
    }

    // Bulk opt-in via select-all-merges -> primary row (Chrome, originally 3 fields) now seals 6 merged fields (including URL 2)!
    const selected = json("vault_one_password_import", { kind: "select-all-merges", owner: 30, selected: true });
    assert.equal(selected.merge_groups[0].selected, true);

    let step = json("vault_one_password_import", { kind: "begin", owner: 30, entries: [] });
    assert.equal(step.kind, "seal");
    assert.equal(step.fields, 6, "merged primary row requests identifiers for all 6 combined fields including URL 2");
    const id = identifier();
    const sealed = json("vault_one_password_import", {
      kind: "seal", owner: 30, id, now: 400, nonce: nonce(),
      fields: Array.from({ length: step.fields }, () => ({ blob: identifier(), nonce: nonce() })),
    });
    assert.equal(sealed.blobs.length, 3, "password, notes, and authenticator are all sealed as encrypted blobs");
    const shownMerged = json("change_record", { operation: "show", id, ciphertext: sealed.ciphertext });
    const mergedByKey = new Map(shownMerged.fields.map(f => [f.key, f]));
    assert.equal(mergedByKey.get("url")?.value, "https://web-merge.example/signin");
    assert.equal(mergedByKey.get("url_2")?.value, "https://web-merge.example/login");
    step = json("vault_one_password_import", { kind: "stored", owner: 30, success: true });
    assert.equal(step.kind, "complete");
    assert.equal(step.created, 1);
    assert.equal(step.skipped, 1);
    assert.equal(step.failed, 0);

    // Verify lock invalidation clears staged merge preview.
    json("vault_one_password_import", { kind: "preview", owner: 31, files, entries: [] });
    wasm.lock_vault();
    json("vault_one_password_import", { kind: "discard" });
    invokeWasm(wasm, "unlock_vault", Buffer.concat([length, Buffer.from(vault), bootstrap, password]));
    json("vault_browser_session", { kind: "commit", cloud: false });
    assert.throws(
      () => json("vault_one_password_import", { kind: "begin", owner: 31, entries: [] }),
      /Choose an import file first/,
    );
  });

  await t.test("vault_one_password_import saves opted-in duplicate source_key recovery copies in both orders and skips re-import", () => {
    const plainItem = {
      uuid: "dup-wasm-item",
      categoryUuid: "001",
      overview: { title: "Wasm Dup", url: "https://dup-wasm.example/login" },
      details: {
        loginFields: [
          { designation: "username", fieldType: "T", value: "lin@example.com" },
          { designation: "password", fieldType: "P", value: "dup-wasm-pw" },
        ],
      },
    };
    const otpItem = {
      ...plainItem,
      details: {
        ...plainItem.details,
        sections: [{
          title: "",
          fields: [{ title: "Authenticator", value: { totp: "otpauth://totp/DupWasm:lin@example.com?secret=WASMDUPOSECRET" } }],
        }],
      },
    };

    for (const [idx, items] of [[plainItem, otpItem], [otpItem, plainItem]].entries()) {
      const owner = 40 + idx * 2;
      const manifest = JSON.stringify({
        accounts: [{ attrs: { uuid: "acct-dup-w" }, vaults: [{ attrs: { uuid: "vault-dup-w" }, items }] }],
      });
      const archive = buildStoredZip([["export.data", manifest]]);
      const preview = json("vault_one_password_import", {
        kind: "preview", owner, name: "dup.1pux", archive: archive.toString("base64"), entries: [],
      });
      assert.equal(preview.kind, "review");
      assert.equal(preview.new_count, 1);
      assert.equal(preview.differs.length, 1);
      assert.deepEqual(preview.merge_groups, []);

      const selected = json("vault_one_password_import", {
        kind: "select", owner, row_id: preview.differs[0].row_id, selected: true,
      });
      assert.equal(selected.differs[0].selected, true);

      const savedEntries = [];
      const savedBlobs = new Map();
      let step = json("vault_one_password_import", { kind: "begin", owner, entries: [] });
      while (step.kind === "seal") {
        const id = identifier();
        const sealed = json("vault_one_password_import", {
          kind: "seal", owner, id, now: 500 + idx, nonce: nonce(),
          fields: Array.from({ length: step.fields }, () => ({ blob: identifier(), nonce: nonce() })),
        });
        savedEntries.push({ id, ciphertext: sealed.ciphertext });
        for (const blob of sealed.blobs) savedBlobs.set(`${id}:${blob.id}`, blob.ciphertext);
        step = json("vault_one_password_import", { kind: "stored", owner, success: true });
      }
      assert.deepEqual(step, { kind: "complete", created: 2, skipped: 0, failed: 0, first: savedEntries[0].id });

      // Verify OTP is present and readable on one of the two saved entries.
      let sawOtp = false;
      for (const entry of savedEntries) {
        const shown = json("change_record", { operation: "show", id: entry.id, ciphertext: entry.ciphertext });
        const authField = shown.fields.find(f => f.key === "authenticator");
        if (authField && authField.blob) {
          const plainOtp = text.decode(invoke("change_record", {
            operation: "read", id: entry.id, field: "authenticator",
            ciphertext: entry.ciphertext, blob_ciphertext: savedBlobs.get(`${entry.id}:${authField.blob}`),
          }));
          if (plainOtp.includes("WASMDUPOSECRET")) sawOtp = true;
        }
      }
      assert.equal(sawOtp, true, "OTP from duplicate source_key version must be stored");

      // Re-previewing the same archive with both saved entries skips all rows.
      const reOwner = owner + 1;
      const needBlobs = json("vault_one_password_import", {
        kind: "preview", owner: reOwner, name: "dup.1pux", archive: archive.toString("base64"), entries: savedEntries,
      });
      assert.equal(needBlobs.kind, "need-blobs");
      const reReview = json("vault_one_password_import", {
        kind: "preview-blobs", owner: reOwner,
        blobs: needBlobs.blobs.map(spec => ({ ...spec, ciphertext: savedBlobs.get(`${spec.item}:${spec.blob}`) })),
      });
      assert.equal(reReview.exact_match_count, 2);
      assert.equal(reReview.new_count, 0);
      assert.deepEqual(reReview.differs, []);
    }
  });

  await t.test("approval decisions honor one_time, explicit minutes, and grant-revoke-all", () => {
    const itemId = identifier();
    const saved = json("change_record", {
      operation: "save", id: itemId, now: 1000, nonce: nonce(),
      draft: { name: "Scoped Item", url: "https://example.com", tags: [], favorite: false, method: null, fields: [] },
    });
    const approval = {
      signed: { operation: "metadata", item: itemId, by_id: true, fields: [], fingerprint: "f".repeat(64), agent: "A", description: "", reason: "R" },
      item: { id: itemId, name: "Scoped Item" },
      options: [{ id: itemId, name: "Scoped Item" }],
    };
    const oneTimeDecision = json("validate_browser_decision", {
      approval, command: { allow: true, selected: [itemId], one_time: true },
      reuse: false, now: 1000, grants: "", entries: [{ id: itemId, ciphertext: saved.ciphertext }],
    });
    assert.equal(oneTimeDecision.allow, true);
    assert.equal(oneTimeDecision.grant, undefined, "one_time approval must omit grant");
    assert.ok(oneTimeDecision.audit, "one_time approval must retain audit");

    const timedDecision = json("validate_browser_decision", {
      approval, command: { allow: true, selected: [itemId], one_time: false, minutes: 60 },
      reuse: false, now: 1000, grants: "", entries: [{ id: itemId, ciphertext: saved.ciphertext }],
    });
    assert.equal(timedDecision.grant.minutes, 60);
    const saved60 = json("change_record", {
      ...timedDecision.grant, ciphertext: "", now: 1000, nonce: nonce(),
      selected: timedDecision.grant.selected.map(s => ({ ...s, grant: identifier() })),
    });
    assert.equal(saved60.authorizations.length, 1);
    assert.equal(saved60.authorizations[0].expires_at, 1000 + 3600, "explicit 60m overrides default 5m");

    const permDecision = json("validate_browser_decision", {
      approval, command: { allow: true, selected: [itemId], one_time: false, minutes: 0 },
      reuse: false, now: 1000, grants: "", entries: [{ id: itemId, ciphertext: saved.ciphertext }],
    });
    const savedPerm = json("change_record", {
      ...permDecision.grant, ciphertext: "", now: 1000, nonce: nonce(),
      selected: permDecision.grant.selected.map(s => ({ ...s, grant: identifier() })),
    });
    assert.equal(savedPerm.authorizations[0].expires_at, null, "explicit 0m stores permanent grant");

    const revoked = json("change_record", {
      operation: "grant-revoke-all", ciphertext: saved60.ciphertext, now: 1050, nonce: nonce(),
    });
    assert.deepEqual(revoked.authorizations, [], "grant-revoke-all clears all grants");
    assert.equal(vault_cmd_effect("grant-revoke-all"), "authorizations");
    function vault_cmd_effect(kind) { return json("vault_command_effect", { kind }); }
  });

  await t.test("approval inbox and dispatch accept hex and r_<ULID> IDs while rejecting unsafe IDs", () => {
    const hexId = "1".repeat(32);
    const ulidId = "r_01JXYZ0123456789ABCDEFGHJK";
    for (const validId of [hexId, ulidId]) {
      assert.equal(json("vault_approval_inbox", { kind: "can_fetch", id: validId, now: 100 }), true, `can_fetch ${validId}`);
      const plan = json("plan_browser_approval", {
        id: validId,
        now: 100,
        wire: { request_id: validId, expires: 200, digest: "d".repeat(64), accepts_lease: true },
        signed: { operation: "status", read_records: false, fingerprint: "f".repeat(64), agent: "Monoid", description: "", reason: "test" },
        entries: [],
        grants: "",
      });
      assert.ok(plan && plan.answer?.id === validId, `plan_browser_approval ${validId}`);
    }
    json("vault_approval_inbox", { kind: "clear", now: 100 });
    for (const badId of ["", "../escape", "a/b", "bad id", "..", "x".repeat(129)]) {
      assert.equal(json("vault_approval_inbox", { kind: "can_fetch", id: badId, now: 100 }), false, `reject can_fetch ${badId}`);
      const plan = json("plan_browser_approval", {
        id: badId,
        now: 100,
        wire: { request_id: badId, expires: 200, digest: "d".repeat(64), accepts_lease: true },
        signed: { operation: "status", read_records: false, fingerprint: "f".repeat(64), agent: "Monoid", description: "", reason: "test" },
        entries: [],
        grants: "",
      });
      assert.equal(plan, null, `reject plan_browser_approval ${badId}`);
    }
  });

  await t.test("vault_idle_timer ignores the first tab's stale expiry after a second-tab touch", () => {
    const timer = (kind, now, generation) => json("vault_idle_timer", { kind, now, generation });
    const first = timer("replace", 0);
    const next = timer("touch", 45_000);
    for (const action of [first, next]) {
      assert.equal(action.kind, "arm");
      assert.equal(action.delay, 300_000);
    }
    assert.notEqual(first.generation, next.generation);
    assert.equal(timer("expired", 300_000, first.generation).kind, "ignore");
    assert.equal(timer("expired", 345_000, next.generation).kind, "lock");
  });
  wasm.lock_vault();
  assert.throws(read, /Unlock the vault first/);
});
