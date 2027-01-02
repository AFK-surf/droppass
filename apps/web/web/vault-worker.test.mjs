import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { copyFile, mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { promisify } from "node:util";

const webDir = fileURLToPath(new URL(".", import.meta.url));

async function withStubbedWorker(run) {
  const dir = await mkdtemp(join(tmpdir(), "dp-worker-test-"));
  try {
    await copyFile(join(webDir, "vault-worker.mjs"), join(dir, "vault-worker.mjs"));
    await copyFile(join(webDir, "vault-sync.mjs"), join(dir, "vault-sync.mjs"));
    await writeFile(join(dir, "pion_wasm_rt_web.min.mjs"),
      `export function createPionRuntime() { return { imports: {}, bindExports() {} }; }\n`);
    await writeFile(join(dir, "encrypted-store.mjs"), `
      const k = key => JSON.stringify(key);
      const rows = () => globalThis.__rows;
      export async function openEncryptedStore() { return {}; }
      export async function readEncryptedRecord(_db, key) { return rows().get(k(key))?.value ?? null; }
      export async function listEncryptedRecords(_db, prefix) {
        return [...rows().values()].filter(({ key }) => prefix.every((p, i) => key[i] === p)).map(({ key, value }) => [key, value]);
      }
      export async function listEncryptedKeys(_db, prefix) {
        return (await listEncryptedRecords(_db, prefix)).map(([key]) => key);
      }
      export async function claimEncryptedRecord(_db, key, value) {
        if (rows().has(k(key))) return false;
        rows().set(k(key), { key, value });
        return true;
      }
      export async function commitEncryptedRecords(_db, writes) {
        for (const { key, value } of writes) {
          if (value === null) rows().delete(k(key));
          else rows().set(k(key), { key, value });
        }
      }
    `);
    return await run(pathToFileURL(join(dir, "vault-worker.mjs")).href, dir);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}

async function runIsolated(script, cwd) {
  const { stdout } = await promisify(execFile)(process.execPath, ["--input-type=module", "-e", script], { cwd });
  return JSON.parse(stdout.trim());
}

test("vault-worker publishes unzeroed lease half matching the sealed reply bundle", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    import { createHash } from "node:crypto";
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "a".repeat(32), item = "b".repeat(32), request = "c".repeat(32);
    const itemCipher = Buffer.from("item-ciphertext");
    globalThis.__rows = new Map();
    const put = (key, value) => __rows.set(JSON.stringify(key), { key, value });
    put(["vault", "active"], enc.encode(vault));
    put([vault, "items", item], new Uint8Array(itemCipher));
    put([vault, "bootstrap"], new Uint8Array([1]));
    let sealedRandom = null;
    const reply = {
      vault_browser_session: () => ({ id: vault, binding: "fixture", bearer: "BEARER", cloud: true, syncError: "" }),
      vault_command_effect: () => "respond",
      vault_approval_inbox: r => r.kind === "decide" ? { read_records: true, payload: {
        wire: { request_id: request, expires: 9e9, packet: "", bootstrap: "", accepts_lease: true },
        signed: { fingerprint: "f", fields: [], operation: "metadata", item, by_id: true }, item: { id: item }, options: [{ id: item, name: "X" }] } } : [],
      validate_browser_decision: () => ({ allow: true, item_id: item, item_ciphertext: itemCipher.toString("base64"),
        requested_id: item, requested_ciphertext: itemCipher.toString("base64"),
        grant: { operation: "grant-save", selected: [{ id: item, name: "X" }] }, audit: { item, action: "read", fields: "" }, blobs: [] }),
      change_record: r => r.operation === "grant-lease" ? { lease: { id: r.lease, expires: null }, ciphertext: btoa("grants+lease"), leases: [] }
        : r.operation === "log" ? null : { authorizations: [], ciphertext: r.operation === "grant-list" ? null : btoa("grants"), leases: [] },
      vault_idle_timer: () => ({ kind: "ignore" }),
      vault_notification_effect: () => ({ kind: "ignore" }),
    };
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const wasm = { memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {} };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    for (const op of [...Object.keys(reply), "profile4_step"]) wasm[op] = (ptr, size) => {
      const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
      if (op === "profile4_step") {
        if (body.lease) sealedRandom = Buffer.from(body.lease.random, "base64");
        return answer(enc.encode(JSON.stringify(body.responses.length ?
          { result: { won: true, leased: Boolean(body.lease) } } :
          { http: { method: "PUT", url: location.origin + "/v4/approvals/" + body.request_id + "/decision", headers: [], body: "" } })));
      }
      if (op === "change_record" && body.operation === "log") return answer(enc.encode(btoa("audit")));
      return answer(enc.encode(JSON.stringify(reply[op](body))));
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    let published = null;
    const calls = [];
    globalThis.fetch = async (url, init = {}) => {
      if (!String(url).startsWith("/v4/")) return {};
      calls.push([init.method, String(url).replace(vault, ":vault").replace(/leases\\/.*/, "leases/:id")]);
      if (String(url).includes("/leases/") && init.method === "PUT") published = JSON.parse(init.body);
      return new Response(null, { status: 204 });
    };
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const result = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "decide", id: request, allow: true, selected: [item] } });
    });
    const share = Buffer.from(published.share, "base64");
    const wantShare = sealedRandom.subarray(32, 64), wantToken = sealedRandom.subarray(64, 96);
    const sha = b => createHash("sha256").update(b).digest("base64url");
    console.log(JSON.stringify({
      error: result.error ?? null,
      calls,
      shareMatches: share.equals(wantShare),
      verifierMatches: published.verifier === sha(wantToken),
      verifierIsZeroHash: published.verifier === sha(Buffer.alloc(32)),
    }));
    process.exit(0);
  `, dir));
  assert.equal(output.error, null);
  assert.deepEqual(output.calls, [
    ["PUT", `/v4/approvals/${"c".repeat(32)}/decision`],
    ["PUT", "/v4/vaults/:vault/leases/:id"],
  ]);
  assert.equal(output.shareMatches, true, "PUT /leases share must match sealed bundle k_srv");
  assert.equal(output.verifierMatches, true, "PUT /leases verifier must match SHA-256(claim token)");
  assert.equal(output.verifierIsZeroHash, false, "PUT /leases verifier must never be SHA-256(zeroes)");
});

test("vault-worker agent-code command requests POST /v4/callers with bearer", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "a".repeat(32);
    globalThis.__rows = new Map([[JSON.stringify(["vault", "active"]), { key: ["vault", "active"], value: enc.encode(vault) }]]);
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const wasm = {
      memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {},
      vault_browser_session: () => answer(enc.encode(JSON.stringify({ id: vault, bearer: "SECRET_BEARER", cloud: true, syncError: "" }))),
      profile4_step: (ptr,size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        return answer(enc.encode(JSON.stringify(body.responses.length ?
          { result: { code: "K7M9P2QX4R8W", expires: 123456789 } } :
          { http: { method: "POST", url: location.origin + "/v4/callers", headers: [["Authorization","Bearer SECRET_BEARER"]], body: "" } })));
      },
      vault_command_effect: () => answer(enc.encode(JSON.stringify("agent-code"))),
      vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_idle_timer: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    const calls = [];
    globalThis.fetch = async (url, init = {}) => {
      if (String(url).startsWith("/v4/")) calls.push([init.method, String(url), new Headers(init.headers).get("Authorization") ?? ""]);
      return new Response("{}", { status: 201 });
    };
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const result = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "agent-code" } });
    });
    console.log(JSON.stringify({ calls, result }));
    process.exit(0);
  `, dir));
  assert.deepEqual(output.calls, [["POST", `/v4/callers`, "Bearer SECRET_BEARER"]]);
  assert.deepEqual(output.result.result, { agent_code: { code: "K7M9P2QX4R8W", expires: 123456789 } });
});

test("vault-worker persists audit only on unknown PUT /decision outcomes, not definite rejections", async () => {
  const cases = [
    { name: "network", status: null, expectAudit: true },
    { name: "503", status: 503, expectAudit: true },
    { name: "400", status: 400, expectAudit: false },
    { name: "401", status: 401, expectAudit: false },
    { name: "403", status: 403, expectAudit: false },
    { name: "404", status: 404, expectAudit: false },
    { name: "409", status: 409, expectAudit: false },
    { name: "410", status: 410, expectAudit: false },
    { name: "411", status: 411, expectAudit: false },
    { name: "413", status: 413, expectAudit: false },
  ];
  for (const c of cases) {
    const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
      const enc = new TextEncoder(), dec = new TextDecoder();
      const vault = "a".repeat(32), item = "b".repeat(32), request = "c".repeat(32);
      const itemCipher = Buffer.from("item-ciphertext");
      globalThis.__rows = new Map();
      const put = (key, value) => __rows.set(JSON.stringify(key), { key, value });
      put(["vault", "active"], enc.encode(vault));
      put([vault, "items", item], new Uint8Array(itemCipher));
      put([vault, "bootstrap"], new Uint8Array([1]));
      const reply = {
        vault_browser_session: () => ({ id: vault, binding: "fixture", bearer: "BEARER", cloud: true, syncError: "" }),
        vault_command_effect: () => "respond",
        vault_approval_inbox: r => r.kind === "decide" ? { read_records: true, payload: {
          wire: { request_id: request, expires: 9e9, packet: "", bootstrap: "", accepts_lease: false },
          signed: { fingerprint: "f", fields: [], operation: "metadata", item, by_id: true }, item: { id: item }, options: [{ id: item, name: "X" }] } } : [],
        validate_browser_decision: () => ({ allow: true, item_id: item, item_ciphertext: itemCipher.toString("base64"),
          requested_id: item, requested_ciphertext: itemCipher.toString("base64"),
          grant: { operation: "grant-save", selected: [{ id: item, name: "X" }] }, audit: { item, action: "read", fields: "" }, blobs: [] }),
        change_record: r => r.operation === "log" ? null : { authorizations: [], ciphertext: r.operation === "grant-list" ? null : btoa("grants"), leases: [] },
        vault_idle_timer: () => ({ kind: "ignore" }),
        vault_notification_effect: () => ({ kind: "ignore" }),
      };
      const memory = new WebAssembly.Memory({ initial: 64 });
      let top = 1024;
      const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
      const wasm = { memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {} };
      const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
        v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
      for (const op of [...Object.keys(reply), "profile4_step"]) wasm[op] = (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
      if (op === "profile4_step") {

        return answer(enc.encode(JSON.stringify(body.responses.length ?
          { result: { won: true, leased: Boolean(body.lease) } } :
          { http: { method: "PUT", url: location.origin + "/v4/approvals/" + body.request_id + "/decision", headers: [], body: "" } })));
      }
        if (op === "change_record" && body.operation === "log") return answer(enc.encode(btoa("audit")));
        return answer(enc.encode(JSON.stringify(reply[op](body))));
      };
      WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
      const status = ${JSON.stringify(c.status)};
      globalThis.fetch = async (url, init = {}) => {
        if (!String(url).startsWith("/v4/")) return {};
        if (init.method === "PUT" && String(url).endsWith("/decision")) {
          if (status === null) throw new TypeError("network lost");
          return { ok: false, status, json: async () => ({ error: "rejected" }) };
        }
        return { ok: true, status: 200, json: async () => ({}) };
      };
      globalThis.self = globalThis;
      globalThis.location = { origin: "https://sync.example" };
      Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
      const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
      await import(${JSON.stringify(workerUrl)});
      const result = await new Promise(resolve => {
        const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
        self.onconnect({ ports: [port] });
        port.onmessage({ data: { request: 1, kind: "decide", id: request, allow: true, selected: [item] } });
      });
      const auditCount = [...__rows.values()].filter(({ key }) => key[0] === vault && key[1] === "activity").length;
      const grantPresent = __rows.has(JSON.stringify([vault, "grants"]));
      console.log(JSON.stringify({ auditCount, grantPresent, hasError: Boolean(result.error) }));
      process.exit(0);
    `, dir));
    assert.equal(output.hasError, true, `${c.name}: command should report failure`);
    assert.equal(output.grantPresent, false, `${c.name}: grant must never commit without winning CAS`);
    assert.equal(output.auditCount, c.expectAudit ? 1 : 0, `${c.name}: unexpected auditCount`);
  }
});

test("vault-worker one-time approval omits grant/lease and commits audit on CAS win", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const vault = "a".repeat(32);
    const item = "b".repeat(32);
    const request = "c".repeat(32);
    const enc = new TextEncoder();
    const dec = new TextDecoder();
    const itemCipher = Buffer.from("item-cipher");
    globalThis.__rows = new Map();
    const put = (key, value) => __rows.set(JSON.stringify(key), { key, value });
    put(["vault", "active"], enc.encode(vault));
    put([vault, "items", item], new Uint8Array(itemCipher));
    put([vault, "bootstrap"], new Uint8Array([1]));
    let seenCommand = null;
    const reply = {
      vault_browser_session: () => ({ id: vault, binding: "fixture", bearer: "BEARER", cloud: true, syncError: "" }),
      vault_command_effect: () => "respond",
      vault_approval_inbox: r => r.kind === "decide" ? { read_records: true, payload: {
        wire: { request_id: request, expires: 9e9, packet: "", bootstrap: "", accepts_lease: true },
        signed: { fingerprint: "f", fields: [], operation: "metadata", item, by_id: true }, item: { id: item }, options: [{ id: item, name: "X" }] } } : [],
      validate_browser_decision: body => {
        seenCommand = body.command;
        return { allow: true, item_id: item, item_ciphertext: itemCipher.toString("base64"),
          requested_id: item, requested_ciphertext: itemCipher.toString("base64"),
          audit: { item, action: "read", fields: "" }, blobs: [] };
      },
      change_record: () => ({ authorizations: [], ciphertext: null, leases: [] }),
      vault_idle_timer: () => ({ kind: "ignore" }),
      vault_notification_effect: () => ({ kind: "ignore" }),
    };
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const wasm = { memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {} };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    for (const op of [...Object.keys(reply), "profile4_step"]) wasm[op] = (ptr, size) => {
      const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
      if (op === "profile4_step") {

        return answer(enc.encode(JSON.stringify(body.responses.length ?
          { result: { won: true, leased: Boolean(body.lease) } } :
          { http: { method: "PUT", url: location.origin + "/v4/approvals/" + body.request_id + "/decision", headers: [], body: "" } })));
      }
      if (op === "change_record" && body.operation === "log") return answer(enc.encode(btoa("audit")));
      return answer(enc.encode(JSON.stringify(reply[op](body))));
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.fetch = async () => new Response("{}");
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const result = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "decide", id: request, allow: true, selected: [item], one_time: true } });
    });
    const auditCount = [...__rows.values()].filter(({ key }) => key[0] === vault && key[1] === "activity").length;
    const grantPresent = __rows.has(JSON.stringify([vault, "grants"]));
    console.log(JSON.stringify({ auditCount, grantPresent, oneTime: seenCommand?.one_time, hasError: Boolean(result.error) }));
    process.exit(0);
  `, dir));
  assert.equal(output.hasError, false);
  assert.equal(output.oneTime, true);
  assert.equal(output.grantPresent, false, "one-time approval must never store a grant");
  assert.equal(output.auditCount, 1, "one-time approval still commits its read audit");
});

test("security alerts preserve member sub across sign-out/reattach, trust-member clears only target pin, recheck never clears SuccessionDetected", async () => {
  const { readFileSync } = await import("node:fs");
  const { attachVault, syncVault, normalizeSecurityAlert, trustMemberIdentity, recheckSecurityAlert, encodeBase64 } =
    await import(pathToFileURL(join(webDir, "vault-sync.mjs")).href);
  const workerSrc = readFileSync(join(webDir, "vault-worker.mjs"), "utf8");
  const signOut = workerSrc.slice(
    workerSrc.indexOf('case "sign-out": {'),
    workerSrc.indexOf('case "lock":', workerSrc.indexOf('case "sign-out": {')),
  );
  assert.match(signOut, /key: \[id, "cloud"\], value: null/);
  assert.match(signOut, /key: \[id, "p4", "binding"\], value: null/);
  assert.doesNotMatch(signOut, /security_alert/);
  assert.doesNotMatch(signOut, /"backup"/);

  assert.equal(normalizeSecurityAlert("pinned_key_mismatch:usr_mallory"), "pinned_key_mismatch:usr_mallory");
  assert.equal(normalizeSecurityAlert("Error: pinned_key_mismatch: usr_bob "), "pinned_key_mismatch:usr_bob");
  assert.equal(normalizeSecurityAlert("rollback_detected"), "rollback_detected");
  assert.equal(normalizeSecurityAlert("invalid_transition"), "SuccessionDetected");

  const encode = s => new TextEncoder().encode(s);
  const decode = b => new TextDecoder().decode(b);
  const makeStore = () => ({
    async readEncryptedRecord(db, k) { return db.get(JSON.stringify(k)) ?? null; },
    async listEncryptedKeys() { return []; },
    async listEncryptedRecords() { return []; },
    async commitEncryptedRecords(db, changes) {
      for (const { key, value } of changes) {
        if (value === null) db.delete(JSON.stringify(key));
        else db.set(JSON.stringify(key), value);
      }
    },
  });

  // Web review regression: sign-out and re-attachment keep security alerts blocking sync.
  for (const saved of ["pinned_key_mismatch:usr_mallory", "rollback_detected"]) {
    const db = new Map();
    const store = makeStore();
    const id = "a".repeat(32), remote = "b".repeat(32);
    const alertKey = [id, "p4", "security_alert"];
    await attachVault(db, id, encodeBase64(encode("first")), remote, store);
    await store.commitEncryptedRecords(db, [{ key: alertKey, value: encode(saved) }]);
    await store.commitEncryptedRecords(db, [{ key: [id, "cloud"], value: null }, { key: [id, "p4", "binding"], value: null }]);
    const binding = encodeBase64(encode("second"));
    await attachVault(db, id, binding, remote, store);
    assert.deepEqual(await store.readEncryptedRecord(db, alertKey), encode(saved));
    await assert.rejects(
      syncVault(db, { id, binding, alert: "" }, null, null, store, () => { throw new Error("unexpected network call"); }),
      /Security alert blocks sync/,
    );
  }

  // trustMemberIdentity only clears the target member's pin and rejects wrong sub.
  {
    const db = new Map();
    const store = makeStore();
    const id = "c".repeat(32);
    const alertKey = [id, "p4", "security_alert"];
    const wmKey = [id, "p4", "watermark"];
    await store.commitEncryptedRecords(db, [
      { key: alertKey, value: encode("pinned_key_mismatch:usr_bob") },
      { key: wmKey, value: encode("old-wm") },
    ]);
    const transport = { id, binding: "bind", alert: "pinned_key_mismatch:usr_bob" };
    await assert.rejects(
      trustMemberIdentity(db, transport, "usr_alice", null, store, () => { throw new Error("must not run"); }),
      /cannot be acknowledged/,
    );
    let sawOp = null, sawSub = null;
    await trustMemberIdentity(db, transport, "usr_bob", null, store, async (op, args) => {
      sawOp = op; sawSub = args.sub;
      return { watermark: encodeBase64(encode("new-wm")) };
    });
    assert.equal(sawOp, "trust-member");
    assert.equal(sawSub, "usr_bob");
    assert.equal(transport.alert, "");
    assert.equal(await store.readEncryptedRecord(db, alertKey), null);
    assert.equal(decode(await store.readEncryptedRecord(db, wmKey)), "new-wm");
  }

  // recheckSecurityAlert never auto-clears SuccessionDetected, clears rollback only after clean sync.
  {
    const db = new Map();
    const store = makeStore();
    const id = "d".repeat(32);
    const alertKey = [id, "p4", "security_alert"];
    await store.commitEncryptedRecords(db, [{ key: alertKey, value: encode("SuccessionDetected") }]);
    const t1 = { id, binding: "bind", alert: "SuccessionDetected" };
    await assert.rejects(recheckSecurityAlert(db, t1, null, async () => [], store, () => { throw new Error("no sync"); }), /SuccessionDetected/);
    assert.equal(t1.alert, "SuccessionDetected");

    await store.commitEncryptedRecords(db, [{ key: alertKey, value: encode("rollback_detected") }]);
    const t2 = { id, binding: "bind", alert: "rollback_detected" };
    await assert.rejects(recheckSecurityAlert(db, t2, null, async () => [], store, async () => { throw new Error("rollback_detected"); }), /rollback_detected/);
    assert.equal(decode(await store.readEncryptedRecord(db, alertKey)), "rollback_detected");

    await recheckSecurityAlert(db, t2, null, async () => [], store, async () => ({
      watermark: encodeBase64(encode("verified-wm")), edits: [], succession: false,
    }));
    assert.equal(t2.alert, "");
    assert.equal(await store.readEncryptedRecord(db, alertKey), null);
  }
});

test("confirm-backup deletes persisted recovery backup and restore reads it back", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "e".repeat(32);
    globalThis.__rows = new Map();
    const put = (key, value) => __rows.set(JSON.stringify(key), { key, value });
    put(["vault", "active"], enc.encode(vault));
    put([vault, "bootstrap"], new Uint8Array([1]));
    put([vault, "cloud"], new Uint8Array([1]));
    put([vault, "p4", "binding"], enc.encode("bind"));
    put([vault, "p4", "backup"], enc.encode("sealed-phrase"));
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const wasm = { memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {} };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const handlers = {
      vault_browser_session: () => ({ id: vault, binding: "bind", bearer: "B", cloud: true, syncError: "" }),
      vault_browser_catalog: () => ({ active: vault, catalog: { vaults: [{ id: vault, name: "V" }] }, settings: {} }),
      change_record: () => ({ authorizations: [], ciphertext: null, leases: [] }),
      vault_idle_timer: () => ({ kind: "ignore" }),
      vault_notification_effect: () => ({ kind: "ignore" }),
    };
    for (const op of [...Object.keys(handlers), "profile4_step"]) wasm[op] = (ptr, size) => {
      const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
      if (op === "profile4_step") {
        const phrase = body.backup ? "word1 word2" : "";
        return answer(enc.encode(JSON.stringify({ result: { remote: "f".repeat(32), bearer: "B", phrase } })));
      }
      return answer(enc.encode(JSON.stringify(handlers[op](body))));
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.fetch = async () => new Response("{}");
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const confirmReply = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "confirm-backup" } });
    });
    console.log(JSON.stringify({
      error: confirmReply.error ?? null,
      phraseAfterConfirm: confirmReply.result?.phrase,
      backupStillPresent: __rows.has(JSON.stringify([vault, "p4", "backup"])),
    }));
    process.exit(0);
  `, dir));
  assert.equal(output.error, null);
  assert.equal(output.phraseAfterConfirm, "");
  assert.equal(output.backupStillPresent, false);
});

test("watchVault invokes onOpen on connect so missed approvals are backfilled", async () => {
  const { watchVault } = await import(pathToFileURL(join(webDir, "vault-sync.mjs")).href);
  const origSelf = globalThis.self;
  const origWS = globalThis.WebSocket;
  const sent = [];
  let opened = 0;
  try {
    globalThis.self = { location: { origin: "https://sync.example" } };
    globalThis.WebSocket = class {
      constructor() {
        this.listeners = {};
        queueMicrotask(() => {
          for (const fn of this.listeners.open || []) fn();
          for (const fn of this.listeners.close || []) fn();
        });
      }
      addEventListener(type, fn) { (this.listeners[type] ||= []).push(fn); }
      send(msg) { sent.push(msg); }
      close() {}
    };
    const ac = new AbortController();
    await watchVault({ id: "a".repeat(32), bearer: "TOK" }, ac.signal, () => {}, { onOpen: () => { opened += 1; } });
    assert.deepEqual(sent, ["TOK"]);
    assert.equal(opened, 1);
  } finally {
    globalThis.self = origSelf;
    globalThis.WebSocket = origWS;
  }
});

test("backfillApprovals lists /v4/vaults/:id/approvals and forwards hex and r_<ULID> IDs while rejecting unsafe IDs", async t => {
  const { readFileSync } = await import("node:fs");
  const vm = await import("node:vm");
  const { requestVault } = await import(pathToFileURL(join(webDir, "vault-sync.mjs")).href);
  const workerSrc = readFileSync(join(webDir, "vault-worker.mjs"), "utf8");
  const start = workerSrc.indexOf("async function backfillApprovals(");
  const end = workerSrc.indexOf("async function notificationEffect(", start);
  assert.ok(start >= 0 && end > start);
  const backfillSource = workerSrc.slice(start, end).trim();

  const vault = "a".repeat(32);
  const hex = "1".repeat(32);
  const card = "r_01JXYZ0123456789ABCDEFGHJK";
  const expectedPath = `/v4/vaults/${vault}/approvals`;
  const requests = [];
  const opened = [];
  t.mock.method(globalThis, "fetch", async (path, init) => {
    requests.push(`${init.method} ${path}`);
    if (path !== expectedPath) return Response.json({ error: "not_found" }, { status: 404 });
    return Response.json({
      approvals: [
        { status: "pending", req_id: hex },
        { status: "pending", req_id: card },
        { status: "resolved", req_id: "r_01RESOLVED00000000000000" },
        { status: "pending", req_id: "" },
        { status: "pending", req_id: "../escape" },
        { status: "pending", req_id: "a/b" },
        { status: "pending", req_id: "bad id" },
        { status: "pending", req_id: "x".repeat(129) },
      ],
    });
  });
  const backfillApprovals = vm.runInNewContext(`${backfillSource}\nbackfillApprovals`, {
    currentTransport: () => ({ remote: vault, bearer: "placeholder" }),
    alertForVault: () => "",
    requestVault,
    receiveApproval: async (_db, id) => opened.push(id),
  });
  await backfillApprovals({});
  assert.deepEqual(requests, [`GET ${expectedPath}`]);
  assert.deepEqual(opened, [hex, card]);

  const notificationSrc = workerSrc.slice(end, workerSrc.indexOf("async function manageAuthorizations(", end));
  assert.match(notificationSrc, /event\.event === "approval\.created" && typeof event\.req_id === "string" && \/\^\[A-Za-z0-9_-\]\{1,128\}\$\/\.test\(event\.req_id\)/);
});

test("openVault open-saved preserves restored pending backup phrase in first reply", async () => {
  const { readFileSync } = await import("node:fs");
  const vm = await import("node:vm");
  const workerSrc = readFileSync(join(webDir, "vault-worker.mjs"), "utf8");
  const take = (name, next) => {
    const a = workerSrc.indexOf(`async function ${name}(`);
    const b = workerSrc.indexOf(`async function ${next}(`, a);
    assert.ok(a >= 0 && b > a);
    return workerSrc.slice(a, b);
  };
  const selected = "a".repeat(32);
  const phrase = "synthetic-pending";
  const block = [take("status", "planCatalog"), take("openedVaultState", "handle"), "({openVault,status})"].join("\n");
  const api = vm.runInNewContext(block, {
    text: new TextDecoder(),
    activeKey: ["vault", "active"],
    self: { location: { origin: "https://sync.example.org" } },
    planCatalog: async () => ({ active: selected, catalog: { vaults: [] }, settings: {} }),
    currentSession: () => ({ id: selected, cloud: true, phrase }),
    useService: async () => ({ source: "read-local", register: false, persist: false, id: selected, cloud: true, synchronize: true }),
    activeOrgVaultId: () => "",
    alertForVault: () => "",
    alertMatchesOtherVault: () => false,
    orgVaultDisplayName: row => `团队库 · ${row.org_id}`,
    readEncryptedRecord: async (_db, key) => key[0] === "vault" ? new TextEncoder().encode(selected) : new Uint8Array([1, 2, 3]),
    unlockBootstrap: async () => ({ id: selected }),
    sessionEffect: () => {},
    replaceSession: async () => {},
    synchronize: async () => {},
    listItems: async () => [],
    manageAuthorizations: async () => ({}),
  });
  const reply = await api.openVault({}, { kind: "open-saved" }, true);
  assert.equal(reply.unlocked, true);
  assert.equal(reply.phrase, phrase);
  assert.equal((await api.status({})).phrase, phrase);
});

test("loginProfile persists encrypted backup and keeps pending phrase when vault discovery fails", async () => {
  const { readFileSync } = await import("node:fs");
  const vm = await import("node:vm");
  const workerSrc = readFileSync(join(webDir, "vault-worker.mjs"), "utf8");
  const start = workerSrc.indexOf("async function loginProfile(");
  const end = workerSrc.indexOf("function currentSession(", start);
  assert.ok(start >= 0 && end > start);
  const loginSrc = workerSrc.slice(start, end);

  const id = "b".repeat(32);
  const phrase = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art";
  const backupBytes = new Uint8Array([9, 8, 7, 6]);
  const backupB64 = Buffer.from(backupBytes).toString("base64");
  const writes = [];
  let attached = false;
  let restored = false;

  const ctx = {
    connected: null,
    readEncryptedRecord: async () => new Uint8Array(96),
    commitEncryptedRecords: async (_db, entries) => { writes.push(...entries); },
    encodeBase64: (b) => Buffer.from(b).toString("base64"),
    decodeBase64: (s) => new Uint8Array(Buffer.from(s, "base64")),
    profile4: async (op) => {
      assert.equal(op, "login");
      return {
        binding: "",
        phrase,
        backup: backupB64,
        remote: "",
        vaults: [],
        vault_error: "HTTP 503: upstream unavailable",
      };
    },
    useService: async () => ({}),
    attachVault: async () => { attached = true; },
    restoreProfile: async () => { restored = true; },
    sessionEffect: () => {},
    normalizeOrgVaults: () => [],
    orgVaultsKey: vid => [vid, "p4", "org_vaults"],
    utf8: new TextEncoder(),
  };
  const loginProfile = vm.runInNewContext(`${loginSrc}\nloginProfile`, ctx);
  await assert.rejects(
    () => loginProfile({}, id, { kind: "connect", jwt: "stub-jwt" }),
    /HTTP 503: upstream unavailable/,
  );
  assert.equal(attached, false);
  assert.equal(restored, false);
  assert.equal(writes.length, 1);
  assert.deepEqual(Array.from(writes[0].key), [id, "p4", "backup"]);
  assert.deepEqual(Array.from(writes[0].value), Array.from(backupBytes));
  assert.equal(ctx.connected.id, id);
  assert.equal(ctx.connected.phrase, phrase);
});

test("W6-Fix4: replaceSession commits active vault before restoreProfile and rolls back on failure", async () => {
  const { readFileSync } = await import("node:fs");
  const vm = await import("node:vm");
  const workerSrc = readFileSync(join(webDir, "vault-worker.mjs"), "utf8");
  const start = workerSrc.indexOf("async function replaceSession(");
  const end = workerSrc.indexOf("function publish(", start);
  assert.ok(start >= 0 && end > start);
  const fnSrc = workerSrc.slice(start, end);

  const id = "a".repeat(32);
  const events = [];
  let activeBound = false;
  let clearedAlerts = 0;
  const ctx = {
    connected: { id },
    selectedOrgVaultId: "org1",
    clearAllAlerts() { clearedAlerts += 1; },
    database: Promise.resolve({}),
    wasmExports: { lock_vault: () => { activeBound = false; events.push("lock"); } },
    useService: async () => ({}),
    notificationEffect: async () => {},
    approvalInbox: async () => [],
    finishApproval: () => {},
    sessionEffect: (kind, data) => {
      events.push(`session:${kind}:${data.cloud}`);
      if (kind === "commit") activeBound = true;
    },
    restoreProfile: async () => {
      events.push(`restore:bound=${activeBound}`);
      if (!activeBound) throw new Error("Unlock the vault first");
    },
    idleEffect: async () => {},
  };
  const replaceSession = vm.runInNewContext(`${fnSrc}\nreplaceSession`, ctx);
  await replaceSession(true, id);
  assert.deepEqual(events, ["session:commit:true", "restore:bound=true"]);
  assert.equal(ctx.selectedOrgVaultId, "");
  assert.equal(clearedAlerts, 1);

  // Failure rollback clears connected and locks vault.
  events.length = 0;
  ctx.connected = { id };
  ctx.restoreProfile = async () => { throw new Error("corrupt binding"); };
  await assert.rejects(() => replaceSession(true, id), /corrupt binding/);
  assert.equal(ctx.connected, null);
  assert.equal(clearedAlerts, 3);
  assert.ok(events.includes("lock"));
});

test("W6-Fix4: confirm-backup deletes p4/backup and clears phrase", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "a".repeat(32);
    globalThis.__rows = new Map([
      [JSON.stringify(["vault", "active"]), { key: ["vault", "active"], value: enc.encode(vault) }],
      [JSON.stringify([vault, "bootstrap"]), { key: [vault, "bootstrap"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "cloud"]), { key: [vault, "cloud"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "p4", "backup"]), { key: [vault, "p4", "backup"], value: enc.encode("sealed-phrase") }],
    ]);
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const wasm = {
      memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {},
      vault_browser_session: () => answer(enc.encode(JSON.stringify({ id: vault, cloud: true, syncError: "" }))),
      vault_browser_catalog: () => answer(enc.encode(JSON.stringify({ active: vault, catalog: { vaults: [{ id: vault, name: "个人" }] }, settings: {} }))),
      vault_command_effect: () => answer(enc.encode(JSON.stringify("load"))),
      vault_idle_timer: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_approval_inbox: () => answer(enc.encode("[]")),
      vault_one_password_import: () => answer(enc.encode("{}")),
      change_record: () => answer(enc.encode(JSON.stringify({ authorizations: [] }))),
      profile4_step: () => answer(enc.encode(JSON.stringify({ result: {} }))),
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const reply = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "confirm-backup" } });
    });
    console.log(JSON.stringify({
      error: reply.error ?? null,
      phrase: reply.result?.phrase ?? null,
      backupStillExists: __rows.has(JSON.stringify([vault, "p4", "backup"])),
    }));
    process.exit(0);
  `, dir));
  assert.equal(output.error, null);
  assert.equal(output.phrase, "");
  assert.equal(output.backupStillExists, false);
});

test("W6-Fix4: restricted storage SecurityError returns clean error instead of hanging", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const wasm = {
      memory, pion_plugin_alloc: alloc, pion_plugin_free() {}, lock_vault() {}, discard_staged_vault() {},
      vault_browser_session: () => answer(enc.encode("null")),
      vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", {
      value: { locks: { request: async () => { throw new Error("SecurityError: Storage access denied"); } } },
      configurable: true,
    });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const reply = await new Promise(resolve => {
      const port = { postMessage: m => { if (m.request === 1) resolve(m); }, close() {} };
      self.onconnect({ ports: [port] });
      port.onmessage({ data: { request: 1, kind: "load" } });
    });
    console.log(JSON.stringify({ error: reply.error ?? null }));
    process.exit(0);
  `, dir));
  assert.match(output.error, /SecurityError/);
});

test("W6-Fix4: org team vault directory is exposed on status, switches without lock, and isolates records", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "a".repeat(32), orgVault = "d".repeat(32), personalItem = "1".repeat(32), orgItem = "2".repeat(32);
    const orgList = [{ vault_id: orgVault, org_id: "org_acme", role: "member" }];
    globalThis.__rows = new Map([
      [JSON.stringify(["vault", "active"]), { key: ["vault", "active"], value: enc.encode(vault) }],
      [JSON.stringify([vault, "bootstrap"]), { key: [vault, "bootstrap"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "cloud"]), { key: [vault, "cloud"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "p4", "org_vaults"]), { key: [vault, "p4", "org_vaults"], value: enc.encode(JSON.stringify(orgList)) }],
      [JSON.stringify([vault, "p4", "binding"]), { key: [vault, "p4", "binding"], value: enc.encode("bind") }],
      [JSON.stringify([vault, "items", personalItem]), { key: [vault, "items", personalItem], value: enc.encode("p-cipher") }],
      [JSON.stringify([vault, "p4", "org", orgVault, "items", orgItem]), { key: [vault, "p4", "org", orgVault, "items", orgItem], value: enc.encode("o-cipher") }],
    ]);
    let lockCount = 0;
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const wasm = {
      memory, pion_plugin_alloc: alloc, pion_plugin_free() {},
      lock_vault() { lockCount += 1; },
      discard_staged_vault() {},
      unlock_vault: () => answer(enc.encode(vault)),
      vault_setup_plan: () => answer(enc.encode(JSON.stringify({ source: "read-local", persist: false, id: vault, cloud: true, register: false, synchronize: false }))),
      vault_browser_session: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.kind === "transport") return answer(enc.encode(JSON.stringify({ id: vault, cloud: true })));
        return answer(enc.encode(JSON.stringify({ id: vault, cloud: true, remote: vault, syncError: "" })));
      },
      vault_browser_catalog: () => answer(enc.encode(JSON.stringify({ active: vault, catalog: { vaults: [{ id: vault, name: "个人" }] }, settings: {} }))),
      vault_command_effect: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.kind === "open-saved") return answer(enc.encode(JSON.stringify("open-saved")));
        if (body.kind === "switch") return answer(enc.encode(JSON.stringify("switch")));
        return answer(enc.encode(JSON.stringify(body.kind)));
      },
      vault_idle_timer: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_approval_inbox: () => answer(enc.encode("[]")),
      vault_one_password_import: () => answer(enc.encode("{}")),
      change_record: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.operation === "show") return answer(enc.encode(JSON.stringify({ id: body.id, name: body.id === orgItem ? "Org Secret" : "Personal Secret", fields: [] })));
        return answer(enc.encode(JSON.stringify({ authorizations: [] })));
      },
      profile4_step: () => answer(enc.encode(JSON.stringify({ result: { remote: vault, bearer: "tok", phrase: "" } }))),
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const send = (port, data) => new Promise(resolve => {
      port.postMessage = m => { if (m.request === data.request) resolve(m); };
      port.onmessage({ data });
    });
    const port = { postMessage() {}, close() {} };
    self.onconnect({ ports: [port] });
    const unlocked = await send(port, { request: 1, kind: "open-saved", password: "pw" });
    const switchedOrg = await send(port, { request: 2, kind: "switch", id: orgVault });
    const switchedPersonal = await send(port, { request: 3, kind: "switch", id: vault });
    console.log(JSON.stringify({
      error: unlocked.error || switchedOrg.error || switchedPersonal.error || null,
      lockCount,
      vaultIds: unlocked.result?.vaults?.map(v => v.id),
      personalItems: unlocked.result?.items?.map(i => i.name),
      orgActiveId: switchedOrg.result?.id,
      orgItems: switchedOrg.result?.items?.map(i => i.name),
      backActiveId: switchedPersonal.result?.id,
      backItems: switchedPersonal.result?.items?.map(i => i.name),
    }));
    process.exit(0);
  `, dir));
  assert.equal(output.error, null);
  assert.equal(output.lockCount, 0);
  assert.deepEqual(output.vaultIds, ["a".repeat(32), "d".repeat(32)]);
  assert.deepEqual(output.personalItems, ["Personal Secret"]);
  assert.equal(output.orgActiveId, "d".repeat(32));
  assert.deepEqual(output.orgItems, ["Org Secret"]);
  assert.equal(output.backActiveId, "a".repeat(32));
  assert.deepEqual(output.backItems, ["Personal Secret"]);
});

test("W6-Fix8 (M09): switching to personal vault while already active never locks (cloud & local-only)", async () => {
  for (const isCloud of [true, false]) {
    const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
      const enc = new TextEncoder(), dec = new TextDecoder();
      const vault = "a".repeat(32), orgVault = "d".repeat(32);
      const isCloud = ${JSON.stringify(isCloud)};
      globalThis.__rows = new Map([
        [JSON.stringify(["vault", "active"]), { key: ["vault", "active"], value: enc.encode(vault) }],
        [JSON.stringify([vault, "bootstrap"]), { key: [vault, "bootstrap"], value: new Uint8Array([1]) }],
      ]);
      if (isCloud) {
        __rows.set(JSON.stringify([vault, "cloud"]), { key: [vault, "cloud"], value: new Uint8Array([1]) });
        __rows.set(JSON.stringify([vault, "p4", "binding"]), { key: [vault, "p4", "binding"], value: enc.encode("bind") });
        __rows.set(JSON.stringify([vault, "p4", "org_vaults"]), {
          key: [vault, "p4", "org_vaults"],
          value: enc.encode(JSON.stringify([{ vault_id: orgVault, org_id: "org_acme", role: "member" }])),
        });
      }
      let lockCount = 0;
      let unlocked = false;
      const savedNames = [];
      const memory = new WebAssembly.Memory({ initial: 64 });
      let top = 1024;
      const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
      const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
        v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
      const fail = msg => {
        const bytes = enc.encode(msg);
        const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
        v.setInt32(0, 0, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at);
      };
      const wasm = {
        memory, pion_plugin_alloc: alloc, pion_plugin_free() {},
        lock_vault() { lockCount += 1; unlocked = false; },
        discard_staged_vault() {},
        unlock_vault: () => { unlocked = true; return answer(enc.encode(vault)); },
        vault_setup_plan: () => answer(enc.encode(JSON.stringify({ source: "read-local", persist: false, id: vault, cloud: isCloud, register: false, synchronize: false }))),
        vault_browser_session: (ptr, size) => {
          const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
          if (body.kind === "commit") unlocked = true;
          if (!unlocked) return answer(enc.encode("null"));
          if (body.kind === "transport") return answer(enc.encode(JSON.stringify(isCloud ? { id: vault, cloud: true } : null)));
          return answer(enc.encode(JSON.stringify({ id: vault, cloud: isCloud, remote: isCloud ? vault : "", syncError: "" })));
        },
        vault_browser_catalog: (_ptr, _size) => answer(enc.encode(JSON.stringify({ active: vault, catalog: { vaults: [{ id: vault, name: "个人" }] }, settings: {} }))),
        vault_command_effect: (ptr, size) => {
          const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
          if (body.kind === "save") return answer(enc.encode(JSON.stringify("write")));
          return answer(enc.encode(JSON.stringify(body.kind)));
        },
        vault_idle_timer: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
        vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
        vault_approval_inbox: () => answer(enc.encode("[]")),
        vault_one_password_import: () => answer(enc.encode("{}")),
        change_record: (ptr, size) => {
          const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
          if (!unlocked) return fail("Unlock the vault first");
          if (body.operation === "save") {
            savedNames.push(body.draft.name);
            return answer(enc.encode(JSON.stringify({ ciphertext: btoa(body.draft.name), blobs: [], activity: "created" })));
          }
          if (body.operation === "log") return answer(enc.encode(btoa("log")));
          if (body.operation === "show") return answer(enc.encode(JSON.stringify({ id: body.id, name: atob(body.ciphertext), fields: [] })));
          return answer(enc.encode(JSON.stringify({ authorizations: [] })));
        },
        profile4_step: (ptr, size) => {
          const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
          if (body.operation === "restore") return answer(enc.encode(JSON.stringify({ result: { remote: vault, bearer: "tok", phrase: "" } })));
          if (body.operation === "directory") return answer(enc.encode(JSON.stringify({ result: { vaults: [{ vault_id: orgVault, org_id: "org_acme", role: "member" }] } })));
          if (body.operation === "sync") return answer(enc.encode(JSON.stringify({ result: { watermark: btoa("wm"), edits: [], succession: false } })));
          return answer(enc.encode(JSON.stringify({ result: {} })));
        },
      };
      WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
      globalThis.self = globalThis;
      globalThis.location = { origin: "https://sync.example" };
      Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
      const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
      await import(${JSON.stringify(workerUrl)});
      const send = (port, data) => new Promise(resolve => {
        port.postMessage = m => { if (m.request === data.request) resolve(m); };
        port.onmessage({ data });
      });
      const port = { postMessage() {}, close() {} };
      const port2 = { postMessage() {}, close() {} };
      self.onconnect({ ports: [port] });
      self.onconnect({ ports: [port2] });
      const broadcasts = [];
      port2.postMessage = m => { if (m.event === "state") broadcasts.push(m.result); };
      const opened = await send(port, { request: 1, kind: "open-saved", password: "pw" });
      const reswitch1 = await send(port, { request: 2, kind: "switch", id: vault });
      const save1 = await send(port, { request: 3, kind: "save", draft: { name: "AfterReswitch1", url: "", fields: [] } });
      let reswitchAfterOrg = null;
      let save2 = null;
      if (isCloud) {
        await send(port, { request: 4, kind: "switch", id: orgVault });
        await send(port, { request: 5, kind: "switch", id: vault });
        reswitchAfterOrg = await send(port, { request: 6, kind: "switch", id: vault });
        save2 = await send(port, { request: 7, kind: "save", draft: { name: "AfterOrgBounce", url: "", fields: [] } });
      }
      console.log(JSON.stringify({
        lockCount,
        openedUnlocked: opened.result?.unlocked ?? false,
        reswitch1Error: reswitch1.error ?? null,
        reswitch1Unlocked: reswitch1.result?.unlocked ?? false,
        reswitch1Id: reswitch1.result?.id ?? null,
        save1Error: save1.error ?? null,
        reswitchAfterOrgUnlocked: reswitchAfterOrg?.result?.unlocked ?? null,
        save2Error: save2?.error ?? null,
        savedNames,
        broadcastUnlocked: broadcasts.some(b => b.id === vault && b.unlocked === true),
      }));
      process.exit(0);
    `, dir));
    assert.equal(output.lockCount, 0, `cloud=${isCloud}: switching to active personal vault must never lock`);
    assert.equal(output.openedUnlocked, true);
    assert.equal(output.reswitch1Error, null);
    assert.equal(output.reswitch1Unlocked, true);
    assert.equal(output.reswitch1Id, "a".repeat(32));
    assert.equal(output.save1Error, null);
    assert.equal(output.broadcastUnlocked, true);
    if (isCloud) {
      assert.equal(output.reswitchAfterOrgUnlocked, true);
      assert.equal(output.save2Error, null);
      assert.deepEqual(output.savedNames, ["AfterReswitch1", "AfterOrgBounce"]);
    } else {
      assert.deepEqual(output.savedNames, ["AfterReswitch1"]);
    }
  }
});

test("W6-Fix8 (M05/M07/M08): org pinned_key_mismatch is isolated per vault and never blocks personal or other org writes", async () => {
  const output = await withStubbedWorker((workerUrl, dir) => runIsolated(`
    const enc = new TextEncoder(), dec = new TextDecoder();
    const vault = "a".repeat(32), orgA = "d".repeat(32), orgB = "e".repeat(32);
    const orgList = [
      { vault_id: orgA, org_id: "org_alpha", role: "member" },
      { vault_id: orgB, org_id: "org_beta", role: "member" },
    ];
    globalThis.__rows = new Map([
      [JSON.stringify(["vault", "active"]), { key: ["vault", "active"], value: enc.encode(vault) }],
      [JSON.stringify([vault, "bootstrap"]), { key: [vault, "bootstrap"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "cloud"]), { key: [vault, "cloud"], value: new Uint8Array([1]) }],
      [JSON.stringify([vault, "p4", "binding"]), { key: [vault, "p4", "binding"], value: enc.encode("bind") }],
      [JSON.stringify([vault, "p4", "org_vaults"]), { key: [vault, "p4", "org_vaults"], value: enc.encode(JSON.stringify(orgList)) }],
      [JSON.stringify([vault, "p4", "org", orgA, "watermark"]), { key: [vault, "p4", "org", orgA, "watermark"], value: enc.encode("wm-a") }],
      [JSON.stringify([vault, "p4", "org", orgB, "watermark"]), { key: [vault, "p4", "org", orgB, "watermark"], value: enc.encode("wm-b") }],
    ]);
    let orgAMismatch = true;
    let orgBMismatch = false;
    const pushedEvents = [];
    const memory = new WebAssembly.Memory({ initial: 64 });
    let top = 1024;
    const alloc = size => { const at = top; top += (size + 15) & ~7; return at; };
    const answer = bytes => { const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 1, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at); };
    const fail = msg => {
      const bytes = enc.encode(msg);
      const at = alloc(8 + bytes.length); const v = new DataView(memory.buffer, at, 8);
      v.setInt32(0, 0, true); v.setInt32(4, bytes.length, true); new Uint8Array(memory.buffer, at + 8, bytes.length).set(bytes); return BigInt(at);
    };
    let lastSyncError = "";
    const wasm = {
      memory, pion_plugin_alloc: alloc, pion_plugin_free() {},
      lock_vault() {}, discard_staged_vault() {},
      unlock_vault: () => answer(enc.encode(vault)),
      vault_setup_plan: () => answer(enc.encode(JSON.stringify({ source: "read-local", persist: false, id: vault, cloud: true, register: false, synchronize: true }))),
      vault_browser_session: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.kind === "sync_result") lastSyncError = body.error || "";
        if (body.kind === "transport") return answer(enc.encode(JSON.stringify({ id: vault, cloud: true })));
        return answer(enc.encode(JSON.stringify({ id: vault, cloud: true, remote: vault, syncError: lastSyncError })));
      },
      vault_browser_catalog: () => answer(enc.encode(JSON.stringify({ active: vault, catalog: { vaults: [{ id: vault, name: "个人" }] }, settings: {} }))),
      vault_command_effect: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.kind === "save") return answer(enc.encode(JSON.stringify("write")));
        return answer(enc.encode(JSON.stringify(body.kind)));
      },
      vault_idle_timer: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_notification_effect: () => answer(enc.encode(JSON.stringify({ kind: "ignore" }))),
      vault_approval_inbox: () => answer(enc.encode("[]")),
      vault_one_password_import: () => answer(enc.encode("{}")),
      change_record: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.operation === "save") {
          const blobs = (body.draft.fields || [])
            .filter(f => f.kind === "file")
            .map(f => ({ id: f.blob, ciphertext: btoa("enc:" + f.value) }));
          return answer(enc.encode(JSON.stringify({ ciphertext: btoa(body.draft.name), blobs, activity: "created" })));
        }
        if (body.operation === "log") return answer(enc.encode(btoa("log")));
        if (body.operation === "show") return answer(enc.encode(JSON.stringify({ id: body.id, name: atob(body.ciphertext), fields: [] })));
        return answer(enc.encode(JSON.stringify({ authorizations: [] })));
      },
      profile4_step: (ptr, size) => {
        const body = JSON.parse(dec.decode(new Uint8Array(memory.buffer, Number(ptr), size).slice()));
        if (body.operation === "restore") return answer(enc.encode(JSON.stringify({ result: { remote: vault, bearer: "tok", phrase: "" } })));
        if (body.operation === "directory") return answer(enc.encode(JSON.stringify({ result: { vaults: orgList } })));
        if (body.operation === "trust-member") {
          if (body.remote === orgA && body.sub === "usr_bob") {
            orgAMismatch = false;
            return answer(enc.encode(JSON.stringify({ result: { watermark: btoa("wm-a-trusted") } })));
          }
          return fail("unexpected trust-member");
        }
        if (body.operation === "sync") {
          if (body.remote === orgA && orgAMismatch) return fail("pinned_key_mismatch:usr_bob");
          if (body.remote === orgB && orgBMismatch) return fail("pinned_key_mismatch:usr_carol");
          return answer(enc.encode(JSON.stringify({ result: { watermark: btoa("wm-ok"), edits: [], succession: false } })));
        }
        return answer(enc.encode(JSON.stringify({ result: {} })));
      },
    };
    WebAssembly.instantiateStreaming = async () => ({ instance: { exports: wasm } });
    globalThis.self = globalThis;
    globalThis.location = { origin: "https://sync.example" };
    Object.defineProperty(globalThis, "navigator", { value: { locks: { request: async (_, run) => run() } }, configurable: true });
    const realInterval = globalThis.setInterval; globalThis.setInterval = (f, ms) => { const t = realInterval(f, ms); t.unref(); return t; };
    await import(${JSON.stringify(workerUrl)});
    const send = (port, data) => new Promise(resolve => {
      port.postMessage = m => {
        if (m.event === "security-alert") pushedEvents.push(m);
        if (m.request === data.request) resolve(m);
      };
      port.onmessage({ data });
    });
    const port = { postMessage() {}, close() {} };
    self.onconnect({ ports: [port] });

    // Unlock personal vault while orgA triggers pinned_key_mismatch:usr_bob during sync.
    const opened = await send(port, { request: 1, kind: "open-saved", password: "pw" });
    const alertEventsOnPersonal = pushedEvents.length;
    // Personal vault item + attachment save must succeed despite orgA mismatch.
    const savePersonal = await send(port, {
      request: 2, kind: "save",
      draft: { name: "Personal With File", url: "", fields: [{ key: "att", kind: "file", label: "File", value: btoa("hello-bytes") }] },
    });
    const personalBlobCount = [...__rows.keys()].filter(k => k.includes('"' + vault + '","blobs"')).length;
    // Switching to healthy orgB has no alert and allows writes.
    const swOrgB = await send(port, { request: 3, kind: "switch", id: orgB });
    const saveOrgB = await send(port, { request: 4, kind: "save", draft: { name: "OrgB Item", url: "", fields: [] } });
    // Now orgB also hits its own mismatch while orgA is still blocked.
    orgBMismatch = true;
    await send(port, { request: 5, kind: "sync" });
    const orgBAlertBeforeTrustA = (await send(port, { request: 6, kind: "load" })).result?.securityAlert ?? "";
    // Switching to orgA shows orgA alert and blocks writes to orgA.
    const swOrgA = await send(port, { request: 7, kind: "switch", id: orgA });
    const blockedWriteOrgA = await send(port, { request: 8, kind: "save", draft: { name: "Blocked OrgA", url: "", fields: [] } });
    // Personal vault stays completely writable even while both orgA and orgB have alerts.
    await send(port, { request: 9, kind: "switch", id: vault });
    const savePersonalAgain = await send(port, { request: 10, kind: "save", draft: { name: "Personal Still OK", url: "", fields: [] } });
    // Switch to orgA and trust usr_bob: only orgA clears; orgB stays blocked.
    await send(port, { request: 11, kind: "switch", id: orgA });
    const trustedOrgA = await send(port, { request: 12, kind: "trust-member", id: "usr_bob" });
    const saveOrgAAfterTrust = await send(port, { request: 13, kind: "save", draft: { name: "OrgA Recovered", url: "", fields: [] } });
    const swOrgBAfterTrust = await send(port, { request: 14, kind: "switch", id: orgB });

    console.log(JSON.stringify({
      alertEventsOnPersonal,
      openedAlert: opened.result?.securityAlert ?? null,
      openedAlertVault: opened.result?.securityAlertVaultId ?? null,
      savePersonalError: savePersonal.error ?? null,
      personalBlobCount,
      orgBAlertInitially: swOrgB.result?.securityAlert ?? null,
      saveOrgBError: saveOrgB.error ?? null,
      orgBAlertBeforeTrustA,
      orgAAlert: swOrgA.result?.securityAlert ?? null,
      orgAAlertVault: swOrgA.result?.securityAlertVaultId ?? null,
      blockedWriteOrgAError: blockedWriteOrgA.error ?? null,
      savePersonalAgainError: savePersonalAgain.error ?? null,
      trustedOrgAAlert: trustedOrgA.result?.securityAlert ?? null,
      saveOrgAAfterTrustError: saveOrgAAfterTrust.error ?? null,
      orgBAlertAfterTrustA: swOrgBAfterTrust.result?.securityAlert ?? null,
      orgBAlertVaultAfterTrustA: swOrgBAfterTrust.result?.securityAlertVaultId ?? null,
    }));
    process.exit(0);
  `, dir));
  assert.equal(output.alertEventsOnPersonal, 0, "orgA mismatch must not publish security-alert onto personal view");
  assert.equal(output.openedAlert, "");
  assert.equal(output.openedAlertVault, "");
  assert.equal(output.savePersonalError, null);
  assert.equal(output.personalBlobCount, 1, "personal attachment blob must be saved");
  assert.equal(output.orgBAlertInitially, "");
  assert.equal(output.saveOrgBError, null);
  assert.equal(output.orgBAlertBeforeTrustA, "pinned_key_mismatch:usr_carol");
  assert.equal(output.orgAAlert, "pinned_key_mismatch:usr_bob");
  assert.equal(output.orgAAlertVault, "d".repeat(32));
  assert.equal(output.blockedWriteOrgAError, "pinned_key_mismatch:usr_bob");
  assert.equal(output.savePersonalAgainError, null);
  assert.equal(output.trustedOrgAAlert, "");
  assert.equal(output.saveOrgAAfterTrustError, null);
  assert.equal(output.orgBAlertAfterTrustA, "pinned_key_mismatch:usr_carol");
  assert.equal(output.orgBAlertVaultAfterTrustA, "e".repeat(32));
});
