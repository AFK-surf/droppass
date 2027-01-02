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
