import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { pathToFileURL } from "node:url";

const text = new TextDecoder();
const nonce = () => randomBytes(12).toString("base64");
const identifier = () => randomBytes(16).toString("hex");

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
  const bearer = created.subarray(32, 64);
  const bootstrap = created.subarray(64);
  assert.match(vault, /^[0-9a-f]{32}$/);
  assert.equal(bearer.length, 32);
  assert.ok(bootstrap.length > 0);
  wasm.lock_vault();
  const length = Buffer.alloc(4);
  length.writeUInt32LE(bootstrap.length);
  const unlocked = invokeWasm(wasm, "unlock_vault", Buffer.concat([length, Buffer.from(vault), bootstrap, password]));
  assert.deepEqual(unlocked, created.subarray(0, 64));
  const session = json("vault_browser_session", { kind: "commit", cloud: false });
  assert.equal(session.id, vault);
  assert.equal(session.bearer, Buffer.from(bearer).toString("base64"));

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

  await t.test("incremental replay installs the item and snapshot reset removes it", () => {
    const mutation = { record: { item: id, field: null }, timestamp: 1, ciphertext };
    const changes = [{ predecessor: 0, operation: identifier(), mutations: [mutation] }];
    const delta = json("plan_indexed_replay", {
      after: 0, records: [], page: { head: 2, through: 1, changes, snapshot: null },
    });
    assert.equal(delta.through, 1);
    assert.equal(delta.complete, false);
    const item = { key: [vault, "items", id], value: ciphertext };
    assert.deepEqual(delta.edits.find(row => row.key[1] === "items"), item);
    const snapshot = { through: 2, records: [], tombstones: {} };
    const reset = json("plan_indexed_replay", {
      after: 1, records: [item], page: { head: 2, through: 2, changes: [], snapshot },
    });
    assert.equal(reset.complete, true);
    assert.equal(reset.through, 2);
    assert.deepEqual(reset.edits.find(row => row.key[1] === "items"), { ...item, value: null });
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
    // Renewing the grant later moves the lease's server deadline with it.
    const renewed = json("change_record", { operation: "grant-renew", agent, item: id, fields: [], now: 160, nonce: nonce(),
      ciphertext: issued.ciphertext });
    assert.equal(renewed.leases.length, 1);
    assert.equal(renewed.leases[0].id, lease);
    assert.equal(renewed.leases[0].op, "patch");
    const edited = grant(issued.ciphertext, { operation: "grant-forget-items", targets: [id] });
    assert.deepEqual(edited.leases, [{ id: lease, op: "delete" }]);
    assert.deepEqual(grant(edited.ciphertext, { operation: "grant-forget-items", targets: [id] }).leases, []);
    const listed = grant(issued.ciphertext, { operation: "grant-list" }).authorizations;
    const revoked = grant(issued.ciphertext, { operation: "grant-revoke-agent", target: agent });
    assert.equal(listed.length, 1);
    assert.deepEqual(revoked.leases, [{ id: lease, op: "delete" }]);
    assert.deepEqual(revoked.authorizations, []);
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
