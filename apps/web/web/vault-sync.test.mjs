import test from "node:test";
import assert from "node:assert/strict";
import { approvalReplyFits, changedItems, sealLeaseReply, decodeBase64, encodeBase64, flushLeaseOutbox, leaseChangeSettled, monitorPorts, obsoleteBlobs, openApproval, pullVault, watchVault } from "./vault-sync.mjs";

test("large uneven byte arrays round trip across chunk boundaries", () => {
  const bytes = Uint8Array.from({ length: 1048579 }, (_, i) => i);
  assert.deepEqual(decodeBase64(encodeBase64(bytes)), bytes);
});

function memoryStore(initial = []) {
  const rows = new Map(initial.map(([key, value]) => [JSON.stringify(key), [key, value]]));
  const under = prefix => [...rows.values()].filter(([key]) => prefix.every((part, i) => key[i] === part));
  return {
    rows,
    commits: [],
    async readEncryptedRecord(_db, key) { return rows.get(JSON.stringify(key))?.[1] ?? null; },
    async listEncryptedRecords(_db, prefix) { return under(prefix); },
    async listEncryptedKeys(_db, prefix) { return under(prefix).map(([key]) => key); },
    async commitEncryptedRecords(_db, changes) {
      this.commits.push(changes);
      for (const { key, value } of changes) {
        if (value === null) rows.delete(JSON.stringify(key));
        else rows.set(JSON.stringify(key), [key, value]);
      }
    },
  };
}

const bytes = text => new TextEncoder().encode(text);

test("changed, replaced and removed items end leases; new and rewritten-equal items do not", async () => {
  const stored = { kept: bytes("same"), edited: bytes("old"), removed: bytes("gone") };
  // A snapshot reset deletes every item and puts back the ones it holds.
  const edits = [
    ...Object.keys(stored).map(item => ({ key: ["v", "items", item], value: null })),
    { key: ["v", "items", "kept"], value: encodeBase64(bytes("same")) },
    { key: ["v", "items", "edited"], value: encodeBase64(bytes("new")) },
    { key: ["v", "items", "fresh"], value: encodeBase64(bytes("added")) },
    { key: ["v", "blobs", "kept", "b"], value: encodeBase64(bytes("blob")) },
  ];
  const changed = await changedItems(edits, async item => stored[item] ?? null);
  assert.deepEqual(changed.sort(), ["edited", "removed"]);
});

test("an approval reply over the relay limit is detected before it is sent", () => {
  assert.equal(approvalReplyFits(new Uint8Array(49140)), true);
  assert.equal(approvalReplyFits(new Uint8Array(49143)), false);
});

test("every seal draws fresh randomness, including the plain fallback", async () => {
  const offer = { id: "lease", expires: null, random: "secret" };
  for (const [name, fits, published] of [["oversized", false, true], ["unpublished", true, false], ["leased", true, true]]) {
    const seen = [];
    const state = {};
    const args = { packet: "p" };
    let publishes = 0;
    const result = await sealLeaseReply(args, offer, {
      invoke: async request => { seen.push({ random: request.random, lease: request.lease }); return new Uint8Array(1); },
      publish: async () => { publishes++; return published; },
      fits: () => fits,
      state,
    });
    assert.ok(!("random" in args) && !("lease" in args), name + ": no secret stays on the request");
    assert.equal(seen[0].lease, offer, name + ": the first seal offers the lease");
    assert.equal(publishes, fits ? 1 : 0, name + ": an oversized reply publishes no half");
    if (name === "leased") {
      assert.equal(seen.length, 1);
      assert.equal(result.leased, true);
      assert.equal(state.erasing, false);
    } else {
      assert.equal(seen.length, 2, name + ": falls back to the plain reply");
      assert.equal(seen[1].lease, undefined);
      assert.notEqual(seen[0].random, seen[1].random, name + ": the fallback seal uses new randomness");
      assert.equal(decodeBase64(seen[1].random).length, 76);
      assert.equal(result.leased, false);
      assert.equal(state.erasing, true);
    }
  }
});

test("each pulled page commits its lease erasures with its cursor", async () => {
  const vault = "0".repeat(32);
  const store = memoryStore([[[vault, "items", "a"], bytes("old a")], [[vault, "items", "b"], bytes("old b")]]);
  const forgotten = [];
  const forget = async items => {
    forgotten.push(...items);
    return items.map(item => ({ key: [vault, "lease-outbox", "lease-" + item], value: bytes("{}") }));
  };
  let pages = 0;
  const request = async () => {
    if (++pages === 2) throw new Error("offline");
    return {};
  };
  const planReplay = async ({ after }) => ({
    through: after + 1, complete: false,
    edits: [
      { key: [vault, "items", "a"], value: encodeBase64(bytes("new a")) },
      { key: [vault, "sync", "cursor"], value: encodeBase64(bytes(String(after + 1))) },
    ],
  });
  await assert.rejects(pullVault(null, { id: vault, bearer: "" }, planReplay, { forget, store, request }), /offline/);
  assert.deepEqual(forgotten, ["a"]);
  assert.equal(store.commits.length, 1);
  const committed = store.commits[0].map(({ key }) => key.join("/"));
  assert.ok(committed.includes(vault + "/sync/cursor") && committed.includes(vault + "/lease-outbox/lease-a"),
    "the page's cursor and lease erasure commit together");
  assert.ok(store.rows.has(JSON.stringify([vault, "lease-outbox", "lease-a"])), "a later page failing keeps the erasure");
});

test("one failing lease change neither blocks the others nor leaves the queue unless settled", async () => {
  const vault = "1".repeat(32);
  const op = id => [[vault, "lease-outbox", id], bytes(JSON.stringify({ id, op: "delete" }))];
  const store = memoryStore([op("down"), op("proxy"), op("gone"), op("done")]);
  const fail = (status, code) => Object.assign(new Error("HTTP " + status), { status, code });
  const answers = { down: fail(503, "storage_unavailable"), proxy: fail(404, undefined), gone: fail(410, "lease_expired") };
  const sent = [];
  const request = async (_id, path) => {
    const id = path.split("/").pop();
    sent.push(id);
    if (answers[id]) throw answers[id];
    return null;
  };
  await assert.rejects(flushLeaseOutbox(null, { id: vault, bearer: "" }, { store, request }), /HTTP 503/);
  assert.deepEqual(sent.sort(), ["done", "down", "gone", "proxy"]);
  const left = [...store.rows.values()].map(([key]) => key[2]).sort();
  assert.deepEqual(left, ["down", "proxy"]);
  assert.ok(leaseChangeSettled(404, "vault_not_found") && !leaseChangeSettled(404, "not_found") && !leaseChangeSettled(410, ""));
});

test("local and cloud edits preserve kept and pending attachments", () => {
  const keys = ["old", "kept", "pending"].map(id => ["v", "blobs", "i", id]);
  const pending = [{ mutations: [{ record: { item: "i", field: "pending" }, blob: "digest" }] }];
  assert.deepEqual(obsoleteBlobs(keys, ["kept"], pending), [
    { key: keys[0], value: null }, { key: ["v", "digests", "i", "old"], value: null },
  ]);
  assert.deepEqual(obsoleteBlobs(keys, ["kept"], []).map(edit => edit.key[3]), ["old", "old", "pending", "pending"]);
});

test("frozen clients lose imports and broadcasts but can rejoin until disconnected", () => {
  const discarded = [], closed = [], received = [];
  const ports = monitorPorts(port => discarded.push(port));
  const frozen = { postMessage(message) { received.push(message.event); }, close() { closed.push(this); } };
  const broken = { postMessage() { throw new Error("closed"); }, close() { closed.push(this); } };
  const broadcast = () => { for (const port of ports) ports.send(port, { event: "state" }); };
  ports.touch(frozen);
  ports.touch(broken);
  ports.tick();
  ports.tick();
  assert.deepEqual(discarded, [broken]);
  ports.tick();
  broadcast();
  assert.deepEqual(received, ["ping", "ping"]);
  assert.deepEqual(discarded, [broken, frozen]);
  assert.deepEqual(closed, [broken]);
  assert.equal(ports.size, 0);
  assert.equal(ports.touch(frozen), "rejoined");
  broadcast();
  assert.deepEqual(received, ["ping", "ping", "state"]);
  ports.disconnect(frozen);
  ports.disconnect(frozen);
  assert.equal(ports.touch(frozen), "closed");
  assert.equal(ports.touch(broken), "closed");
  assert.deepEqual(closed, [broken, frozen]);
  assert.deepEqual(discarded, [broken, frozen, frozen]);
  assert.equal(ports.size, 0);
});

test("a suspended client receives the missed lock exactly once on rejoin", () => {
  const received = [];
  const client = { postMessage(message) { received.push(message); }, close() {} };
  let state = { unlocked: true };
  const sendState = port => ports.send(port, { event: "state", result: state });
  const ports = monitorPorts(() => {}, sendState);
  assert.equal(ports.touch(client), "active");
  ports.tick();
  ports.tick();
  ports.tick();
  state = { unlocked: false };
  for (const port of ports) sendState(port);
  assert.deepEqual(received, [{ event: "ping" }, { event: "ping" }]);
  assert.equal(ports.touch(client), "rejoined");
  assert.equal(ports.touch(client), "active");
  ports.disconnect(client);
  assert.equal(ports.touch(client), "closed");
  assert.deepEqual(received.slice(2), [{ event: "state", result: { unlocked: false } }]);
});

test("idle socket consumes pong, accepts normal responses and reconnects on silence", async t => {
  const saved = { self: globalThis.self, WebSocket: globalThis.WebSocket };
  t.after(() => Object.assign(globalThis, saved));
  globalThis.self = { location: { origin: "https://example.com" } };
  const sent = [], received = [];
  let socket, timer;
  t.mock.method(globalThis, "setTimeout", (fn, delay) => (timer = { fn, delay }));
  t.mock.method(globalThis, "clearTimeout", () => { timer = null; });
  globalThis.WebSocket = class extends EventTarget {
    constructor() { super(); socket = this; }
    send(data) { sent.push(data); }
    close() { sent.push("closed"); }
  };
  const done = watchVault({ id: "v", bearer: "token" }, new AbortController().signal,
    data => received.push(data), { idle: 3, timeout: 1 });
  socket.dispatchEvent(new Event("open"));
  for (const data of ['{"pong":true}', '{"head":1}']) {
    assert.equal(timer.delay, 3);
    timer.fn();
    assert.equal(timer.delay, 1);
    socket.dispatchEvent(Object.assign(new Event("message"), { data }));
  }
  timer.fn();
  timer.fn();
  await done;
  assert.equal(timer, null);
  assert.deepEqual(received, ['{"head":1}']);
  assert.deepEqual(sent, ["token", "ping", "ping", "ping", "closed"]);
});

test("only invalid approval packets trigger authenticated best-effort discard", async t => {
  const calls = [];
  t.mock.method(globalThis, "fetch", async (path, options) => {
    calls.push([path, options.method, options.headers.Authorization]);
    throw new Error("offline");
  });
  const vault = "a".repeat(32), id = "b".repeat(32);
  const open = fn => openApproval(vault, "fixture", id, fn);
  assert.equal(await open(async () => "verified"), "verified");
  for (const message of ["Invalid vault signing record", "Invalid vault verifier",
    "Incorrect master password or damaged vault", "Vault is locked", "WASM failure"]) {
    const error = new Error(message);
    await assert.rejects(open(async () => { throw error; }), e => e === error);
  }
  assert.equal(calls.length, 0);
  const forged = new Error("Could not authenticate the encrypted remote request");
  await assert.rejects(open(async () => { throw forged; }), e => e === forged);
  assert.deepEqual(calls, [[`/v1/vaults/${vault}/approvals/${id}/request`, "DELETE", "Bearer fixture"]]);
});
