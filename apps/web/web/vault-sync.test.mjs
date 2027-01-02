import test from "node:test";
import assert from "node:assert/strict";
import { acknowledgeSuccession, changedItems, fieldReadReply, recheckSecurityAlert, requestVault, submitApprovalResponse, decodeBase64, encodeBase64, flushLeaseOutbox, leaseChangeSettled, monitorPorts, syncVault, profile4, queueItem, watchVault } from "./vault-sync.mjs";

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

test("fieldReadReply echoes request_id, vault_id, item and key for clipboard reads", () => {
  const clipboard = fieldReadReply(
    { id: "item-1", field: "totp", destination: "clipboard", request_id: 7 },
    "vault-a",
    "otpauth://totp/Example:lin@example.com?secret=JBSWY3DPEHPK3PXP",
  );
  assert.deepEqual(clipboard, {
    field: "otpauth://totp/Example:lin@example.com?secret=JBSWY3DPEHPK3PXP",
    item: "item-1",
    key: "totp",
    destination: "clipboard",
    vault_id: "vault-a",
    request_id: 7,
  });

  const detail = fieldReadReply(
    { id: "item-1", field: "password", destination: "detail" },
    "vault-a",
    "example-value",
  );
  assert.deepEqual(detail, {
    field: "example-value",
    item: "item-1",
    key: "password",
    destination: "detail",
    vault_id: "vault-a",
  });
  assert.equal("request_id" in detail, false);
});

test("submitApprovalResponse wins CAS before committing and drops on 409", async () => {
  const lossOrder = [];
  const loss = await submitApprovalResponse({
    submit: async () => {
      lossOrder.push("submit");
      throw Object.assign(new Error("conflict"), { status: 409 });
    },
    onWin: async () => { lossOrder.push("onWin"); },
    readTerminal: async () => { lossOrder.push("readTerminal"); },
  });
  assert.deepEqual(loss, { won: false });
  assert.deepEqual(lossOrder, ["submit", "readTerminal"]);

  const winOrder = [];
  const win = await submitApprovalResponse({
    submit: async () => { winOrder.push("submit"); },
    onWin: async () => { winOrder.push("onWin"); },
    readTerminal: async () => { winOrder.push("readTerminal"); },
  });
  assert.deepEqual(win, { won: true });
  assert.deepEqual(winOrder, ["submit", "onWin"]);
});

test("Profile 4 coalesces edits and commits remote tombstone, lease erasure and watermark together", async () => {
  const id = "a".repeat(32), item = "b".repeat(32), peer = "c".repeat(32);
  const store = memoryStore([[[id, "items", peer], bytes("old")]]);
  const changes = [{ key: [id, "items", item], value: bytes("local") }];
  await queueItem(null, { id, cloud: true }, item, changes, null, [], { store, isCreate: true });
  await store.commitEncryptedRecords(null, changes);
  const run = async (op, { writes, watermark }) => {
    assert.equal(op, "sync");
    if (writes.length) {
      assert.equal(watermark, btoa("first"));
      assert.deepEqual(writes, [{ item, value: btoa("local") }]);
      return { watermark: btoa("second"), edits: [] };
    }
    return { watermark: btoa("first"), edits: [{ item: peer, value: null }] };
  };
  await syncVault(null, { id }, null, async items => {
    assert.deepEqual(items, [peer]);
    return [{ key: [id, "lease-outbox", peer], value: bytes("delete") }];
  }, store, run);
  assert.deepEqual(store.commits[1].map(x => x.key[1]), ["p4", "items", "lease-outbox"]);
  assert.equal(await store.readEncryptedRecord(null, [id, "pending", item]), null);
  assert.deepEqual(await store.readEncryptedRecord(null, [id, "items", item]), bytes("local"));
});

test("Profile 4 rejects off-origin effects and preserves pending edits on rollback", async () => {
  await assert.rejects(profile4("sync", {}, async () => ({ http: { url: "https://other.example/v4/vaults" } }),
    "https://sync.example"), /Invalid Profile 4/);
  const id = "a".repeat(32);
  const store = memoryStore([[[id, "pending", "draft"], bytes("marker")]]);
  await assert.rejects(syncVault(null, { id }, null, null, store, async () => { throw Error("rollback"); }), /rollback/);
  assert.equal(store.commits.length, 0);
});

test("a concurrent remote edit forks local metadata and blobs once", async () => {
  const id = "a".repeat(32), item = "b".repeat(32), blob = "c".repeat(32);
  const store = memoryStore([[[id, "pending", item], bytes("marker")],
    [[id, "items", item], bytes("local")], [[id, "blobs", item, blob], bytes("secret")]]);
  let copy, next;
  await syncVault(null, { id }, null, async () => [], store, async (op, args) => {
    if (op === "fork") {
      assert.equal(args.value, btoa("local"));
      assert.equal(args.blobs[0].value, btoa("secret"));
      copy = args.copy;
      next = args.blobs[0].next;
      return { value: btoa("copy"), blobs: [{ blob: next, value: btoa("resealed") }] };
    }
    if (!args.writes.length) return { watermark: btoa("first"), edits: [
      { item, blob, value: null }, { item, value: btoa("peer") }] };
    assert.notEqual(item, copy);
    assert.notEqual(blob, next);
    assert.deepEqual(args.writes, [{ item: copy, blob: next, value: btoa("resealed") }, { item: copy, value: btoa("copy") }]);
    return { watermark: btoa("done"), edits: [] };
  });
  assert.deepEqual(await store.readEncryptedRecord(null, [id, "items", item]), bytes("peer"));
  assert.deepEqual(await store.readEncryptedRecord(null, [id, "items", copy]), bytes("copy"));
  assert.equal(store.commits.length, 2);
  assert.equal((await store.listEncryptedKeys(null, [id, "pending"])).length, 0);
});

test("succession saves records, alert and watermark together before acknowledgement", async () => {
  const id = "a".repeat(32), transport = { id }, store = memoryStore();
  await assert.rejects(syncVault(null, transport, null, async () => [], store, async () => ({
    watermark: btoa("after"), succession: true, edits: [{ item: "x", value: btoa("peer") }],
  })), /SuccessionDetected/);
  assert.equal(store.commits.length, 1);
  assert.deepEqual(await store.readEncryptedRecord(null, [id, "items", "x"]), bytes("peer"));
  await acknowledgeSuccession(null, transport, store);
  await syncVault(null, transport, null, null, store, async (_, args) => {
    assert.equal(args.watermark, btoa("after"));
    return { watermark: btoa("next"), edits: [] };
  });
});

test("stale confirmation and resync cannot clear pinned or rollback alerts", async () => {
  for (const alert of ["pinned_key_mismatch", "rollback_detected"]) {
    const id = "a".repeat(32), key = [id, "p4", "security_alert"];
    const store = memoryStore([[key, bytes(alert)]]);
    await assert.rejects(acknowledgeSuccession(null, { id, alert: "SuccessionDetected" }, store));
    await assert.rejects(syncVault(null, { id }, null, null, store, assert.fail), /blocks sync/);
    assert.equal(store.commits.length, 0);
  }
});

test("a new local marker survives completion of an earlier write", async () => {
  const id = "a".repeat(32), item = "b".repeat(32), key = [id, "pending", item];
  const store = memoryStore([[key, bytes("pending")]]);
  await syncVault(null, { id }, null, null, store, async (_, { writes }) => {
    if (writes.length) await store.commitEncryptedRecords(null, [{ key, value: bytes("new") }]);
    return { watermark: btoa("next"), edits: [] };
  });
  assert.deepEqual(await store.readEncryptedRecord(null, key), bytes("new"));
});

test("entropy refill keeps replay deterministic beyond 64 KiB", async () => {
  let prefix;
  await profile4("sync", {}, async (_, { entropy }) => {
    const data = decodeBase64(entropy);
    if (!prefix) { prefix = data; return { moreEntropy: true }; }
    assert.deepEqual(data.slice(0, prefix.length), prefix);
    assert.ok(data.length > 65536);
    return { result: {} };
  }, "https://sync.example.com");
});

test("requestVault scopes approval listing to vault ID while keeping /v4/approvals/:id", async t => {
  const vault = "a".repeat(32);
  const hex = "1".repeat(32);
  const card = "r_01JXYZ0123456789ABCDEFGHJK";
  const seen = [];
  t.mock.method(globalThis, "fetch", async (path, init) => {
    seen.push(`${init.method} ${path}`);
    return Response.json({});
  });
  await requestVault(vault, "/approvals", { bearer: "tok" });
  await requestVault(vault, "/approvals/" + hex, { bearer: "tok" });
  await requestVault(vault, "/approvals/" + card, { bearer: "tok" });
  assert.deepEqual(seen, [
    `GET /v4/vaults/${vault}/approvals`,
    `GET /v4/approvals/${hex}`,
    `GET /v4/approvals/${card}`,
  ]);
});

test("recheckSecurityAlert preserves local pending edits on conflict and keeps alert on offline or succession", async () => {
  const id = "a".repeat(32), item = "b".repeat(32), wm = [id, "p4", "watermark"], alertKey = [id, "p4", "security_alert"];
  const store = memoryStore([
    [alertKey, bytes("rollback_detected")],
    [wm, bytes("before")],
    [[id, "items", item], bytes("local-unpushed")],
    [[id, "pending", item], bytes("local-marker")],
  ]);
  const transport = { id, binding: "synthetic", alert: "rollback_detected" };
  await assert.rejects(
    recheckSecurityAlert(null, transport, null, async () => [], store, async () => { throw new Error("offline"); }),
    /offline/,
  );
  assert.equal(transport.alert, "rollback_detected");
  assert.deepEqual(await store.readEncryptedRecord(null, alertKey), bytes("rollback_detected"));

  let first = true;
  const writes = [];
  const run = async (op, args) => {
    if (op === "fork") return { value: args.value, blobs: [] };
    assert.equal(op, "sync");
    writes.push(...args.writes.map(w => Buffer.from(w.value, "base64").toString()));
    const edits = first ? [{ item, blob: "", value: encodeBase64(bytes("remote-newer")) }] : [];
    first = false;
    return { watermark: encodeBase64(bytes("after")), edits, succession: false };
  };
  await recheckSecurityAlert(null, transport, null, async () => [], store, run);
  assert.equal(transport.alert, "");
  assert.equal(await store.readEncryptedRecord(null, alertKey), null);
  await syncVault(null, transport, null, async () => [], store, run);
  const local = (await store.listEncryptedRecords(null, [id, "items"])).map(([, v]) => new TextDecoder().decode(v)).sort();
  assert.deepEqual(local, ["local-unpushed", "remote-newer"]);
  assert.deepEqual(writes, ["local-unpushed"]);
  assert.equal((await store.listEncryptedRecords(null, [id, "pending"])).length, 0);

  const succStore = memoryStore([[alertKey, bytes("rollback_detected")], [wm, bytes("before")]]);
  const succTransport = { id, binding: "synthetic", alert: "rollback_detected" };
  await assert.rejects(
    recheckSecurityAlert(null, succTransport, null, async () => [], succStore, async () => ({
      watermark: encodeBase64(bytes("after")), edits: [], succession: true,
    })),
    /SuccessionDetected/,
  );
  assert.equal(succTransport.alert, "SuccessionDetected");
  assert.deepEqual(await succStore.readEncryptedRecord(null, alertKey), bytes("SuccessionDetected"));
});
