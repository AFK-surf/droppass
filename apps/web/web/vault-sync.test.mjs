import test from "node:test";
import assert from "node:assert/strict";
import { decodeBase64, encodeBase64, monitorPorts, obsoleteBlobs, watchVault } from "./vault-sync.mjs";

test("large uneven byte arrays round trip across chunk boundaries", () => {
  const bytes = Uint8Array.from({ length: 1048579 }, (_, i) => i);
  assert.deepEqual(decodeBase64(encodeBase64(bytes)), bytes);
});

test("local and cloud edits preserve kept and pending attachments", () => {
  const keys = ["old", "kept", "pending"].map(id => ["v", "blobs", "i", id]);
  const pending = [{ mutations: [{ record: { item: "i", field: "pending" }, blob: "digest" }] }];
  assert.deepEqual(obsoleteBlobs(keys, ["kept"], pending), [
    { key: keys[0], value: null }, { key: ["v", "digests", "i", "old"], value: null },
  ]);
  assert.deepEqual(obsoleteBlobs(keys, ["kept"], []).map(edit => edit.key[3]), ["old", "old", "pending", "pending"]);
});

test("missed heartbeats, pagehide and failed sends discard a port exactly once", () => {
  const discarded = [];
  const ports = monitorPorts(port => discarded.push(port));
  const port = () => ({ postMessage(message) { assert.equal(message.event, "ping"); }, close() {} });
  const active = port(), dead = port(), broken = port();
  broken.postMessage = () => { throw new Error("closed"); };
  for (const client of [active, dead, broken]) ports.add(client);
  ports.tick();
  ports.tick();
  assert.deepEqual(discarded, [broken]);
  ports.pong(active);
  ports.tick();
  ports.pong(dead);
  assert.deepEqual(discarded, [broken, dead]);
  ports.disconnect(active);
  ports.disconnect(active);
  assert.equal(ports.size, 0);
  assert.deepEqual(discarded, [broken, dead, active]);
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
