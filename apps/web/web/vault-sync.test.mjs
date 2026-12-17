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
