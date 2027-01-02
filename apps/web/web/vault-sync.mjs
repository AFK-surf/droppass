import { commitEncryptedRecords, listEncryptedKeys, listEncryptedRecords, readEncryptedRecord } from "./encrypted-store.mjs";

const text = new TextDecoder();
const utf8 = new TextEncoder();
const readJson = (bytes, fallback) => bytes ? JSON.parse(text.decode(bytes)) : fallback;
const idPattern = /^[0-9a-f]{32}$/;
const digestPattern = /^[0-9a-f]{64}$/;

export function encodeBase64(bytes) {
  let binary = "";
  const chunkSize = 8192;
  for (let i = 0; i < bytes.length; i += chunkSize) {
    binary += String.fromCharCode.apply(null, bytes.subarray(i, i + chunkSize));
  }
  return btoa(binary);
}

export function encodeBase64Url(bytes) {
  return encodeBase64(bytes).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}

export function decodeBase64(value) {
  if (typeof value !== "string") throw new Error("Invalid vault response");
  return Uint8Array.from(atob(value), byte => byte.charCodeAt(0));
}

export function randomHex(size) {
  return hex(crypto.getRandomValues(new Uint8Array(size)));
}

function hex(bytes) {
  return Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("");
}

export async function requestVault(id, action = "", { bearer, body, method = "GET", binary = false, missingIsEmpty = false } = {}) {
  if (!idPattern.test(id)) throw new Error("Invalid vault ID");
  const headers = {};
  if (bearer) headers.Authorization = "Bearer " + bearer;
  if (body && !binary) headers["Content-Type"] = "application/json";
  const lease = action.startsWith("/leases/");
  if (lease && !idPattern.test(action.slice("/leases/".length))) throw new Error("Invalid lease ID");
  const response = await fetch(action.startsWith("/approvals/") ? "/v4" + action : "/v4/vaults/" + id + action, {
    method, headers, body: body && !binary ? JSON.stringify(body) : body, redirect: "error",
  });
  if (!response.ok) {
    const detail = await response.json().catch(() => ({}));
    if (missingIsEmpty && response.status === 404 && detail.error === "not_found") return null;
    const message = detail.error === "vault_deleted" ? "The cloud vault was deleted"
      : detail.error === "not_found" ? "Cloud vault not found"
        : "Vault service returned HTTP " + response.status;
    const error = new Error(message);
    error.code = detail.error;
    error.status = response.status;
    throw error;
  }
  if (response.status === 204) return null;
  return binary ? new Uint8Array(await response.arrayBuffer()) : response.json();
}

const indexedStore = { commitEncryptedRecords, listEncryptedKeys, listEncryptedRecords, readEncryptedRecord };

function sameBytes(left, right) {
  if (left.length !== right.length) return false;
  for (let i = 0; i < left.length; i++) if (left[i] !== right[i]) return false;
  return true;
}

// Items whose stored metadata a page's edits change or remove, whether the
// page carries incremental changes or a snapshot. New items and records a
// replay rewrites with the same ciphertext are not changes.
export async function changedItems(edits, readCurrent) {
  const finalValues = new Map();
  for (const { key, value } of edits) {
    if (key[1] === "items") finalValues.set(key[2], value);
  }
  const changed = [];
  for (const [item, value] of finalValues) {
    const current = await readCurrent(item);
    if (current && (value === null || !sameBytes(current, decodeBase64(value)))) changed.push(item);
  }
  return changed;
}

// Commits each page with its cursor and, in the same transaction, the
// grant and lease-outbox writes `forget` returns for the items it changed.
// Submits an approval response to win the server's single-point CAS before
// calling `onWin` to commit local grants/audit or publish a lease half.
export async function submitApprovalResponse({ submit, onWin, readTerminal }) {
  try {
    await submit();
  } catch (error) {
    if (error?.status === 409) {
      await readTerminal?.().catch(() => {});
      return { won: false };
    }
    throw error;
  }
  await onWin();
  return { won: true };
}

export function leaseChangeSettled(status, code) {
  if (status === 404) return code === "lease_unavailable" || code === "vault_not_found";
  if (status === 410) return code === "lease_expired" || code === "lease_unavailable" || code === "vault_deleted";
  return false;
}

// Sends every queued lease change, even after one fails, and removes a change
// only once settled and unless a newer change replaced it meanwhile. Throws
// the first failure after trying them all.
export async function flushLeaseOutbox(db, { id, remote = id, bearer }, { store = indexedStore, request = requestVault } = {}) {
  let failure = null;
  for (const [key, raw] of await store.listEncryptedRecords(db, [id, "lease-outbox"])) {
    const op = readJson(raw);
    const change = op.op === "patch" ? { method: "PATCH", bearer, body: { expires: op.expires ?? null } }
      : { method: "DELETE", bearer };
    try {
      await request(remote, "/leases/" + key[2], change);
    } catch (error) {
      if (!leaseChangeSettled(error.status, error.code)) {
        failure ??= error;
        continue;
      }
    }
    const current = await store.readEncryptedRecord(db, key);
    if (current && sameBytes(current, raw)) await store.commitEncryptedRecords(db, [{ key, value: null }]);
  }
  if (failure) throw failure;
}

export async function queueItem(db, { id, cloud }, item, changes, _service, live, { isCreate = false, store = indexedStore, storagePrefix = [id], remoteKey = [id, "p4", "remote"], forcePending = false } = {}) {
  if (live && !isCreate) {
    const keep = new Set(live);
    for (const key of await store.listEncryptedKeys(db, [...storagePrefix, "blobs", item])) {
      if (!keep.has(key[storagePrefix.length + 2])) changes.push({ key, value: null });
    }
  }
  if (forcePending || cloud || await store.readEncryptedRecord(db, remoteKey)) {
    changes.push({ key: [...storagePrefix, "pending", item], value: crypto.getRandomValues(new Uint8Array(16)) });
  }
}

export async function profile4(operation, args, invoke, origin = self.location.origin) {
  const random = crypto.getRandomValues(new Uint8Array(65536));
  let entropy = encodeBase64(random);
  random.fill(0);
  const responses = [];
  for (;;) {
    const step = await invoke("profile4_step", { ...args, origin, operation, responses, entropy });
    if (step.moreEntropy) {
      const next = crypto.getRandomValues(new Uint8Array(65535));
      const prior = decodeBase64(entropy);
      const expanded = new Uint8Array(prior.length + next.length);
      expanded.set(prior); expanded.set(next, prior.length);
      entropy = encodeBase64(expanded);
      prior.fill(0); next.fill(0); expanded.fill(0);
      continue;
    }
    if (!step.http) return step.result;
    const { url, method, headers, body } = step.http;
    const target = new URL(url);
    if (target.origin !== origin || !target.pathname.startsWith("/v4/") || target.username || target.password)
      throw new Error("Invalid Profile 4 endpoint");
    const res = await fetch(target.pathname + target.search, { method, headers, body: body ? decodeBase64(body) : undefined,
      credentials: "omit", redirect: "error", cache: "no-store", signal: AbortSignal.timeout(15000) });
    if (target.pathname.endsWith("/decision") && res.status >= 400 && res.status < 500) {
      throw Object.assign(new Error("Decision rejected"), { status: res.status });
    }
    responses.push({ fingerprint: step.fingerprint, status: res.status,
      headers: Array.from(res.headers, ([name, value]) => ({ name, value })),
      body: encodeBase64(new Uint8Array(await res.arrayBuffer())) });
  }
}

export async function attachVault(db, id, binding, remote, store = indexedStore) {
  if (!idPattern.test(remote)) throw new Error("Invalid remote vault");
  const previous = await store.readEncryptedRecord(db, [id, "p4", "remote"]);
  if (previous && text.decode(previous) !== remote) throw new Error("Account does not match this vault");
  const changes = [
    { key: [id, "p4", "binding"], value: decodeBase64(binding) },
    { key: [id, "p4", "remote"], value: utf8.encode(remote) },
    { key: [id, "cloud"], value: new Uint8Array([1]) },
  ];
  if (!previous) for (const key of await store.listEncryptedKeys(db, [id, "items"])) {
    changes.push({ key: [id, "pending", key[2]], value: crypto.getRandomValues(new Uint8Array(16)) });
  }
  await store.commitEncryptedRecords(db, changes);
}

export function normalizeSecurityAlert(message) {
  const raw = String(message ?? "").trim();
  const mismatchIdx = raw.indexOf("pinned_key_mismatch:");
  if (mismatchIdx >= 0) {
    const sub = raw.slice(mismatchIdx + "pinned_key_mismatch:".length).trim();
    return sub ? "pinned_key_mismatch:" + sub : "pinned_key_mismatch";
  }
  if (raw.includes("pinned_key_mismatch")) return "pinned_key_mismatch";
  if (raw.includes("SuccessionDetected") || raw.includes("invalid_transition")) return "SuccessionDetected";
  if (raw.includes("rollback_detected") || raw.includes("RollbackDetected")) return "rollback_detected";
  return raw.split(":")[0] || "rollback_detected";
}

function transportKeys(transport) {
  const prefix = transport.storagePrefix ?? [transport.id];
  const alertKey = transport.alertKey ?? [transport.id, "p4", "security_alert"];
  const watermarkKey = transport.watermarkKey ?? [transport.id, "p4", "watermark"];
  const remoteArg = transport.remoteOverride ? { remote: transport.remoteOverride } : {};
  return { prefix, alertKey, watermarkKey, remoteArg };
}

export async function trustMemberIdentity(db, transport, sub, invoke, store = indexedStore, run = profile4) {
  const targetSub = String(sub ?? "").trim();
  const expectedText = "pinned_key_mismatch:" + targetSub;
  if (!targetSub || transport.alert !== expectedText) {
    throw new Error("Security alert cannot be acknowledged");
  }
  const { alertKey, watermarkKey, remoteArg } = transportKeys(transport);
  const expected = utf8.encode(expectedText);
  const saved = await store.readEncryptedRecord(db, alertKey);
  if (!saved || !sameBytes(saved, expected)) {
    throw new Error("Security alert cannot be acknowledged");
  }
  const state = await store.readEncryptedRecord(db, watermarkKey);
  const changes = [{ key: alertKey, value: null, expected, strict: true }];
  if (state) {
    const next = await run("trust-member", { binding: transport.binding, sub: targetSub, watermark: encodeBase64(state), ...remoteArg }, invoke);
    changes.push({ key: watermarkKey, value: decodeBase64(next.watermark) });
  }
  await store.commitEncryptedRecords(db, changes);
  transport.alert = "";
}

async function applySyncExchange(
  db, transport, pending, writes, completed, invoke, forget, store, run,
  { clearAlert = null } = {},
) {
  const { binding } = transport;
  const { prefix, watermarkKey, alertKey, remoteArg } = transportKeys(transport);
  const state = await store.readEncryptedRecord(db, watermarkKey);
  const { watermark, edits, succession } = await run("sync", { binding, writes, watermark: state ? encodeBase64(state) : "", ...remoteArg }, invoke);
  const changes = [{ key: watermarkKey, value: decodeBase64(watermark) }];
  const changed = new Set();
  for (const { item, blob, value } of edits) {
    if (pending.has(item)) {
      if (item === completed) continue;
      const raw = await store.readEncryptedRecord(db, [...prefix, "items", item]);
      if (raw) {
        const copy = randomHex(16);
        const blobs = (await store.listEncryptedRecords(db, [...prefix, "blobs", item])).map(([key, data]) =>
          ({ old: key[prefix.length + 2], next: randomHex(16), value: encodeBase64(data) }));
        const fork = await run("fork", { item, copy, blobs, value: encodeBase64(raw) }, invoke);
        changes.push({ key: [...prefix, "items", copy], value: decodeBase64(fork.value) });
        for (const row of fork.blobs)
          changes.push({ key: [...prefix, "blobs", copy, row.blob], value: decodeBase64(row.value) });
        const marker = crypto.getRandomValues(new Uint8Array(16));
        changes.push({ key: [...prefix, "pending", copy], value: marker });
        pending.set(copy, marker);
      }
      changes.push({ key: [...prefix, "pending", item], value: null, expected: pending.get(item), strict: true });
      pending.delete(item);
    }
    const key = blob ? [...prefix, "blobs", item, blob] : [...prefix, "items", item];
    changes.push({ key, value: value === null ? null : decodeBase64(value) });
    if (!blob) changed.add(item);
    if (!blob && value === null) {
      for (const collection of ["activity", "blobs"]) {
        for (const k of await store.listEncryptedKeys(db, [...prefix, collection, item])) changes.push({ key: k, value: null });
      }
    }
  }
  if (completed) {
    const key = [...prefix, "pending", completed];
    const expected = pending.get(completed);
    const current = await store.readEncryptedRecord(db, key);
    if (current && sameBytes(current, expected)) changes.push({ key, value: null, expected });
  }
  if (succession) changes.push({ key: alertKey, value: utf8.encode("SuccessionDetected") });
  else if (clearAlert) changes.push({ key: alertKey, value: null, expected: clearAlert, strict: true });
  if (changed.size) changes.push(...await forget([...changed]));
  await store.commitEncryptedRecords(db, changes);
  if (succession) {
    transport.alert = "SuccessionDetected";
    throw new Error(transport.alert);
  }
  if (completed) pending.delete(completed);
}

export async function recheckSecurityAlert(db, transport, invoke, forget, store = indexedStore, run = profile4) {
  if (!transport?.alert) return;
  if (transport.alert === "SuccessionDetected") {
    throw new Error("SuccessionDetected");
  }
  const { prefix, alertKey } = transportKeys(transport);
  const saved = await store.readEncryptedRecord(db, alertKey);
  const previous = transport.alert;
  const pendingIdx = prefix.length + 1;
  const pending = new Map((await store.listEncryptedRecords(db, [...prefix, "pending"])).map(([k, v]) => [k[pendingIdx], v]));
  await applySyncExchange(db, transport, pending, [], undefined, invoke, forget, store, run, { clearAlert: saved });
  if (previous) transport.alert = "";
}

export async function acknowledgeSuccession(db, transport, store = indexedStore) {
  const { alertKey } = transportKeys(transport);
  const expected = utf8.encode("SuccessionDetected");
  const saved = await store.readEncryptedRecord(db, alertKey);
  if (transport.alert !== "SuccessionDetected" || !saved || !sameBytes(saved, expected))
    throw new Error("Security alert cannot be acknowledged");
  await store.commitEncryptedRecords(db, [{ key: alertKey, value: null, expected, strict: true }]);
  transport.alert = "";
}

export async function syncVault(db, transport, invoke, forget, store = indexedStore, run = profile4) {
  const { prefix, alertKey } = transportKeys(transport);
  if (transport.alert || await store.readEncryptedRecord(db, alertKey))
    throw new Error("Security alert blocks sync");
  const pendingIdx = prefix.length + 1;
  const blobIdx = prefix.length + 2;
  const pending = new Map((await store.listEncryptedRecords(db, [...prefix, "pending"])).map(([k, v]) => [k[pendingIdx], v]));
  await applySyncExchange(db, transport, pending, [], undefined, invoke, forget, store, run);
  for (const item of pending.keys()) {
    const raw = await store.readEncryptedRecord(db, [...prefix, "items", item]);
    const writes = [];
    if (raw) for (const [key, data] of await store.listEncryptedRecords(db, [...prefix, "blobs", item])) {
      writes.push({ item, blob: key[blobIdx], value: encodeBase64(data) });
    }
    writes.push({ item, value: raw ? encodeBase64(raw) : null });
    await applySyncExchange(db, transport, pending, writes, item, invoke, forget, store, run);
  }
}

export function fetchBlob(db, { id }, item, blob, blobsPrefix = [id, "blobs"]) {
  return readEncryptedRecord(db, [...blobsPrefix, item, blob]);
}

export function monitorPorts(discard, rejoin = () => {}) {
  const clients = new Map();
  const closed = new WeakSet();
  const suspended = new WeakSet();
  function suspend(port) {
    if (!clients.delete(port)) return;
    suspended.add(port);
    discard(port);
  }
  function disconnect(port) {
    if (closed.has(port)) return;
    closed.add(port);
    suspend(port);
    suspended.delete(port);
    port.close();
  }
  function send(port, message) {
    // A request may still complete while its page is frozen. Broadcasts
    // iterate active clients only, but its own response must stay queued.
    if (closed.has(port)) return;
    try { port.postMessage(message); } catch { disconnect(port); }
  }
  return {
    get size() { return clients.size; },
    touch(port) {
      if (closed.has(port)) return "closed";
      clients.set(port, 0);
      if (!suspended.delete(port)) return "active";
      rejoin(port);
      return "rejoined";
    },
    tick() {
      for (const [port, missed] of clients) {
        if (missed >= 2) suspend(port);
        else { clients.set(port, missed + 1); send(port, { event: "ping" }); }
      }
    },
    [Symbol.iterator]() { return clients.keys(); },
    send, disconnect,
  };
}

export function watchVault({ id, remote = id, bearer }, signal, onMessage, { idle = 30000, timeout = 10000, onOpen } = {}) {
  return new Promise(resolve => {
    if (signal.aborted) { resolve(); return; }
    const url = new URL("/v4/vaults/" + remote + "/events", self.location.origin);
    url.protocol = url.protocol === "https:" ? "wss:" : "ws:";
    const socket = new WebSocket(url);
    let timer;
    let finished = false;
    const finish = () => {
      finished = true;
      clearTimeout(timer);
      signal.removeEventListener("abort", close);
      resolve();
    };
    const close = () => { finish(); socket.close(); };
    const reset = () => {
      clearTimeout(timer);
      timer = setTimeout(() => {
        timer = setTimeout(close, timeout);
        try { socket.send("ping"); } catch { close(); }
      }, idle);
    };
    signal.addEventListener("abort", close, { once: true });
    socket.addEventListener("open", () => {
      if (!finished) {
        socket.send(bearer);
        reset();
        if (onOpen) onOpen();
      }
    });
    socket.addEventListener("message", ({ data }) => {
      if (finished) return;
      reset();
      if (data === '{"pong":true}') return;
      try {
        onMessage(data);
      } catch {
        close();
      }
    });
    socket.addEventListener("close", finish, { once: true });
  });
}

export function fieldReadReply(command, vaultId, value) {
  const reply = {
    field: value,
    item: command.id,
    key: command.field,
    destination: command.destination,
    vault_id: vaultId,
  };
  if (Number.isInteger(command.request_id)) reply.request_id = command.request_id;
  return reply;
}
