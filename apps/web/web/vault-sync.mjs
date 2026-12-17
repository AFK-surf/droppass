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
  const response = await fetch("/v1/vaults/" + id + action, {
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
    throw error;
  }
  if (response.status === 204) return null;
  return binary ? new Uint8Array(await response.arrayBuffer()) : response.json();
}

// Only packet validation errors from open_approval justify a destructive
// action. A locked vault, damaged local signing record or WASM failure does not.
const invalidApproval = new Set([
  "Remote approval expired",
  "Malformed vault record", // packet base64 (bootstrap is encoded locally)
  "Could not authenticate the encrypted remote request",
  "Invalid signed remote request",
  "Invalid signed remote approval",
  "The signed request targets a different vault or request",
]);

export async function openApproval(vaultId, bearer, id, open) {
  try {
    return await open();
  } catch (error) {
    if (invalidApproval.has(error.message)) {
      await requestVault(vaultId, "/approvals/" + id + "/request", { bearer, method: "DELETE" }).catch(() => {});
    }
    throw error;
  }
}

const blobKey = (vault, item, blob) => [vault, "blobs", item, blob];
const digestKey = (vault, item, blob) => [vault, "digests", item, blob];
const tombstoneKey = (vault, item) => [vault, "deleted", item];

async function readReplayIndex(db, vault) {
  const [keys, ...values] = await Promise.all([
    listEncryptedKeys(db, [vault]),
    ...["versions", "digests", "deleted", "outbox"].map(collection => listEncryptedRecords(db, [vault, collection])),
  ]);
  const records = keys.map(key => ({ key, value: null }));
  for (const rows of values) {
    for (const [key, bytes] of rows) records.push({ key, value: encodeBase64(bytes) });
  }
  return records;
}

export async function pullVault(db, { id, bearer }, planReplay) {
  const cursorKey = [id, "sync", "cursor"];
  let cursor = readJson(await readEncryptedRecord(db, cursorKey), 0);
  const clockKey = [id, "sync", "clock"];
  while (true) {
    const page = await requestVault(id, "/pull?after=" + cursor, { bearer });
    const records = await readReplayIndex(db, id);
    const clock = readJson(await readEncryptedRecord(db, clockKey), 0);
    const replay = await planReplay({ after: cursor, clock, records, page });
    await commitEncryptedRecords(db, replay.edits.map(({ key, value }) => ({
      key, value: value === null ? null : decodeBase64(value),
    })));
    cursor = replay.through;
    if (replay.complete) return cursor;
  }
}

export async function queueItem(db, { id, cloud }, item, changes, useService, live) {
  const [clock, cursor, outbox] = await Promise.all([
    readEncryptedRecord(db, [id, "sync", "clock"]),
    readEncryptedRecord(db, [id, "sync", "cursor"]),
    listEncryptedRecords(db, [id, "outbox"]),
  ]);
  if (live) {
    const keys = await listEncryptedKeys(db, [id, "blobs", item]);
    changes.push(...obsoleteBlobs(keys, live, outbox.map(([, bytes]) => readJson(bytes))));
  }
  const edits = await useService("plan_indexed_outbox", {
    cloud, item, clock: readJson(clock, 0), cursor: readJson(cursor, 0),
    now: Math.floor(Date.now() / 1000), operation: randomHex(16),
    outbox: outbox.map(([key, value]) => ({ key, value: encodeBase64(value) })),
    changes: changes.map(({ key, value }) => ({ key, value: value === null ? null : encodeBase64(value) })),
  });
  for (const { key, value } of edits) changes.push({ key, value: value === null ? null : decodeBase64(value) });
}

export async function attachVault(db, id, useService) {
  const [clock, items, blobs] = await Promise.all([
    readEncryptedRecord(db, [id, "sync", "clock"]),
    listEncryptedRecords(db, [id, "items"]),
    listEncryptedRecords(db, [id, "blobs"]),
  ]);
  const edits = await useService("plan_indexed_attach", {
    clock: readJson(clock, 0), now: Math.floor(Date.now() / 1000),
    items: items.map(([key, value]) => ({ key, value: encodeBase64(value), operation: randomHex(16) })),
    blobs: blobs.map(([key, value]) => ({ key, value: encodeBase64(value) })),
  });
  await commitEncryptedRecords(db, edits.map(({ key, value }) => ({
    key, value: value === null ? null : decodeBase64(value),
  })));
}

export async function syncVault(db, session, useService) {
  const advance = event => useService("advance_web_sync", event);
  const { id, bearer } = session;
  const perform = async effect => {
    switch (effect.kind) {
      case "pull":
        return { kind: "pulled", cursor: await pullVault(db, session, request => useService("plan_indexed_replay", request)) };
      case "read-pending": {
        const [entry] = await listEncryptedRecords(db, [id, "outbox"]);
        return entry ? { kind: "pending", key: String(entry[0][2]), operation: readJson(entry[1]) }
          : { kind: "pending", key: "" };
      }
      case "prepare":
        for (const { item, id: blob, digest } of effect.blobs) {
          const [bytes, tombstone] = await Promise.all([
            readEncryptedRecord(db, blobKey(id, item, blob)),
            readEncryptedRecord(db, tombstoneKey(id, item)),
          ]);
          const upload = await useService("vault_sync_requires_blob", {
            present: bytes !== null, tombstoned: tombstone !== null,
          });
          if (!upload) return { kind: "prepared", ready: false };
          await requestVault(id, "/blob/" + item + "/" + digest, {
            method: "PUT", bearer, body: bytes, binary: true,
          });
        }
        return { kind: "prepared", ready: true };
      case "append":
        try {
          await requestVault(id, "/append", { method: "POST", bearer, body: effect.operation });
          return { kind: "appended" };
        } catch (error) {
          if (error.code === "tombstoned") return { kind: "tombstoned" };
          throw error;
        }
      case "acknowledge": {
        const key = [id, "outbox", Number(effect.key)];
        const edits = [{ key, value: null }];
        const operation = readJson(await readEncryptedRecord(db, key));
        const item = operation?.mutations.find(m => m.blob)?.record.item;
        if (item) {
          const bytes = await readEncryptedRecord(db, [id, "items", item]);
          const live = bytes ? await useService("change_record", {
            operation: "references", id: item, ciphertext: encodeBase64(bytes),
          }) : [];
          const keys = await listEncryptedKeys(db, [id, "blobs", item]);
          if (keys.some(key => !live.includes(key[3]))) {
            const pending = await listEncryptedRecords(db, [id, "outbox"]);
            edits.push(...obsoleteBlobs(keys, live, pending.filter(([k]) => k[2] !== key[2]).map(([, b]) => readJson(b))));
          }
        }
        await commitEncryptedRecords(db, edits);
        return { kind: "acknowledged" };
      }
      default:
        throw new Error("Invalid browser synchronization effect");
    }
  };
  let effect = await advance({ kind: "begin" });
  while (effect.kind !== "complete") effect = await advance(await perform(effect));
}

export async function fetchBlob(db, { id, bearer }, item, blob, verify) {
  const key = blobKey(id, item, blob);
  const local = await readEncryptedRecord(db, key);
  if (local) return local;
  const encoded = await readEncryptedRecord(db, digestKey(id, item, blob));
  if (!encoded) return null;
  const expected = text.decode(encoded);
  if (!digestPattern.test(expected)) throw new Error("Invalid cached blob digest");
  const bytes = await requestVault(id, "/blob/" + item + "/" + expected, { bearer, binary: true });
  await verify(expected, bytes);
  await commitEncryptedRecords(db, [{ key, value: bytes }]);
  return bytes;
}

export function obsoleteBlobs(keys, live, pending) {
  const keep = new Set(live);
  for (const { mutations } of pending) {
    for (const { record, blob } of mutations) {
      if (blob && record.item === keys[0]?.[2]) keep.add(record.field);
    }
  }
  return keys.filter(key => !keep.has(key[3])).flatMap(key => [
    { key, value: null }, { key: digestKey(key[0], key[2], key[3]), value: null },
  ]);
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

export function watchVault({ id, bearer }, signal, onMessage, { idle = 30000, timeout = 10000 } = {}) {
  return new Promise(resolve => {
    if (signal.aborted) { resolve(); return; }
    const url = new URL("/v1/vaults/" + id + "/events", self.location.origin);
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
      if (!finished) { socket.send(bearer); reset(); }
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
