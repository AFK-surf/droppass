import { commitEncryptedRecords, listEncryptedKeys, listEncryptedRecords, readEncryptedRecord } from "./encrypted-store.mjs";

const text = new TextDecoder();
const utf8 = new TextEncoder();
const readJson = (bytes, fallback) => bytes ? JSON.parse(text.decode(bytes)) : fallback;
const idPattern = /^[0-9a-f]{32}$/;
const digestPattern = /^[0-9a-f]{64}$/;

export function encodeBase64(bytes) {
  let binary = "";
  for (const byte of bytes) binary += String.fromCharCode(byte);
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

export async function queueItem(db, { id, cloud }, item, changes, useService) {
  const [clock, cursor, outbox] = await Promise.all([
    readEncryptedRecord(db, [id, "sync", "clock"]),
    readEncryptedRecord(db, [id, "sync", "cursor"]),
    listEncryptedRecords(db, [id, "outbox"]),
  ]);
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
      case "acknowledge":
        await commitEncryptedRecords(db, [{ key: [id, "outbox", Number(effect.key)], value: null }]);
        return { kind: "acknowledged" };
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

export function watchVault({ id, bearer }, signal, onMessage) {
  return new Promise(resolve => {
    if (signal.aborted) { resolve(); return; }
    const url = new URL("/v1/vaults/" + id + "/events", self.location.origin);
    url.protocol = url.protocol === "https:" ? "wss:" : "ws:";
    const socket = new WebSocket(url);
    const close = () => socket.close();
    signal.addEventListener("abort", close, { once: true });
    socket.addEventListener("open", () => {
      if (!signal.aborted) socket.send(bearer);
    });
    socket.addEventListener("message", ({ data }) => {
      if (signal.aborted) return;
      try {
        onMessage(data);
      } catch {
        close();
      }
    });
    socket.addEventListener("close", () => {
      signal.removeEventListener("abort", close);
      resolve();
    }, { once: true });
  });
}
