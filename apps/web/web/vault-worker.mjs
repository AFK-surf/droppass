import { attachVault, decodeBase64, encodeBase64, fetchBlob, queueItem, randomHex, requestVault, watchVault, syncVault } from "./vault-sync.mjs";
import { createPionRuntime } from "./pion_wasm_rt_web.min.mjs";
import { claimEncryptedRecord, commitEncryptedRecords, listEncryptedRecords, openEncryptedStore, readEncryptedRecord } from "./encrypted-store.mjs";

const text = new TextDecoder();
const utf8 = new TextEncoder();
const activeKey = ["vault", "active"];
let wasmExports;
let notificationSocket = null;
let notificationTimer;
let idleTimer = null;
const approvalTimers = new Map();
const now = () => Math.floor(Date.now() / 1000);
const database = openEncryptedStore();
const runtime = createPionRuntime();
const cryptoModule = WebAssembly.instantiateStreaming(fetch("./droppass_web_crypto.wasm"), runtime.imports)
  .then(({ instance }) => {
    runtime.bindExports(instance.exports);
    wasmExports = instance.exports;
    return wasmExports;
  });

async function invokeCrypto(operation, payload) {
  return invokeWasm(await cryptoModule, operation, payload);
}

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

function sessionEffect(kind, data = {}) {
  const payload = utf8.encode(JSON.stringify({ kind, ...data }));
  return JSON.parse(text.decode(invokeWasm(wasmExports, "vault_browser_session", payload)));
}

function currentSession() {
  return sessionEffect("status");
}

async function createBootstrap(password) {
  const encoded = utf8.encode(password);
  // 32-byte signing seed, 16-byte salt and 12-byte record nonce.
  const random = crypto.getRandomValues(new Uint8Array(32 + 16 + 12));
  const payload = new Uint8Array(random.length + encoded.length);
  payload.set(random);
  payload.set(encoded, random.length);
  random.fill(0);
  encoded.fill(0);
  const result = await invokeCrypto("create_vault", payload);
  const id = text.decode(result.subarray(0, 32));
  if (!/^[0-9a-f]{32}$/.test(id)) throw new Error("Invalid vault ID");
  return { id, bearer: encodeBase64(result.subarray(32, 64)), bootstrap: result.subarray(64) };
}

async function status(db) {
  const session = currentSession();
  const active = await readEncryptedRecord(db, activeKey);
  return {
    id: active ? text.decode(active) : null, unlocked: Boolean(session), cloud: Boolean(session?.cloud),
    syncError: session?.syncError ?? "",
  };
}

async function setActive(db, vault, cloud) {
  await commitEncryptedRecords(db, [
    { key: [vault.id, "bootstrap"], value: vault.bootstrap },
    { key: [vault.id, "cloud"], value: cloud ? new Uint8Array([1]) : null },
    { key: activeKey, value: utf8.encode(vault.id) },
  ]);
  await replaceSession(cloud);
}

async function unlockBootstrap(bootstrap, password, expected, cloud) {
  const encoded = utf8.encode(password);
  const header = 4 + expected.length;
  const payload = new Uint8Array(header + bootstrap.length + encoded.length);
  new DataView(payload.buffer).setInt32(0, bootstrap.length, true);
  payload.set(utf8.encode(expected), 4);
  payload.set(bootstrap, header);
  payload.set(encoded, header + bootstrap.length);
  encoded.fill(0);
  const result = await invokeCrypto(cloud ? "connect_vault" : "unlock_vault", payload);
  return { id: text.decode(result.subarray(0, 32)), bearer: encodeBase64(result.subarray(32)), bootstrap };
}

function nonce() {
  return encodeBase64(crypto.getRandomValues(new Uint8Array(12)));
}

async function cryptoRecord(request) {
  return invokeCrypto("change_record", utf8.encode(JSON.stringify(request)));
}

async function readItem(db, id) {
  const session = currentSession();
  const encrypted = await readEncryptedRecord(db, [session.id, "items", id]);
  if (!encrypted) throw new Error("Item not found");
  return encodeBase64(encrypted);
}

async function listItems(db) {
  const session = currentSession();
  if (!session) return [];
  const rows = await listEncryptedRecords(db, [session.id, "items"]);
  const items = [];
  for (const [key, bytes] of rows) {
    const result = await cryptoRecord({ operation: "show", id: key[2], ciphertext: encodeBase64(bytes) });
    items.push(JSON.parse(text.decode(result)));
  }
  return items;
}

async function activityMutation(id, action, fields = "") {
  const session = currentSession();
  const record = randomHex(16);
  const ciphertext = await cryptoRecord({ operation: "log", id, record, action, fields, nonce: nonce(), now: now() });
  return { key: [session.id, "activity", id, record], value: decodeBase64(text.decode(ciphertext)) };
}

async function listActivity(db, id) {
  const session = currentSession();
  const records = await listEncryptedRecords(db, [session.id, "activity", id]);
  const rows = await useService("change_record", {
    operation: "activity", id,
    records: records.map(([key, value]) => ({ record: key[3], ciphertext: encodeBase64(value) })),
  });
  return { activity: { id, rows } };
}

async function updateItem(db, command) {
  const session = currentSession();
  const id = command.id || randomHex(16);
  const ciphertext = command.id ? await readItem(db, id) : "";
  const input = command.draft;
  const draft = input && {
    ...input,
    fields: input.fields.map(field => ({ ...field, blob: randomHex(16), nonce: nonce() })),
  };
  const result = JSON.parse(text.decode(await cryptoRecord({
    operation: command.kind, id, ciphertext, draft, value: command.value,
    nonce: nonce(), now: Math.floor(Date.now() / 1000),
  })));
  const changes = [{ key: [session.id, "items", id], value: decodeBase64(result.ciphertext) }];
  for (const blob of result.blobs) changes.push({
    key: [session.id, "blobs", id, blob.id], value: decodeBase64(blob.ciphertext),
  });
  if (result.activity) changes.push(await activityMutation(id, result.activity));
  await queueItem(db, session, id, changes, useService);
  await commitEncryptedRecords(db, changes);
}

async function readField(db, command) {
  const session = currentSession();
  const ciphertext = await readItem(db, command.id);
  const request = { id: command.id, ciphertext, field: command.field };
  const effect = JSON.parse(text.decode(await cryptoRecord({ ...request, operation: "read-plan" })));
  let value = effect.value;
  if (effect.blob) {
    const encrypted = await fetchBlob(db, session, command.id, effect.blob, verifyBlob);
    if (!encrypted) throw new Error("Field ciphertext not found");
    value = text.decode(await cryptoRecord({ ...request, operation: "read", blob_ciphertext: encodeBase64(encrypted) }));
  }
  return { field: value, item: command.id, key: command.field, destination: command.destination };
}

async function deleteItem(db, id) {
  const session = currentSession();
  const ciphertext = await readItem(db, id);
  await cryptoRecord({ id, ciphertext, operation: "validate-delete" });
  const blobs = await listEncryptedRecords(db, [session.id, "blobs", id]);
  const activity = await listEncryptedRecords(db, [session.id, "activity", id]);
  const changes = [
    { key: [session.id, "items", id], value: null },
    ...[...blobs, ...activity].map(([key]) => ({ key, value: null })),
  ];
  await queueItem(db, session, id, changes, useService);
  await commitEncryptedRecords(db, changes);
}

async function useService(operation, request) {
  return JSON.parse(text.decode(await invokeCrypto(operation, utf8.encode(JSON.stringify(request)))));
}

async function verifyBlob(digest, bytes) {
  const expected = utf8.encode(digest);
  const wire = new Uint8Array(expected.length + bytes.length);
  wire.set(expected);
  wire.set(bytes, expected.length);
  await invokeCrypto("verify_ciphertext_blob", wire);
}

async function synchronize(db) {
  const transport = sessionEffect("transport");
  if (!transport) return;
  try {
    await syncVault(db, transport, useService);
    sessionEffect("sync_result", { error: "" });
  } catch (error) {
    sessionEffect("sync_result", { error: error.message });
  }
}

async function idleEffect(event) {
  const action = JSON.parse(text.decode(await invokeCrypto("vault_idle_timer", utf8.encode(
    JSON.stringify({ ...event, now: Math.floor(performance.now()) }),
  ))));
  switch (action.kind) {
    case "ignore": return;
    case "cancel": clearTimeout(idleTimer); return;
    case "arm":
      clearTimeout(idleTimer);
      idleTimer = setTimeout(() => {
        pending = pending.then(() => navigator.locks.request("droppass:storage", () =>
          idleEffect({ kind: "expired", generation: action.generation })))
          .catch(error => self.postMessage({ event: "error", error: error.message }));
      }, action.delay);
      return;
    case "lock": publishState(await handle({ kind: "lock" })); return;
    default: throw new Error("Invalid vault timer effect");
  }
}

async function replaceSession(cloud = null) {
  await notificationEffect({ kind: "disable" });
  for (const id of await approvalInbox("clear")) finishApproval(id);
  if (cloud !== null) sessionEffect("commit", { cloud });
  await idleEffect({ kind: "replace" });
}

function publishState(state) {
  self.postMessage({ event: "state", result: state });
}

function queueHostEffect(effect) {
  pending = pending.then(() => navigator.locks.request("droppass:storage", effect))
    .catch(error => self.postMessage({ event: "error", error: error.message }));
}

async function notificationEffect(event) {
  const action = JSON.parse(text.decode(await invokeCrypto(
    "vault_notification_effect", utf8.encode(JSON.stringify(event)),
  )));
  switch (action.kind) {
    case "ignore": return;
    case "stop":
      clearTimeout(notificationTimer);
      notificationSocket?.abort();
      notificationSocket = null;
      return;
    case "wait":
      notificationTimer = setTimeout(() => queueHostEffect(() =>
        notificationEffect({ kind: "elapsed", generation: action.generation })), action.delay);
      return;
    case "connect": {
      const controller = new AbortController();
      notificationSocket = controller;
      void watchVault(sessionEffect("transport"), controller.signal, notification => queueHostEffect(async () => {
        if (controller.signal.aborted) return;
        const db = await database;
        const event = JSON.parse(text.decode(await invokeCrypto("vault_notification_message", utf8.encode(notification))
          .catch(error => { controller.abort(); throw error; })));
        if (event.kind === "approval") await receiveApproval(db, event.id);
        else if (event.kind === "sync") {
          await synchronize(db);
          publishState({ ...(await status(db)), items: await listItems(db) });
        }
      })).finally(() => queueHostEffect(() =>
        notificationEffect({ kind: "closed", generation: action.generation }))).catch(() => {});
      return;
    }
    default: throw new Error("Invalid browser notification effect");
  }
}

async function manageAuthorizations(db, { kind, id, minutes }) {
  const key = [currentSession().id, "grants"];
  const bytes = await readEncryptedRecord(db, key);
  const { authorizations, ciphertext } = await useService("change_record", {
    operation: kind, target: id, minutes, now: now(),
    ciphertext: bytes ? encodeBase64(bytes) : "", nonce: nonce(),
  });
  if (ciphertext) await commitEncryptedRecords(db, [{ key, value: decodeBase64(ciphertext) }]);
  return { authorizations };
}

async function approvalGrant(db, effect) {
  const key = [currentSession().id, "grants"];
  const current = await readEncryptedRecord(db, key);
  const result = await cryptoRecord({
    ...effect, ciphertext: current ? encodeBase64(current) : "",
    now: now(), nonce: nonce(),
    selected: effect.selected.map(item => ({ ...item, grant: randomHex(16) })),
  });
  return { key, value: decodeBase64(text.decode(result)) };
}

async function approvalInbox(kind, fields = {}) {
  const payload = utf8.encode(JSON.stringify({ kind, now: now(), ...fields }));
  return JSON.parse(text.decode(await invokeCrypto("vault_approval_inbox", payload)));
}

function finishApproval(id) {
  clearTimeout(approvalTimers.get(id));
  approvalTimers.delete(id);
  self.postMessage({ event: "finished", id });
}

async function receiveApproval(db, id) {
  const { id: vaultId, bearer } = currentSession();
  if (!await approvalInbox("can_fetch", { id })) return;
  const incoming = await requestVault(vaultId, "/approvals/" + id + "/request", { bearer });
  const bootstrap = await readEncryptedRecord(db, [vaultId, "bootstrap"]);
  const wire = { request_id: id, expires: incoming.expires, packet: incoming.packet, bootstrap: encodeBase64(bootstrap) };
  const signed = JSON.parse(text.decode(await invokeCrypto("open_approval", utf8.encode(JSON.stringify({ ...wire, now: now() })))));
  const receiptPrefix = [vaultId, "approval-receipts"];
  const receipts = await listEncryptedRecords(db, receiptPrefix);
  const expired = await approvalInbox("expired_receipts", {
    receipts: receipts.map(([key, expiration]) => ({ id: key[2], deadline: Number(text.decode(expiration)) })),
  });
  await commitEncryptedRecords(db, expired.map(id => ({ key: [...receiptPrefix, id], value: null })));
  if (!await claimEncryptedRecord(db, [vaultId, "approval-receipts", id], utf8.encode(String(incoming.expires)))) return;

  const rows = signed.read_records ? await listEncryptedRecords(db, [vaultId, "items"]) : [];
  const grants = signed.read_records ? await readEncryptedRecord(db, [vaultId, "grants"]) : null;
  const dispatch = await useService("plan_browser_approval", {
    id, wire, signed, now: now(),
    entries: rows.map(([key, value]) => ({ id: key[2], ciphertext: encodeBase64(value) })),
    grants: grants ? encodeBase64(grants) : "",
  });
  if (!dispatch) return;
  approvalTimers.set(id, setTimeout(() => queueHostEffect(async () => {
    if (await approvalInbox("expire", { id })) finishApproval(id);
  }), dispatch.delay));
  if (dispatch.event) self.postMessage(dispatch.event);
  if (dispatch.answer) await answerApproval(db, dispatch.answer, dispatch.reuse);
}

async function answerApproval(db, command, reuse = false) {
  const effect = await approvalInbox("decide", { id: command.id, allow: command.allow });
  finishApproval(command.id);
  if (!effect) return;
  const session = currentSession();
  const approval = effect.payload;
  const { wire } = approval;
  const rows = effect.read_records ? await listEncryptedRecords(db, [session.id, "items"]) : [];
  const decision = JSON.parse(text.decode(await invokeCrypto("validate_browser_decision", utf8.encode(JSON.stringify({
    approval, command, reuse, entries: rows.map(([key, value]) => ({ id: key[2], ciphertext: encodeBase64(value) })),
  })))));
  const { grant, audit, blobs = [], ...proof } = decision;
  const args = {
    ...wire, ...proof, now: now(), random: encodeBase64(crypto.getRandomValues(new Uint8Array(64 + 12))),
    blob_ciphertexts: {},
  };
  for (const blob of blobs) {
    const ciphertext = await fetchBlob(db, session, proof.item_id, blob, verifyBlob);
    if (!ciphertext) throw new Error("Field ciphertext not found");
    args.blob_ciphertexts[blob] = encodeBase64(ciphertext);
  }
  const sealed = await invokeCrypto("answer_approval", utf8.encode(JSON.stringify(args)));
  if (grant) {
    const grantWrite = await approvalGrant(db, grant);
    const activity = await activityMutation(audit.item, audit.action, audit.fields);
    await commitEncryptedRecords(db, [grantWrite, activity]);
    publishState(await manageAuthorizations(db, { kind: "grant-list" }));
  }
  await requestVault(session.id, "/approvals/" + command.id + "/response", {
    method: "PUT", bearer: session.bearer, body: { packet: encodeBase64(sealed) },
  });
}

async function openVault(db, command, readActive) {
  wasmExports.lock_vault();
  await replaceSession();
  // Loading the active pointer and cloud marker is an IndexedDB host read.
  let id = command.id || "";
  let cloud = false;
  if (readActive) {
    const active = await readEncryptedRecord(db, activeKey);
    id = active ? text.decode(active) : "";
    cloud = Boolean(await readEncryptedRecord(db, [id, "cloud"]));
  }
  const plan = await useService("vault_setup_plan", { kind: command.kind, id, cloud });
  let vault;
  switch (plan.source) {
    case "generate":
      vault = await createBootstrap(command.password);
      break;
    case "download": {
      const { bootstrap } = await requestVault(plan.id, "/bootstrap");
      vault = await unlockBootstrap(decodeBase64(bootstrap), command.password, plan.id, plan.cloud);
      break;
    }
    case "read-local": {
      const bootstrap = await readEncryptedRecord(db, [plan.id, "bootstrap"]);
      if (!bootstrap) throw new Error("The vault bootstrap is missing");
      vault = await unlockBootstrap(bootstrap, command.password, plan.id, plan.cloud);
      break;
    }
    default: throw new Error("Invalid bootstrap host effect");
  }
  if (plan.register) {
    await requestVault(vault.id, "", {
      method: "PUT", bearer: vault.bearer, body: { bootstrap: encodeBase64(vault.bootstrap) },
    });
  }
  if (plan.persist) await setActive(db, vault, plan.cloud);
  else await replaceSession(plan.cloud);
  if (!plan.synchronize) return status(db);
  await synchronize(db);
  return { ...(await status(db)), items: await listItems(db) };
}

async function handle(command) {
  await cryptoModule;
  const db = await database;
  const effect = await useService("vault_command_effect", { kind: command.kind });
  switch (effect) {
    case "touch":
      await idleEffect({ kind: "touch" });
      return { ignored: true };
    case "load":
      sessionEffect("load", command);
      return status(db);
    case "open":
      return openVault(db, command, false);
    case "open-saved":
      return openVault(db, command, true);
    case "register":
    case "register-and-attach": {
      const { id, bearer } = currentSession();
      const bootstrap = await readEncryptedRecord(db, [id, "bootstrap"]);
      await requestVault(id, "", { method: "PUT", bearer, body: { bootstrap: encodeBase64(bootstrap) } });
      if (effect === "register-and-attach") {
        await attachVault(db, id, useService);
        sessionEffect("cloud");
      }
      break;
    }
    case "lock":
      wasmExports.lock_vault();
      await replaceSession();
      return status(db);
    case "respond":
      await answerApproval(db, command);
      return { ignored: true };
    case "read":
      return readField(db, command);
    case "activity":
      return listActivity(db, command.id);
    case "authorizations":
      return manageAuthorizations(db, command);
    case "write":
      await updateItem(db, command);
      break;
    case "erase":
      await deleteItem(db, command.id);
      break;
    case "sync":
      break;
    default:
      throw new Error("Invalid browser vault host effect");
  }
  await synchronize(db);
  return { ...(await status(db)), items: await listItems(db) };
}

// Serialize mutations even when a command awaits IndexedDB or module startup.
let pending = Promise.resolve();
self.onmessage = ({ data }) => {
  pending = pending.then(async () => {
    try {
      const result = await navigator.locks.request("droppass:storage", () => handle(data));
      await notificationEffect({ kind: "refresh" });
      self.postMessage({ request: data.request, result });
    } catch (error) {
      wasmExports?.discard_staged_vault();
      self.postMessage({ request: data.request, error: error.message });
    }
  });
};
