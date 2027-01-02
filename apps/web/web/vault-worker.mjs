import { acknowledgeSuccession, normalizeSecurityAlert, recheckSecurityAlert, trustMemberIdentity, profile4, monitorPorts, attachVault, decodeBase64, encodeBase64, encodeBase64Url, fetchBlob, fieldReadReply, flushLeaseOutbox as flushLeaseChanges, queueItem, submitApprovalResponse, randomHex, requestVault, watchVault, syncVault } from "./vault-sync.mjs";
import { createPionRuntime } from "./pion_wasm_rt_web.min.mjs";
import { claimEncryptedRecord, commitEncryptedRecords, listEncryptedKeys, listEncryptedRecords, openEncryptedStore, readEncryptedRecord } from "./encrypted-store.mjs";

const text = new TextDecoder();
const utf8 = new TextEncoder();
const activeKey = ["vault", "active"];
const catalogKey = ["vault", "catalog"];
let wasmExports;
let notificationSocket = null;
let notificationTimer;
let idleTimer = null;
const approvalTimers = new Map();
const owners = new WeakMap();
const ports = monitorPorts(port => {
  const owner = owners.get(port);
  owners.delete(port);
  queueHostEffect(() => useService("vault_one_password_import", { kind: "discard", owner }));
}, port => {
  // Queue the missed state before the command that woke this client.
  queueHostEffect(async () => {
    const db = await database;
    await ensureSelectedSession(db);
    const state = await openedVaultState(db, await status(db));
    ports.send(port, { event: "state", result: state });
    if (state.unlocked) {
      for (const event of await approvalInbox("prompts")) ports.send(port, event);
    }
  });
});
setInterval(ports.tick, 30000);
const now = () => Math.floor(Date.now() / 1000);
const LEASE_RETRY_MIN_MS = 5_000;
const LEASE_RETRY_MAX_MS = 300_000;
const database = openEncryptedStore();
database.catch(() => {});
const runtime = createPionRuntime();
const cryptoModule = WebAssembly.instantiateStreaming(fetch(new URL("./droppass_web_crypto.wasm", import.meta.url)), runtime.imports)
  .then(({ instance }) => {
    runtime.bindExports(instance.exports);
    wasmExports = instance.exports;
    return wasmExports;
  });
cryptoModule.catch(() => {});

function withStorageLock(run) {
  if (!globalThis.navigator?.locks?.request) return Promise.resolve().then(run);
  return Promise.resolve().then(() => navigator.locks.request("droppass:storage", run));
}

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

let connected;
let selectedOrgVaultId = "";
const alertsByVault = new Map();
const orgVaultsKey = (id) => [id, "p4", "org_vaults"];

function alertForVault(orgId = "") {
  return alertsByVault.get(orgId || "") ?? "";
}

function syncLegacyAlertField() {
  if (!connected) return;
  connected.alert = alertForVault(activeOrgVaultId(connected));
}

function setAlertForVault(orgId = "", detail = "") {
  const key = orgId || "";
  const next = String(detail ?? "").trim();
  if (next) alertsByVault.set(key, next);
  else alertsByVault.delete(key);
  syncLegacyAlertField();
}

function clearAllAlerts() {
  alertsByVault.clear();
  syncLegacyAlertField();
}

function resolveAlertTargetOrg(transport, requestedVaultId = "") {
  if (!transport) return "";
  if (requestedVaultId) {
    if (requestedVaultId === transport.id) return "";
    if (transport.orgVaults?.some(row => row.vault_id === requestedVaultId)) return requestedVaultId;
  }
  return activeOrgVaultId(transport);
}

function alertMatchesOtherVault(activeOrg, message) {
  const msg = String(message ?? "").trim();
  if (!msg) return false;
  const activeKey = activeOrg || "";
  for (const [key, detail] of alertsByVault) {
    if (key !== activeKey && detail && msg.includes(detail)) return true;
  }
  return false;
}
const hexIdPattern = /^[0-9a-f]{32}$/;

function normalizeOrgVaults(rows) {
  if (!Array.isArray(rows)) return [];
  const seen = new Set();
  const out = [];
  for (const row of rows) {
    const vaultId = typeof row?.vault_id === "string" ? row.vault_id : "";
    const orgId = typeof row?.org_id === "string" ? row.org_id.trim() : "";
    const role = typeof row?.role === "string" ? row.role : "";
    if (!hexIdPattern.test(vaultId) || !orgId || !["owner", "admin", "member"].includes(role)) continue;
    if (seen.has(vaultId)) continue;
    seen.add(vaultId);
    out.push({ vault_id: vaultId, org_id: orgId, role });
  }
  return out;
}

function orgVaultDisplayName(row) {
  return `团队库 · ${row.org_id}`;
}

function activeOrgVaultId(session) {
  if (!selectedOrgVaultId || !connected || session?.id !== connected.id) return "";
  return connected.orgVaults?.some(row => row.vault_id === selectedOrgVaultId) ? selectedOrgVaultId : "";
}

function scopePaths(id, orgId = "") {
  if (!orgId) {
    return {
      orgId: "",
      prefix: [id],
      items: [id, "items"],
      blobs: [id, "blobs"],
      activity: [id, "activity"],
      pending: [id, "pending"],
      watermark: [id, "p4", "watermark"],
      alert: [id, "p4", "security_alert"],
    };
  }
  const prefix = [id, "p4", "org", orgId];
  return {
    orgId,
    prefix,
    items: [...prefix, "items"],
    blobs: [...prefix, "blobs"],
    activity: [...prefix, "activity"],
    pending: [...prefix, "pending"],
    watermark: [...prefix, "watermark"],
    alert: [...prefix, "security_alert"],
  };
}

function currentScopePaths(session) {
  return scopePaths(session.id, activeOrgVaultId(session));
}

function scopedTransport(transport, orgId = "") {
  if (!orgId) return transport;
  const paths = scopePaths(transport.id, orgId);
  return {
    ...transport,
    storagePrefix: paths.prefix,
    watermarkKey: paths.watermark,
    alertKey: paths.alert,
    remoteOverride: orgId,
  };
}

function currentTransport() {
  const current = sessionEffect("transport");
  return current && connected?.id === current.id ? connected : null;
}

async function restoreProfile(db, id) {
  const raw = await readEncryptedRecord(db, [id, "p4", "binding"]);
  if (!raw) throw new Error("请重新登录 AFK ID");
  const backup = await readEncryptedRecord(db, [id, "p4", "backup"]);
  const orgRaw = await readEncryptedRecord(db, orgVaultsKey(id));
  const orgVaults = orgRaw ? normalizeOrgVaults(JSON.parse(text.decode(orgRaw))) : [];
  const binding = encodeBase64(raw);
  const account = await profile4("restore", { binding, backup: backup ? encodeBase64(backup) : "" }, useService);
  const personalAlert = await readEncryptedRecord(db, [id, "p4", "security_alert"]);
  alertsByVault.clear();
  if (personalAlert) {
    const decoded = text.decode(personalAlert).trim();
    if (decoded) alertsByVault.set("", decoded);
  }
  for (const ov of orgVaults) {
    const orgAlert = await readEncryptedRecord(db, scopePaths(id, ov.vault_id).alert);
    if (orgAlert) {
      const decoded = text.decode(orgAlert).trim();
      if (decoded) alertsByVault.set(ov.vault_id, decoded);
    }
  }
  connected = { ...account, id, binding, phrase: account.phrase || "", alert: "", orgVaults };
  syncLegacyAlertField();
  if (connected.alert) publish({ event: "security-alert", detail: connected.alert });
}

async function loginProfile(db, id, command) {
  const key = [id, "p4", "seed"];
  let seed = await readEncryptedRecord(db, key);
  if (!seed) {
    seed = decodeBase64(await profile4("seed", {}, useService));
    await commitEncryptedRecords(db, [{ key, value: seed }]);
  }
  const login = await profile4("login", { jwt: command.jwt, words: command.kind === "recover" ? command.password : "",
    seed: encodeBase64(seed) }, useService);
  if (login.backup) {
    await commitEncryptedRecords(db, [{ key: [id, "p4", "backup"], value: decodeBase64(login.backup) }]);
  }
  if (login.vault_error || !login.remote || !login.binding) {
    connected = { ...(connected || {}), id, phrase: login.phrase || "" };
    throw new Error(login.vault_error || "无法找到同步库，请先备份恢复词");
  }
  const orgVaults = normalizeOrgVaults(login.vaults);
  await commitEncryptedRecords(db, [{ key: orgVaultsKey(id), value: utf8.encode(JSON.stringify(orgVaults)) }]);
  await attachVault(db, id, login.binding, login.remote);
  await restoreProfile(db, id);
  sessionEffect("cloud");
  return login.phrase;
}

function currentSession() {
  const session = sessionEffect("status");
  return connected && session?.id === connected.id ? { ...session, ...connected } : session;
}

async function ensureSelectedSession(db) {
  const session = currentSession();
  if (!session) return false;
  const active = await readEncryptedRecord(db, activeKey);
  if (active && text.decode(active) === session.id) return true;
  wasmExports.lock_vault();
  await replaceSession();
  return false;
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
  return { id, bootstrap: result.subarray(32) };
}

async function status(db) {
  const catalog = await planCatalog(db, "read");
  const session = currentSession();
  const selected = session?.id === catalog.active ? session : null;
  const orgId = selected ? activeOrgVaultId(selected) : "";
  const localVaults = await Promise.all(catalog.catalog.vaults.map(async vault => ({
    ...vault, synced: Boolean(await readEncryptedRecord(db, [vault.id, "cloud"])),
  })));
  const orgVaults = selected && Array.isArray(selected.orgVaults)
    ? selected.orgVaults.map(row => ({
      id: row.vault_id,
      name: orgVaultDisplayName(row),
      synced: true,
      orgId: row.org_id,
      role: row.role,
    }))
    : [];
  const activeAlert = selected ? alertForVault(orgId) : "";
  const rawSyncError = selected?.syncError ?? "";
  const syncError = rawSyncError && alertMatchesOtherVault(orgId, rawSyncError) ? "" : rawSyncError;
  return {
    id: orgId || catalog.active || null,
    unlocked: Boolean(selected),
    cloud: Boolean(selected?.cloud),
    remote: orgId || selected?.remote || "",
    server: self.location.origin,
    securityAlert: activeAlert,
    securityAlertVaultId: activeAlert ? (orgId || catalog.active || "") : "",
    phrase: selected?.phrase ?? "",
    syncError,
    vaults: [...localVaults, ...orgVaults],
    settings: catalog.settings,
  };
}

async function planCatalog(db, kind, args = {}) {
  const [active, catalog] = await Promise.all([
    readEncryptedRecord(db, activeKey), readEncryptedRecord(db, catalogKey),
  ]);
  return useService("vault_browser_catalog", {
    kind, active: active ? text.decode(active) : "", catalog: catalog ? JSON.parse(text.decode(catalog)) : null,
    origin: self.location.origin, ...args,
  });
}

function catalogWrites(plan) {
  return [
    { key: catalogKey, value: utf8.encode(JSON.stringify(plan.catalog)) },
    { key: activeKey, value: plan.active ? utf8.encode(plan.active) : null },
  ];
}

async function setActive(db, vault, cloud, plan) {
  await commitEncryptedRecords(db, [
    { key: [vault.id, "bootstrap"], value: vault.bootstrap },
    { key: [vault.id, "cloud"], value: cloud ? new Uint8Array([1]) : null },
    ...catalogWrites(plan),
  ]);
  sessionEffect("preferences", plan.settings);
  await replaceSession(cloud, vault.id);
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
  const result = await invokeCrypto("unlock_vault", payload);
  return { id: text.decode(result.subarray(0, 32)), bootstrap };
}

function nonce() {
  return encodeBase64(crypto.getRandomValues(new Uint8Array(12)));
}

async function cryptoRecord(request) {
  return invokeCrypto("change_record", utf8.encode(JSON.stringify(request)));
}

async function readItem(db, id) {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const encrypted = await readEncryptedRecord(db, [...scope.items, id]);
  if (!encrypted) throw new Error("Item not found");
  return encodeBase64(encrypted);
}

async function listItems(db) {
  const session = currentSession();
  if (!session) return [];
  const scope = currentScopePaths(session);
  const rows = await listEncryptedRecords(db, scope.items);
  const items = [];
  for (const [key, bytes] of rows) {
    const itemId = key[scope.items.length];
    const result = await cryptoRecord({ operation: "show", id: itemId, ciphertext: encodeBase64(bytes) });
    items.push(JSON.parse(text.decode(result)));
  }
  return items;
}

async function activityMutation(id, action, fields = "") {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const record = randomHex(16);
  const ciphertext = await cryptoRecord({ operation: "log", id, record, action, fields, nonce: nonce(), now: now() });
  return { key: [...scope.activity, id, record], value: decodeBase64(text.decode(ciphertext)) };
}

async function listActivity(db, id) {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const records = await listEncryptedRecords(db, [...scope.activity, id]);
  const recIdx = scope.activity.length + 1;
  const rows = await useService("change_record", {
    operation: "activity", id,
    records: records.map(([key, value]) => ({ record: key[recIdx], ciphertext: encodeBase64(value) })),
  });
  return { activity: { id, rows } };
}

// Pending deletions and deadline changes of server lease halves. They are
// committed with the grant change that causes them and leave the queue only
// once the service confirms, so an offline revocation is never lost.
const leaseOutboxKey = (vault, lease) => [vault, "lease-outbox", lease];

function leaseOutboxWrites(vault, ops = []) {
  return ops.map(op => ({ key: leaseOutboxKey(vault, op.id), value: utf8.encode(JSON.stringify(op)) }));
}

// Sends queued lease changes. Failures stay queued and are retried with
// bounded backoff, so an erasure never waits for an unrelated change.
const leaseRetry = { timer: null, delay: LEASE_RETRY_MIN_MS };

async function flushLeaseOutbox(db) {
  const transport = currentTransport();
  if (!transport) return;
  clearTimeout(leaseRetry.timer);
  leaseRetry.timer = null;
  try {
    await flushLeaseChanges(db, transport);
    leaseRetry.delay = LEASE_RETRY_MIN_MS;
  } catch {
    leaseRetry.timer = setTimeout(() => queueHostEffect(async () => flushLeaseOutbox(await database)), leaseRetry.delay);
    leaseRetry.delay = Math.min(leaseRetry.delay * 2, LEASE_RETRY_MAX_MS);
  }
}

// Ends the leases that answer for items whose content changed. Returns the
// writes to commit together with that change.
async function forgetItemLeases(db, items) {
  const targets = [...items];
  if (!targets.length) return [];
  const session = currentSession();
  const key = [session.id, "grants"];
  const bytes = await readEncryptedRecord(db, key);
  if (!bytes) return [];
  const { ciphertext, leases } = JSON.parse(text.decode(await cryptoRecord({
    operation: "grant-forget-items", targets, now: now(), ciphertext: encodeBase64(bytes), nonce: nonce(),
  })));
  if (!ciphertext) return [];
  return [{ key, value: decodeBase64(ciphertext) }, ...leaseOutboxWrites(session.id, leases)];
}

// Prepares a two-of-two lease for a reusable remote read: records its ID
// on the grant and draws its secrets. Returns null when no lease applies.
async function prepareLease(grantWrite, approval, proof, grant) {
  const lease = randomHex(16);
  const signed = approval.signed;
  const item = grant.selected.find(entry => entry.id === proof.item_id);
  const result = JSON.parse(text.decode(await cryptoRecord({
    operation: "grant-lease", lease, signed, now: now(), nonce: nonce(),
    ciphertext: encodeBase64(grantWrite.value), agent: signed.fingerprint, item: proof.item_id,
    item_name: item ? item.name : "", fields: signed.fields,
  })));
  if (!result.lease) return null;
  return {
    id: lease, expires: result.lease.expires ?? null, grants: decodeBase64(result.ciphertext), ops: result.leases,
    random: crypto.getRandomValues(new Uint8Array(32 * 3 + 12)),
  };
}

// Publishes a prepared lease's server half. Returns whether the CLI may
// receive the lease; on any doubt the half's erasure is queued instead.
async function publishLease(db, lease, proof) {
  const session = currentSession();
  const share = lease.random.slice(32, 64);
  const token = lease.random.slice(64, 96);
  const erase = () => commitEncryptedRecords(db, leaseOutboxWrites(session.id, [{ id: lease.id, op: "delete" }]));
  try {
    const verifier = new Uint8Array(await crypto.subtle.digest("SHA-256", token));
    try {
      await requestVault(session.remote ?? session.id, "/leases/" + lease.id, {
        method: "PUT", bearer: session.bearer,
        body: { verifier: encodeBase64Url(verifier), share: encodeBase64Url(share), label: "", expires: lease.expires },
      });
    } catch (error) {
      // An older or unreachable service only withholds the lease. Unless the
      // service refused it outright, erase a half it may have stored.
      if (!(error.status >= 400 && error.status < 500)) await erase();
      return false;
    }
    // The item must still hold the content this approval read.
    const stored = await readEncryptedRecord(db, [session.id, "items", proof.item_id]);
    if (!stored || encodeBase64(stored) !== proof.item_ciphertext) {
      await erase();
      return false;
    }
    return true;
  } catch (error) {
    await erase();
    await flushLeaseOutbox(db);
    throw error;
  } finally {
    share.fill(0);
    token.fill(0);
  }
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
  // Favorites and restores leave content unchanged; every other edit ends
  // the item's leases so an offline CLI cannot keep reading old values.
  const unchanged = command.kind === "favorite" || (command.kind === "trash" && !command.value);
  const isOrg = Boolean(activeOrgVaultId(session));
  await commitItem(db, session, id, result, !isOrg && command.id && !unchanged ? await forgetItemLeases(db, [id]) : [], { isCreate: !command.id });
}

async function commitItem(db, session, id, result, extra = [], { isCreate = false } = {}) {
  const scope = currentScopePaths(session);
  const changes = [{ key: [...scope.items, id], value: decodeBase64(result.ciphertext) }];
  for (const blob of result.blobs) changes.push({
    key: [...scope.blobs, id, blob.id], value: decodeBase64(blob.ciphertext),
  });
  if (result.activity) changes.push(await activityMutation(id, result.activity));
  await queueItem(db, session, id, changes, useService, result.references, {
    isCreate,
    storagePrefix: scope.prefix,
    forcePending: Boolean(scope.orgId),
  });
  await commitEncryptedRecords(db, [...changes, ...extra]);
}

async function previewImport(db, command) {
  const processImport = (kind, params = {}) => useService("vault_one_password_import", { kind, owner: command.owner, ...params });
  if (command.action === "select") {
    const rowId = command.row_id ?? command.source_key ?? "";
    return { import_status: await processImport("select", { row_id: rowId, source_key: command.source_key ?? rowId, selected: Boolean(command.selected) }) };
  }
  if (command.action === "select-merge") {
    return { import_status: await processImport("select-merge", { merge_id: command.merge_id ?? "", selected: Boolean(command.selected) }) };
  }
  if (command.action === "select-all-merges") {
    return { import_status: await processImport("select-all-merges", { selected: Boolean(command.selected) }) };
  }
  const session = currentSession();
  const rows = await listEncryptedRecords(db, [session.id, "items"]);
  const payload = Array.isArray(command.files)
    ? { files: command.files }
    : { name: command.name, archive: command.archive };
  let reply = await processImport("preview", {
    ...payload,
    entries: rows.map(([key, value]) => ({ id: key[2], ciphertext: encodeBase64(value) })),
  });
  if (reply.kind === "need-blobs") {
    const blobs = [];
    for (const spec of reply.blobs) {
      const raw = await readEncryptedRecord(db, [session.id, "blobs", spec.item, spec.blob]);
      if (raw) blobs.push({ ...spec, ciphertext: encodeBase64(raw) });
    }
    reply = await processImport("preview-blobs", { blobs });
  }
  return { import_status: reply };
}

async function runImport(db, owner, onProgress) {
  const session = currentSession();
  const rows = await listEncryptedRecords(db, [session.id, "items"]);
  const processImport = (kind, params = {}) => useService("vault_one_password_import", { kind, owner, ...params });
  let effect = await processImport("begin", {
    entries: rows.map(([key, value]) => ({ id: key[2], ciphertext: encodeBase64(value) })),
  });
  while (effect.kind === "seal") {
    onProgress({ event: "state", result: { import_status: { kind: "progress", position: effect.position, total: effect.total } } });
    const id = randomHex(16);
    let success = false;
    try {
      const result = await processImport("seal", {
        id, now: now(), nonce: nonce(),
        fields: Array.from({ length: effect.fields }, () => ({ blob: randomHex(16), nonce: nonce() })),
      });
      await commitItem(db, session, id, result, [], { isCreate: true });
      success = true;
    } catch {
      // Return the storage outcome to the Pion import iterator, which owns duplicate tracking and the summary.
    }
    effect = await processImport("stored", { success });
  }
  await processImport("discard");
  await synchronize(db);
  return { import_status: effect, items: await listItems(db) };
}

async function readField(db, command) {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const ciphertext = await readItem(db, command.id);
  const request = { id: command.id, ciphertext, field: command.field };
  const effect = JSON.parse(text.decode(await cryptoRecord({ ...request, operation: "read-plan" })));
  let value = effect.value;
  if (effect.blob) {
    const encrypted = await fetchBlob(db, session, command.id, effect.blob, scope.blobs);
    if (!encrypted) throw new Error("Field ciphertext not found");
    value = text.decode(await cryptoRecord({ ...request, operation: "read", blob_ciphertext: encodeBase64(encrypted) }));
  }
  return fieldReadReply(command, scope.orgId || session.id, value);
}

async function exportAttachment(db, command) {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const ciphertext = await readItem(db, command.id);
  const request = { id: command.id, ciphertext, field: command.field };
  const effect = await useService("change_record", { ...request, operation: "export-plan" });
  const encrypted = await fetchBlob(db, session, command.id, effect.blob, scope.blobs);
  if (!encrypted) throw new Error("Attachment ciphertext not found");
  const data = await cryptoRecord({ ...request, operation: "export", blob_ciphertext: encodeBase64(encrypted) });
  return { download: { name: effect.name, data } };
}

async function deleteItem(db, id) {
  const session = currentSession();
  const scope = currentScopePaths(session);
  const ciphertext = await readItem(db, id);
  await cryptoRecord({ id, ciphertext, operation: "validate-delete" });
  const blobs = await listEncryptedRecords(db, [...scope.blobs, id]);
  const activity = await listEncryptedRecords(db, [...scope.activity, id]);
  const changes = [
    { key: [...scope.items, id], value: null },
    ...[...blobs, ...activity].map(([key]) => ({ key, value: null })),
  ];
  await queueItem(db, session, id, changes, useService, undefined, {
    storagePrefix: scope.prefix,
    forcePending: Boolean(scope.orgId),
  });
  await commitEncryptedRecords(db, [...changes, ...(scope.orgId ? [] : await forgetItemLeases(db, [id]))]);
}

async function useService(operation, request) {
  return JSON.parse(text.decode(await invokeCrypto(operation, utf8.encode(JSON.stringify(request)))));
}

let polling = false;
setInterval(() => {
  if (!connected || polling) return;
  polling = true;
  queueHostEffect(async () => {
    try {
      const db = await database;
      if (await ensureSelectedSession(db) && connected) {
        await synchronize(db);
        publishState({ ...(await status(db)), items: await listItems(db) });
      }
    } finally { polling = false; }
  });
}, 30000);

async function blockProfile(db, transport, message, orgId = "") {
  const alert = normalizeSecurityAlert(message);
  setAlertForVault(orgId, alert);
  if (activeOrgVaultId(transport) === (orgId || "")) {
    publish({ event: "security-alert", detail: alert });
  }
  const key = scopePaths(transport.id, orgId).alert;
  await commitEncryptedRecords(db, [{ key, value: utf8.encode(alert) }]);
}

async function synchronize(db) {
  const transport = currentTransport();
  if (!transport) return;
  const activeOrg = activeOrgVaultId(transport);
  const personalBlocked = Boolean(alertForVault(""));
  const initialOrgs = transport.orgVaults ?? [];
  if (personalBlocked && initialOrgs.every(ov => Boolean(alertForVault(ov.vault_id)))) return;
  publish({ event: "sync-status", status: "SYNCING" });
  let activeError = "";
  if (!personalBlocked) {
    try {
      // Lease erasures queued while offline go out first; a failure keeps
      // them queued without blocking item synchronization.
      await flushLeaseOutbox(db);
      // Content changed elsewhere ends its leases with the page that changed it.
      try {
        const personalTransport = { ...transport, alert: "" };
        await syncVault(db, personalTransport, useService, items => forgetItemLeases(db, items));
        if (personalTransport.alert) {
          await blockProfile(db, transport, personalTransport.alert, "");
          if (activeOrg === "") activeError = personalTransport.alert;
        }
      } finally {
        // Erasures queued by committed pages go out even when a later page
        // failed, before reporting SYNCED.
        await flushLeaseOutbox(db);
      }
      try {
        const directory = await profile4("directory", { binding: transport.binding }, useService);
        const nextOrgVaults = normalizeOrgVaults(directory?.vaults);
        if (Array.isArray(directory?.vaults)) {
          transport.orgVaults = nextOrgVaults;
          await commitEncryptedRecords(db, [{ key: orgVaultsKey(transport.id), value: utf8.encode(JSON.stringify(nextOrgVaults)) }]);
        }
      } catch {
        // Keep cached org vaults when directory refresh is unavailable offline.
      }
    } catch (error) {
      if (/rollback_detected|pinned_key_mismatch|SuccessionDetected|invalid_transition/.test(error.message)) {
        await blockProfile(db, transport, error.message, "");
      }
      if (activeOrg === "") activeError = error.message;
    }
  }
  for (const ov of transport.orgVaults ?? []) {
    if (alertForVault(ov.vault_id)) continue;
    try {
      const orgTransport = scopedTransport(transport, ov.vault_id);
      orgTransport.alert = "";
      await syncVault(db, orgTransport, useService, async () => []);
      if (orgTransport.alert) {
        await blockProfile(db, transport, orgTransport.alert, ov.vault_id);
        if (activeOrg === ov.vault_id) activeError = orgTransport.alert;
      }
    } catch (error) {
      if (/rollback_detected|pinned_key_mismatch|SuccessionDetected|invalid_transition/.test(error.message)) {
        await blockProfile(db, transport, error.message, ov.vault_id);
      }
      if (activeOrg === ov.vault_id) activeError = error.message;
    }
  }
  syncLegacyAlertField();
  const activeAlert = alertForVault(activeOrg);
  if (activeError || activeAlert) {
    const detail = activeError || activeAlert;
    sessionEffect("sync_result", { error: detail });
    publish({ event: "sync-status", status: "OFFLINE", detail });
  } else {
    sessionEffect("sync_result", { error: "" });
    publish({ event: "sync-status", status: "SYNCED" });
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
        pending = pending.then(() => withStorageLock(() =>
          idleEffect({ kind: "expired", generation: action.generation })))
          .catch(error => publish({ event: "error", error: error.message }));
      }, action.delay);
      return;
    case "lock": publishState(await handle({ kind: "lock" })); return;
    default: throw new Error("Invalid vault timer effect");
  }
}

async function replaceSession(cloud = null, id) {
  await useService("vault_one_password_import", { kind: "discard" });
  await notificationEffect({ kind: "disable" });
  for (const pendingId of await approvalInbox("clear")) finishApproval(pendingId);
  connected = null;
  selectedOrgVaultId = "";
  clearAllAlerts();
  if (cloud !== null) sessionEffect("commit", { cloud });
  if (cloud) {
    try { await restoreProfile(await database, id); }
    catch (error) {
      connected = null;
      selectedOrgVaultId = "";
      clearAllAlerts();
      wasmExports.lock_vault();
      throw error;
    }
  }
  await idleEffect({ kind: "replace" });
}

function publish(message, except) {
  for (const port of ports) {
    if (port !== except) ports.send(port, message);
  }
}

function publishState(state, except) {
  publish({ event: "state", result: state }, except);
}

function queueHostEffect(effect) {
  pending = pending.then(() => withStorageLock(effect))
    .catch(error => publish({ event: "error", error: error.message }));
}

async function backfillApprovals(db) {
  const transport = currentTransport();
  if (!transport || alertForVault("") || !transport.remote || !transport.bearer) return;
  try {
    const res = await requestVault(transport.remote, "/approvals", { bearer: transport.bearer });
    const list = Array.isArray(res) ? res : Array.isArray(res?.approvals) ? res.approvals : [];
    for (const item of list) {
      if (item?.status === "pending" && typeof item.req_id === "string" && /^[A-Za-z0-9_-]{1,128}$/.test(item.req_id)) {
        await receiveApproval(db, item.req_id);
      }
    }
  } catch {
    // Backfill is best-effort; reconnect retries automatically.
  }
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
      void watchVault(currentTransport(), controller.signal, notification => queueHostEffect(async () => {
        if (controller.signal.aborted) return;
        const db = await database;
        if (!await ensureSelectedSession(db)) {
          publishState(await status(db));
          return;
        }
        const event = JSON.parse(notification);
        if (event.vault_id !== connected?.remote) return;
        if (["vault.revoked", "member.removed"].includes(event.event)) {
          controller.abort();
          const { id } = connected;
          connected = null;
          sessionEffect("offline");
          await notificationEffect({ kind: "disable" });
          for (const pending of await approvalInbox("clear")) finishApproval(pending);
          await commitEncryptedRecords(db, [{ key: [id, "cloud"], value: null }, { key: [id, "p4", "binding"], value: null }]);
          publishState(await status(db));
          publish({ event: "sync-status", status: "OFFLINE", detail: "Vault access revoked" });
          return;
        }
        if (event.event === "approval.created" && typeof event.req_id === "string" && /^[A-Za-z0-9_-]{1,128}$/.test(event.req_id)) await receiveApproval(db, event.req_id);
        else if (event.event === "vault.connected") {
          await backfillApprovals(db);
          await synchronize(db);
          publishState({ ...(await status(db)), items: await listItems(db) });
        } else if (["vault.committed", "manifest.updated"].includes(event.event)) {
          await synchronize(db);
          publishState({ ...(await status(db)), items: await listItems(db) });
        }
      }), { onOpen: () => queueHostEffect(async () => {
        if (controller.signal.aborted) return;
        const db = await database;
        if (await ensureSelectedSession(db)) await backfillApprovals(db);
      }) }).finally(() => queueHostEffect(() =>
        notificationEffect({ kind: "closed", generation: action.generation }))).catch(() => {});
      return;
    }
    default: throw new Error("Invalid browser notification effect");
  }
}

async function manageAuthorizations(db, { kind, id, minutes }) {
  const key = [currentSession().id, "grants"];
  const bytes = await readEncryptedRecord(db, key);
  const { authorizations, ciphertext, leases = [] } = await useService("change_record", {
    operation: kind, target: id, minutes, now: now(),
    ciphertext: bytes ? encodeBase64(bytes) : "", nonce: nonce(),
  });
  if (ciphertext) {
    await commitEncryptedRecords(db, [{ key, value: decodeBase64(ciphertext) }, ...leaseOutboxWrites(key[0], leases)]);
  }
  if (leases.length) await flushLeaseOutbox(db);
  return { authorizations };
}

async function approvalGrant(db, effect) {
  const key = [currentSession().id, "grants"];
  const current = await readEncryptedRecord(db, key);
  const { ciphertext, leases = [] } = JSON.parse(text.decode(await cryptoRecord({
    ...effect, ciphertext: current ? encodeBase64(current) : "",
    now: now(), nonce: nonce(),
    selected: effect.selected.map(item => ({ ...item, grant: randomHex(16) })),
  })));
  // A renewal can move the deadline of a lease on the renewed grant.
  return { key, value: decodeBase64(ciphertext), leases: leaseOutboxWrites(key[0], leases) };
}

async function approvalInbox(kind, fields = {}) {
  const payload = utf8.encode(JSON.stringify({ kind, now: now(), ...fields }));
  return JSON.parse(text.decode(await invokeCrypto("vault_approval_inbox", payload)));
}

function finishApproval(id) {
  clearTimeout(approvalTimers.get(id));
  approvalTimers.delete(id);
  publish({ event: "finished", id });
}

async function receiveApproval(db, id) {
  if (!currentSession()?.binding || alertForVault("")) return;
  const { id: vaultId, bearer } = currentSession();
  if (!await approvalInbox("can_fetch", { id })) return;
  const wmState = await readEncryptedRecord(db, [vaultId, "p4", "watermark"]);
  const incoming = await profile4("approval", {
    binding: currentSession().binding,
    request_id: id,
    now: now(),
    watermark: wmState ? encodeBase64(wmState) : "",
  }, useService);
  const wire = { request_id: id, expires: incoming.expires, digest: incoming.digest, accepts_lease: true };
  const signed = incoming.signed;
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
  if (dispatch.event) publish(dispatch.event);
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
  const currentGrants = await readEncryptedRecord(db, [session.id, "grants"]);
  const decision = JSON.parse(text.decode(await invokeCrypto("validate_browser_decision", utf8.encode(JSON.stringify({
    approval, command, reuse, now: now(), grants: currentGrants ? encodeBase64(currentGrants) : "",
    entries: rows.map(([key, value]) => ({ id: key[2], ciphertext: encodeBase64(value) })),
  })))));
  const { grant, audit, blobs = [], ...proof } = decision;
  const args = { ...wire, ...proof, now: now(), blob_ciphertexts: {} };
  for (const blob of blobs) {
    const ciphertext = await fetchBlob(db, session, proof.item_id, blob);
    if (!ciphertext) throw new Error("Field ciphertext not found");
    args.blob_ciphertexts[blob] = encodeBase64(ciphertext);
  }
  const grantWrite = grant ? await approvalGrant(db, grant) : null;
  const outbox = grantWrite ? [...grantWrite.leases] : [];
  // Only a CLI that announced lease support receives the three-element reply.
  const lease = grantWrite && wire.accepts_lease && session.bearer
    ? await prepareLease(grantWrite, approval, proof, grant) : null;
  let leasePublished = false;
  let leased = false;
  let won = false;
  try {
    const state = await readEncryptedRecord(db, [session.id, "p4", "watermark"]);
    const offer = lease && { id: lease.id, expires: lease.expires, random: encodeBase64(lease.random) };
    // Encrypted before the upload: a reply whose outcome stays unknown may have reached the CLI.
    const auditWrite = audit ? await activityMutation(audit.item, audit.action, audit.fields) : null;
    const outcome = await submitApprovalResponse({
      submit: async () => {
        if (alertForVault("") || !session.binding) throw new Error("Approval blocked");
        const decision = await profile4("decide", { ...args, binding: session.binding,
          watermark: state ? encodeBase64(state) : "", lease: offer }, useService).catch(async error => {
          if (/Sync before approving|SuccessionDetected|invalid_transition|pinned_key_mismatch|rollback_detected/.test(error.message)) {
            if (!error.message.includes("Sync before approving")) await blockProfile(db, connected, error.message, "");
            else await synchronize(db);
            const personalAlert = alertForVault("");
            if (personalAlert) throw new Error(personalAlert);
            error.status = 409;
            if (!personalAlert && error.message.includes("Sync before approving")) {
              const next = await readEncryptedRecord(db, [session.id, "p4", "watermark"]);
              const fresh = effect.read_records ? await listEncryptedRecords(db, [session.id, "items"]) : [];
              const grants = await readEncryptedRecord(db, [session.id, "grants"]);
              if (next && rows.length === fresh.length && rows.every(([key, data], i) =>
                key[2] === fresh[i][0][2] && encodeBase64(data) === encodeBase64(fresh[i][1])) &&
                encodeBase64(grants ?? new Uint8Array()) === encodeBase64(currentGrants ?? new Uint8Array()))
                return profile4("decide", { ...args, now: now(), binding: session.binding,
                  watermark: encodeBase64(next), lease: offer }, useService);
            }
          }
          throw error;
        });
        if (!decision.won) throw Object.assign(new Error("Already decided"), { status: 409 });
        leased = decision.leased;
      },
      onWin: async () => {
        won = true;
        if (leased) {
          grantWrite.value = lease.grants;
          outbox.push(...leaseOutboxWrites(session.id, lease.ops));
        }
        const writes = grantWrite ? [{ key: grantWrite.key, value: grantWrite.value }, ...outbox] : [];
        if (auditWrite) writes.push(auditWrite);
        if (writes.length) await commitEncryptedRecords(db, writes);
        if (grantWrite) publishState(await manageAuthorizations(db, { kind: "grant-list" }));
        if (leased) {
          leasePublished = await publishLease(db, lease, proof);
        }
      },
    }).catch(async error => {
      const definiteRejection = error?.status === 400 || error?.status === 401 || error?.status === 403 ||
        error?.status === 404 || error?.status === 409 || error?.status === 410 ||
        error?.status === 411 || error?.status === 413;
      if (!won && auditWrite && !definiteRejection) await commitEncryptedRecords(db, [auditWrite]);
      throw error;
    });
    if (!outcome.won) {
      throw new Error("Remote approval was already answered");
    }
  } finally {
    lease?.random.fill(0);
    // Flush queued lease changes only when this device won the CAS.
    if (won && (outbox.length || (leased && !leasePublished))) await flushLeaseOutbox(db);
  }
}

async function openedVaultState(db, state) {
  if (!state.unlocked) return state;
  return { ...state, items: await listItems(db), ...(await manageAuthorizations(db, { kind: "grant-list" })) };
}

async function openVault(db, command, readActive) {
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
    case "read-local": {
      const bootstrap = await readEncryptedRecord(db, [plan.id, "bootstrap"]);
      if (!bootstrap) throw new Error("The vault bootstrap is missing");
      vault = await unlockBootstrap(bootstrap, command.password, plan.id, plan.cloud);
      break;
    }
    default: throw new Error("Invalid bootstrap host effect");
  }
  if (plan.persist) {
    const catalog = await planCatalog(db, "install", { id: vault.id, name: command.name });
    await setActive(db, vault, false, catalog);
  } else {
    const catalog = await planCatalog(db, "read");
    sessionEffect("preferences", catalog.settings);
    await replaceSession(plan.cloud, vault.id);
  }
  const phrase = plan.register ? await loginProfile(db, vault.id, command) : "";
  if (plan.synchronize || plan.register) await synchronize(db);
  const state = await openedVaultState(db, await status(db));
  return plan.register ? { ...state, phrase } : state;
}

async function handle(command, onProgress) {
  await cryptoModule;
  const db = await database;
  await ensureSelectedSession(db);
  if (command.kind === "confirm-backup") {
    const active = currentSession();
    if (active?.id) {
      await commitEncryptedRecords(db, [{ key: [active.id, "p4", "backup"], value: null }]);
    }
    if (connected) connected.phrase = "";
    return { ...(await openedVaultState(db, await status(db))), phrase: "" };
  }
  if (command.kind === "ack-security") {
    const transport = currentTransport();
    const targetOrg = resolveAlertTargetOrg(transport, command.vault_id);
    const currentAlert = alertForVault(targetOrg);
    if (!transport || !currentAlert) throw new Error("No active security alert");
    const target = scopedTransport(transport, targetOrg);
    target.alert = currentAlert;
    await acknowledgeSuccession(db, target);
    setAlertForVault(targetOrg, "");
    if (activeOrgVaultId(transport) === targetOrg) {
      publish({ event: "security-alert", detail: "" });
    }
    await synchronize(db);
    return openedVaultState(db, await status(db));
  }
  if (command.kind === "trust-member") {
    const transport = currentTransport();
    const targetOrg = resolveAlertTargetOrg(transport, command.vault_id);
    const currentAlert = alertForVault(targetOrg);
    if (!transport || !currentAlert) throw new Error("No active security alert");
    const target = scopedTransport(transport, targetOrg);
    target.alert = currentAlert;
    await trustMemberIdentity(db, target, command.id, useService);
    setAlertForVault(targetOrg, "");
    if (activeOrgVaultId(transport) === targetOrg) {
      publish({ event: "security-alert", detail: "" });
    }
    await synchronize(db);
    return openedVaultState(db, await status(db));
  }
  if (command.kind === "recheck-alert") {
    const transport = currentTransport();
    const targetOrg = resolveAlertTargetOrg(transport, command.vault_id);
    const currentAlert = alertForVault(targetOrg);
    if (!transport || !currentAlert) throw new Error("No active security alert");
    const target = scopedTransport(transport, targetOrg);
    target.alert = currentAlert;
    const isViewingTarget = activeOrgVaultId(transport) === targetOrg;
    try {
      await recheckSecurityAlert(db, target, useService, targetOrg ? async () => [] : items => forgetItemLeases(db, items));
      setAlertForVault(targetOrg, "");
      if (isViewingTarget) {
        sessionEffect("sync_result", { error: "" });
        publish({ event: "security-alert", detail: "" });
        publish({ event: "sync-status", status: "SYNCED" });
      }
    } catch (error) {
      if (/rollback_detected|pinned_key_mismatch|SuccessionDetected|invalid_transition/.test(error.message)) {
        if (target.alert) {
          setAlertForVault(targetOrg, target.alert);
          if (isViewingTarget) publish({ event: "security-alert", detail: target.alert });
        } else {
          await blockProfile(db, transport, error.message, targetOrg);
        }
      }
      if (isViewingTarget) {
        sessionEffect("sync_result", { error: error.message });
        publish({ event: "sync-status", status: "OFFLINE", detail: error.message });
      }
    }
    return { ...(await openedVaultState(db, await status(db))), items: await listItems(db) };
  }
  const effect = await useService("vault_command_effect", { kind: command.kind });
  const activeSession = currentSession();
  const activeOrg = activeSession ? activeOrgVaultId(activeSession) : "";
  if (connected) {
    const scopedAlert = (effect === "write" || effect === "erase") ? alertForVault(activeOrg)
      : (command.kind === "grant-expire" || ["import-apply", "respond", "agent-code"].includes(effect)) ? alertForVault("") : "";
    if (scopedAlert) throw new Error(scopedAlert);
  }
  switch (effect) {
    case "touch":
      await idleEffect({ kind: "touch" });
      return { ignored: true };
    case "load": {
      const catalog = await planCatalog(db, "read");
      sessionEffect("load", { ...command, ...catalog.settings });
      return openedVaultState(db, await status(db));
    }
    case "preferences":
    case "rename":
    case "switch":
    case "remove": {
      if (effect === "switch") {
        const session = currentSession();
        if (session) {
          if (command.id === session.id) {
            selectedOrgVaultId = "";
            syncLegacyAlertField();
            return openedVaultState(db, await status(db));
          }
          if (connected?.id === session.id && connected.orgVaults?.some(row => row.vault_id === command.id)) {
            selectedOrgVaultId = command.id;
            syncLegacyAlertField();
            return openedVaultState(db, await status(db));
          }
        }
      }
      if ((effect === "rename" || effect === "remove") && selectedOrgVaultId) {
        throw new Error("团队共享库不支持在此重命名或删除");
      }
      const plan = await planCatalog(db, effect, {
        id: command.id, name: command.name, confirmation: command.confirmation, preferences: command.preferences,
      });
      const removedKeys = plan.removed ? await listEncryptedKeys(db, [plan.removed]) : [];
      await commitEncryptedRecords(db, [...catalogWrites(plan), ...removedKeys.map(key => ({ key, value: null }))]);
      sessionEffect("preferences", plan.settings);
      if (effect === "switch" || plan.removed) {
        wasmExports.lock_vault();
        await replaceSession();
      } else if (effect === "preferences") {
        await idleEffect({ kind: "touch" });
      }
      return status(db);
    }
    case "open":
      return openVault(db, command, false);
    case "open-saved":
      return openVault(db, command, true);
    case "register": {
      const phrase = await loginProfile(db, currentSession().id, command);
      await synchronize(db);
      return { ...await openedVaultState(db, await status(db)), phrase };
    }
    case "sign-out": {
      const { binding, id } = currentTransport();
      for (const pending of await approvalInbox("clear")) finishApproval(pending);
      await commitEncryptedRecords(db, [{ key: [id, "cloud"], value: null }, { key: [id, "p4", "binding"], value: null }]);
      connected = null;
      selectedOrgVaultId = "";
      clearAllAlerts();
      sessionEffect("offline");
      void profile4("logout", { binding }, useService).catch(() => {});
      await notificationEffect({ kind: "disable" });
      return openedVaultState(db, await status(db));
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
    case "export":
      return exportAttachment(db, command);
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
    case "import-preview":
      return previewImport(db, command);
    case "import-apply":
      return runImport(db, command.owner, onProgress);
    case "import-discard":
      await useService("vault_one_password_import", { kind: "discard", owner: command.owner });
      return { import_status: { kind: "choose" } };
    case "agent-code": {
      const { id, bearer } = currentSession();
      try {
        const res = await profile4("pair", { public_keys: command.id, binding: currentSession().binding, now: now() }, useService);
        return { agent_code: res };
      } catch (error) {
        return { agent_code: { error: error.message } };
      }
    }
    case "sync":
      break;
    default:
      throw new Error("Invalid browser vault host effect");
  }
  await synchronize(db);
  return { ...(await status(db)), items: await listItems(db) };
}

// One serialized vault session serves every port. Replies, decrypted field
// values and downloads return only to the port that requested them.
let pending = Promise.resolve();
let nextPort = 0;
self.onconnect = ({ ports: [port] }) => {
  const owner = ++nextPort;
  owners.set(port, owner);
  ports.touch(port);
  port.onmessage = ({ data }) => {
    if (data.disconnect) return ports.disconnect(port);
    const presence = ports.touch(port);
    if (presence === "closed") return;
    owners.set(port, owner);
    if (data.pong) return;
    pending = pending.then(async () => {
      try {
        const result = await withStorageLock(() => handle({ ...data, owner }, event => ports.send(port, event)));
        await notificationEffect({ kind: "refresh" });
        if (ports.size > 1 && data.kind !== "load" && (Object.hasOwn(result, "unlocked") || Array.isArray(result.items))) {
          const db = await database;
          const state = Object.hasOwn(result, "unlocked") ? result : await status(db);
          const items = result.items ?? (state.unlocked ? await listItems(db) : []);
          const { id, unlocked, cloud, syncError, vaults, settings, remote, server, securityAlert, securityAlertVaultId } = state;
          publishState({ id, unlocked, cloud, syncError, vaults, settings, remote, server, securityAlert, securityAlertVaultId, items, authorizations: state.authorizations }, port);
        }
        ports.send(port, { request: data.request, result });
        if (data.kind === "load" && presence !== "rejoined") {
          for (const event of await approvalInbox("prompts")) ports.send(port, event);
        }
      } catch (error) {
        wasmExports?.discard_staged_vault();
        if (data.kind === "import-preview" || data.kind === "import-apply") {
          ports.send(port, { request: data.request, result: { import_status: { kind: "error", message: error.message } } });
        } else {
          ports.send(port, { request: data.request, error: error.message });
        }
      }
    });
  };
};
