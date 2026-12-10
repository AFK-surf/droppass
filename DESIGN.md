# droppass design

Droppass is a local-first credential vault with explicit per-agent approval. The desktop and browser can operate locally and can opt into sync and remote approval. The server never receives vault plaintext or client decryption keys. This rewrite starts a new format.

## Packages and hosts

| Path | Responsibility |
| --- | --- |
| `packages/core` | Shared Pion data model, versioned codecs, authorization transitions, vault lifecycle and wrappers around official cryptography packages. |
| `apps/cli` | Native Pion binary, agent key storage, CLI output and IPC or relay transport. |
| `apps/vault` | Shared Invar views and feature controllers, macOS/Windows/Linux hosts, and a Wasm32 browser host. |
| `server` | Gleam/OTP application compiled to a native executable with beamc. Owns the S3 transaction boundary and the WebSocket relay. |

Authorization and lifecycle take state, user events and the current time as inputs, and return state and effects. Their state transitions are pure Pion and designed for later `#verify` extraction. Randomness, storage and host I/O enter through adapters. Desktop I/O runs on a worker. Browser I/O is asynchronous and expensive cryptography runs off the UI thread. UI code builds from the old React components and CSS with browser captures as reference. Theme, geometry, typography, text and interaction are ported together. Preserve the desktop and compact layouts, and produce old/new `invar diff --sbs` for each visible PR.

## Vault and storage format

`SecretEntry` has an opaque item ID, name, URL, auth method, tags, favorite, creation/update/expiry/deletion metadata and ordered fields. A field has a stable key, label, type and either an inline nonsensitive value or a blob reference. Sensitive values, including attachments, live in separately encrypted blobs. Metadata and list output exclude blob contents. Local item edits commit metadata, referenced blobs and queued sync mutations in one transaction. Soft deletion is reversible. Permanent deletion writes a tombstone and prevents further writes to that item ID. Re-creating an item uses a fresh ID.

The desktop stores encrypted records in SQLite. The browser stores the same envelopes and journal in IndexedDB. A vault has a bootstrap record with a random salt, explicit KDF parameters and an encrypted verification record. Unlock verifies the supplied password locally. Lock clears keys and decrypted state and ends reusable approvals as specified by the old behavior. On macOS, Touch ID unlock uses OS-protected material gated by user presence. Auto-lock follows the configured idle policy. The renderer receives only what its current view needs.

## Cryptography and protocol

Reuse the official Pion packages for Argon2id, HKDF, AES-GCM, X25519, ML-KEM-768 and ML-DSA-87. Argon2id derives the vault root from the master password, then HKDF derives independent metadata, blob and sync keys with domain-separated labels. Metadata and blobs use AES-256-GCM with fresh nonces from the host RNG. Authenticate format, vault ID, record kind and record identity as associated data. Version the envelope and fail closed on an unknown suite or invalid tag. Derive the sync authentication material only from the sync branch. KDF settings are versioned and measured on native and browser hosts before the storage format is finalized.

The CLI owns a persistent ML-DSA-87 identity; approving devices store public keys. The first registration requires user approval. Each authorization request signs a domain-separated, canonical encoding of the operation and context including the vault, request/session identity, scope, item/field selection and any remote recipient key material. Bind replies to the exact request and reject replay or a changed transcript. Agent labels and caller details are display information. The signing key is the identity. New identity enrollment and revocation are explicit. Security- and storage-sensitive codecs must specify byte-level encodings and vectors in their implementing PRs.

Desktop IPC starts with a handshake, then request-specific `*_pending` and `*_result` messages. Use a per-user Unix socket on macOS and Linux. Validate the Windows host's AF_UNIX permissions and peer identity before committing to a Windows transport. The binary preserves the old CLI commands `connect`, `status`, `list`, `search`, `get`, `add`, and `version`, and preserves structured success and error output. An approval may change the selected item. Return the effective item, never fetch by the original item ID after approval.

Reuse requires the same agent and an unexpired grant with coverage for the operation. `metadata_list` covers vault-wide metadata and therefore covers a single-item metadata get. Item-level `metadata` grants let list and search return only the granted items when a vault-wide grant is absent. Blob reads require an exact `(secretId, fieldKeys)` grant. Metadata grants never authorize blob access. This follows the old desktop and web implementations of `getRelevantRecords`. The old RFC §7.3 describes distinct list and get reuse rules. On a match, update last-used and extend validity as configured. A selection is always `selectedSecretIds[]`. One approval can persist a grant for each valid selected item. Single-item get uses the first approved item. Blob reads re-check the effective item's selected field keys. Reject an empty or invalid selection. A zero-duration setting is the old “Never” expiry choice and remains revocable.

Remote requests use an ephemeral X25519 and ML-KEM-768 key pair held by the requesting CLI. The approving device encapsulates using the two mechanisms and uses the hybrid combiner and HKDF to derive an AES-256-GCM response key bound to the signed request transcript. Authenticate the response against the requested scope and request ID. The remote PR specifies the reviewed combiner, wire representation, and enrollment trust model before freezing test vectors. Approvers receive WebSocket events and can deny or approve. Remote requests expire, and losing Redis can cause an affected request to terminate so the requester can initiate a new approval. A disconnected CLI cannot receive an expired approval.

## Cloud sync

Only S3/R2 holds durable service state. Each vault's objects have their own prefix:

| Relative key | State |
| --- | --- |
| `head` | Committed sequence, current snapshot pointer, tombstones, per-item winning revisions, and synchronization authentication metadata. |
| `log/<sequence>` | Immutable append candidate with operation ID, predecessor reference, and opaque encrypted mutations with the routing data needed for conflict resolution. |
| `snapshot/<id>` | Immutable ciphertext snapshot and its covered sequence. |

Reads capture one head and stream only its committed prefix; a candidate object beyond that head is invisible. The writer reads the head and uploads the next sequence with `If-None-Match: *`. Advancing the head with `If-Match` is the sole publication point. Since sequences have fixed object keys, a crash after upload could otherwise wedge that vault forever. On a collision, read the stored candidate, verify its link to the currently committed logical predecessor and run the same deterministic transition to help publish it. Then re-read and retry the caller's operation against the new head. Validate all preconditions before reserving a sequence. Preserve a stable operation identifier across ambiguous retries. A head CAS failure always triggers a re-read and never overwrites another writer's head.

Compare changes by client timestamp, breaking equal timestamps with a documented stable operation identity. Resolve permanent deletions before last-write-wins comparison. A permanent tombstone rejects both later metadata and later blob writes for that item ID. The head carries routing/version and tombstone information. The service sees that operational metadata and ciphertext sizes, while item names, field data and secret contents stay encrypted.

A compaction reads the committed head, builds a snapshot from already-encrypted winning records, writes the snapshot object and publishes its pointer with the same head CAS. It leaves the logical sequence and tombstones intact. Clients behind the snapshot install it and request the remaining committed entries. Durable history reclamation must account for pulls that have already read the old head. Verify append versus compaction, lost append response, competing writers and offline stale writes against the actual S3 conditional semantics. Reuse Open Loop's OTP SigV4, ETag CAS and RESP code after verifying beamc supports their runtime dependencies.

HTTP handles authenticated push, pull and bootstrap. WebSocket events announce new heads and remote approval requests/results. A sync client reconnects and reconciles from its committed cursor; Pub/Sub is a wake-up channel and cannot commit changes. Redis stores only expiring request coordination and notifications. Single-replica operation may use OTP process state for these ephemeral events.

## PR sequence

1. Repository foundation, CI, design, constants register and baseline images.
2. Local vertical slice: create/unlock vault, create an item and retrieve its approved field via native CLI, IPC and Invar approval. Verify exact-scope reuse and denial.
3. Desktop vault UI, CRUD, tags, favorites, search, trash, Agents, settings, Touch ID and auto-lock. Capture parity by state.
4. Two-device encrypted synchronization with S3/R2: conflict resolution, tombstones, snapshots and reconnect.
5. Remote auth: enrolled CLI, hybrid relay and approval across devices, including disconnect and replay behavior.
6. Provider/auth-method flows and isolated Farview login, using the provider catalog and matching old views. Keep browser state scoped to the user-initiated provider flow.
7. Independently usable Wasm32 web vault and remote approval, sharing Invar UI and Pion core.
8. 1Password import with attachment, duplicate and archived-item semantics and remaining documented workflows.
9. Desktop/CLI packages, Gleam/beamc deployable service, website and rewritten `skills/droppass`.

Each feature PR includes its shortest useful end-to-end check. Iterate with affected tests and run the whole current suite once before push. CI runs one job with a three-minute hard deadline. Prefer reuse and cache inputs over adding jobs. Review the necessary tests for each decision: envelope round-trip and tamper rejection, authorization scope and selection, sync CAS and tombstones, relay binding and expiry.

## Constants

A constant or limit must have a concrete reason to exist. Start by asking whether removing it preserves correct behavior. Review legacy limits independently, including rate limiting. Avoid default item limits, field-size restrictions, arbitrary retry caps and quotas. Record each retained hardcoded constant or limit in [CONSTANTS.md](CONSTANTS.md) with value, file and line, necessity, why that value, and source. List them in the introducing or modifying PR description. Protocol sizes and choices are reviewed there along with user-visible defaults and operational timeouts.
