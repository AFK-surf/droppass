# droppass design

Droppass is a local-first credential vault with explicit per-agent approval. The desktop and browser can operate locally and can opt into sync and remote approval. The server never receives vault plaintext or client decryption keys. This rewrite starts a new format.

## Packages and hosts

| Path | Responsibility |
| --- | --- |
| `packages/core` | Shared Pion data model, versioned codecs, authorization scopes, vault bootstrap and wrappers around official cryptography packages. |
| `packages/vault_service` | Shared Pion session lifecycle, approval decisions and pending inbox, notification decoding, synchronization scheduling and replay. |
| `apps/cli` | Native Pion binary, agent key storage, CLI output and IPC or relay transport. |
| `apps/vault` | Shared Invar views and native host, including the SQLite adapter. |
| `apps/web` | Wasm32 UI entry and Worker with browser storage and transport adapters. |
| `server` | Gleam/OTP application compiled to a native executable with beamc. Owns the S3 transaction boundary and the WebSocket relay. |

Authorization and lifecycle take state, user events and the current time as inputs, and return state and effects. Their state transitions are pure Pion and designed for later `#verify` extraction. Randomness, storage and host I/O enter through adapters. Desktop I/O runs on a worker. Browser I/O is asynchronous and expensive cryptography runs off the UI thread. UI code builds from the old React components and CSS with browser captures as reference. Theme, geometry, typography, text and interaction are ported together. Preserve the desktop and compact layouts, and produce old/new `invar diff --sbs` for each visible PR.

## Vault and storage format

`SecretEntry` has an opaque item ID, name, URL, auth method, tags, favorite, creation/update/expiry/deletion metadata and ordered fields. A field has a stable key, label, type and either an inline nonsensitive value or a blob reference. Sensitive values, including attachments, live in separately encrypted blobs. Metadata and list output exclude blob contents. Local item edits commit metadata, referenced blobs and queued sync mutations in one transaction. Soft deletion is reversible. Permanent deletion writes a tombstone and prevents further writes to that item ID. Re-creating an item uses a fresh ID.

The desktop stores encrypted records in SQLite. The browser stores the same envelopes and journal in IndexedDB. A vault has a bootstrap record with a random salt, explicit KDF parameters and an encrypted verification record. Unlock verifies the supplied password locally. Lock clears keys and decrypted state and invalidates in-flight approval prompts. On macOS, Touch ID unlock uses OS-protected material gated by user presence. Auto-lock follows the configured idle policy. The renderer receives only what its current view needs.

The browser entry mounts the shared Invar view with browser capabilities. A dedicated Worker instantiates the same Pion core for key derivation, record encryption, and approval signing. Vault keys stay in the Worker's Wasm instance until lock. A generated or unlocked candidate becomes the active session only after the required storage and registration steps succeed. IndexedDB stores encrypted value records with public bootstrap, cursor, and journal routing information. The same WebSocket protocol used by desktop notifies the Worker about new heads and pending approval IDs. Both hosts decode notices and decide sync and replay ordering in the shared Pion service. A compacted snapshot applies its tombstones and records first, then replays local outbox mutations, then applies the trailing server log. The Worker verifies, opens, and signs approval packets, while the view receives the description and requested item identity needed for the decision. The browser applies the shared grant-scope policy and keeps encrypted local authorization records using the desktop codec. The same method catalog controls alternate selection in both clients. The browser's Agents view can update grant expiry and revoke individual or agent-wide access.

Gleam serves the browser shell and a fixed set of build assets from the configured web root. It sends a same-origin CSP that allows Wasm compilation. The browser uses the HTTP authorization header for vault API requests and the shared first-frame authentication protocol for WebSocket notifications.

## Cryptography and protocol

Reuse the official Pion packages for Argon2id, HKDF, AES-GCM, X25519, ML-KEM-768 and ML-DSA-87. Argon2id derives the vault root from the master password, then HKDF derives independent metadata, blob and sync keys with domain-separated labels. Metadata and blobs use AES-256-GCM with fresh nonces from the host RNG. Authenticate format, vault ID, record kind and record identity as associated data. Version the envelope and fail closed on an unknown suite or invalid tag. Derive the sync authentication material only from the sync branch. KDF settings are versioned and measured on native and browser hosts before the storage format is finalized.

The CLI owns a persistent ML-DSA-87 identity; approving devices store public keys. The first registration requires user approval. Each authorization request signs a domain-separated, canonical encoding of the operation and context including the vault, request/session identity, scope, item/field selection and any remote recipient key material. Bind replies to the exact request and reject replay or a changed transcript. Agent labels and caller details are display information. The signing key is the identity. New identity enrollment and revocation are explicit. Security- and storage-sensitive codecs must specify byte-level encodings and vectors in their implementing PRs.

Desktop IPC starts with a handshake, then request-specific `*_pending` and `*_result` messages. Use a per-user Unix socket on macOS, Linux and Windows. Windows creates a protected, inheritable ACL granting access only to the current user, validates the owner and ACL of the data directory, lock, identity and socket, and checks both AF_UNIX peers against the current user's Windows SID. Winsock supplies the connected peer's PID. The IPC transport, CLI-to-vault approval and SQLite grant path run on the manual Windows Server 2022 runner. The binary preserves the old CLI commands `connect`, `status`, `list`, `search`, `get`, `add`, and `version`, and preserves structured success and error output. An approval may change the selected item. Return the effective item, never fetch by the original item ID after approval.

Reuse requires the same agent and an unexpired grant with coverage for the operation. `metadata_list` covers vault-wide metadata and therefore covers a single-item metadata get. Item-level `metadata` grants let list and search return only the granted items when a vault-wide grant is absent. Blob reads require an exact `(secretId, fieldKeys)` grant. Metadata grants never authorize blob access. This follows the old desktop and web implementations of `getRelevantRecords`. The old RFC §7.3 describes distinct list and get reuse rules. On a match, update last-used and extend validity as configured. A selection is always `selectedSecretIds[]`. One approval can persist a grant for each valid selected item. Single-item get uses the first approved item. Blob reads re-check the effective item's selected field keys. Reject an empty or invalid selection. A zero-duration setting is the old “Never” expiry choice and remains revocable.

### Remote approval threat model

The requesting CLI generates an ephemeral X25519 plus ML-KEM-768 key pair using the official Pion hybrid KEM. Its persistent ML-DSA-87 agent identity signs a deterministic CBOR transcript with the vault ID, unique request ID, expiry, device name, both recipient keys, and the encoded local operation and scope. Domain separation prevents a local socket signature from being accepted as a remote request.

The vault generates an independent ML-DSA-87 seed at creation. The vault ID is the lowercase hex encoding of the first 16 bytes of SHA-256 of its public key. The seed is stored in the encrypted bootstrap verifier record, so synchronized devices obtain the same signing key on unlock. Password changes can re-encrypt the seed without changing the vault ID. Bootstrap profile 3 authenticates the full seed with AES-GCM and verifies the derived ID before using it. A domain-separated HKDF expands the vault seed into the ML-KEM and X25519 recipient key seeds. The bootstrap publishes a three-field deterministic CBOR descriptor with the vault signing public key, the hybrid encryption key share, and the vault's signature over that share. The CLI verifies the signing-key hash against the configured vault ID, then verifies the signature before encrypting the signed packet to that share. The request AEAD authenticates the vault ID, request ID, and expiry. The desktop decrypts before validating the agent's signature.

The approving vault signs the exact request transcript and its signature together with the responder key share, nonce, and ciphertext. The CLI checks the public-key hash against the vault ID it already holds, then verifies the signature and opens the hybrid encryption with the original request as associated data. A compromised relay can observe vault and request identifiers, expiry, ciphertext length, and collection traffic. It cannot read request or reply plaintext, substitute an authenticated key, forge a request under an existing agent key, or forge a vault reply. It can interrupt delivery and submit requests as a new, unapproved identity. Vault bearer authentication also limits which clients can publish replies to an honest relay.

Requests expire and responses can be collected once. Result collection uses one HTTP request held open until Redis publishes the committed reply or the request expires. The server reads the state again after subscribing to cover a concurrent reply. The CLI reconnects after a transport interruption without submitting the signed request again. A relay outage or loss of Redis request state ends the affected exchange. Approval and reuse continue to use the existing agent identity and encrypted vault grant records.


### Local approval slice

Each local socket frame is an unsigned four-octet big-endian payload length followed by a deterministic CBOR document. The document is a two-element array with the message name and an array of arguments.

| Message | Arguments |
| --- | --- |
| `handshake` | ML-DSA-87 public key bytes |
| `handshake_ack` | Fresh random challenge bytes |
| `request` | Canonical request bytes, ML-DSA-87 signature bytes |
| `get_secret_pending`, `get_secret_blobs_pending` | Empty argument array |
| `*_result` | `"ok"` and typed value, or `"error"` and error message |

The signed transcript is the deterministic CBOR array `[challenge, request_bytes]` under ML-DSA context `droppass/local-request/v1`. Request bytes encode `[version, agent_name, agent_description, reason, operation]`. Each accepted connection runs in its own task and accepts one signed operation. Pending approvals have request-specific decision channels and wakeup pipes. The desktop presents approval windows in arrival order while other connections continue processing. A metadata result carries the selected item and blob references. A field result carries key/value pairs from the selected item. The CLI opens a second signed connection when metadata resolution is needed before asking for a field. A disconnected peer cancels its pending approval through socket readiness and cannot block a subsequent request. Explicit window close denies the request. A vault lock clears grants from memory and invalidates approvals already displayed.

The primary SQLite table keys opaque values by collection and record ID. Bootstrap is the CBOR tuple `[profile, vault_id, salt, [memory_kib, passes, lanes, output_bytes], password_check]`. Profile 1 specifies Argon2id v0x13 and a 32-byte root key. New vaults persist the defaults of 65,536 KiB, 3 passes, 4 lanes and 32 output bytes. Unlock derives keys from the stored parameters. Each encrypted record contains nonce and ciphertext/tag. AEAD associated data is the deterministic CBOR tuple of format version, vault ID, purpose, item ID and field/blob identity. Password item metadata and its separate sensitive blob commit together. Each vault keeps grants in a device-local SQLite record encrypted with `RecordKind::Grant`. Each grant stores its agent fingerprint, exact scope, expiry and last-used time as Unix seconds. Unlock restores reusable grants, and cached requests update their deadlines only after the encrypted write succeeds. The provider follow-up moves multi-selection eligibility into the auth-method catalog.

### Desktop vaults and device-local state

The desktop keeps a private atomic CBOR catalog of vault IDs, display names and the active selection. Each vault has its own SQLite database. A root database created by the local approval slice is recognized in place. Creating a vault writes the encrypted bootstrap before publishing it in the catalog. Switching clears keys and advances the session epoch before the new vault can be unlocked. Removing a vault requires its ID and removes the local database. Catalog startup reconciles a missing database after a deletion interrupted before the catalog write.

Item metadata now includes its URL, tags, favorite and Trash state. Inline fields are inside the metadata envelope. Sensitive fields and attachments have independent encrypted blobs. Field edits and permanent deletion update entries and the affected blobs in one SQLite transaction. Local CLI requests exclude trashed entries. The desktop activity timeline reads encrypted device-local activity records on demand. Creation and edits write activity with the changed metadata. Successful CLI reads commit activity with the authorization record before returning the requested data. Activity records bind the vault, item ID and event ID as associated data. Permanent deletion removes that item's activity.

Settings are stored with atomic replacement. Auto-lock uses a monotonic deadline and one wait that is interrupted when the active vault or idle policy changes. When auto-lock fires, the desktop clears decrypted state and invalidates pending approvals. On macOS the Keychain caches the three derived keys under the current Touch ID enrollment. The protected read happens off the render thread and the worker verifies the decrypted bootstrap before unlocking. The cloud Connect Vault action is part of the synchronization slice.

The desktop uses an Invar confirmation for permanent deletion. The web implementation uses its browser confirmation in the web slice.

Touch ID hardware acceptance awaits a Mac with an enrolled sensor or paired Touch ID accessory. The current Mac Studio reports `LAErrorBiometryNotPaired`. The unavailable path keeps the password unlock action and hides the biometric action.

The macOS packaging slice must sign the app with the `keychain-access-groups` entitlement required by `kSecUseDataProtectionKeychain` and verify it can save and retrieve a biometric-gated vault key. An unsigned development build can return `errSecMissingEntitlement`.

## Cloud sync

Only S3/R2 holds durable service state. Each vault's objects have their own prefix:

| Relative key | State |
| --- | --- |
| `head` | Committed sequence, current snapshot pointer, tombstones, per-item winning revisions, and synchronization authentication metadata. |
| `log/<sequence>` | Immutable append candidate with operation ID, predecessor reference, and opaque encrypted mutations with the routing data needed for conflict resolution. |
| `snapshot/<id>` | Immutable snapshot of encrypted metadata, blob references and tombstones, with its covered sequence. |
| `blob/<item ID>/<SHA-256 of ciphertext>` | Immutable ciphertext blob streamed separately. Scope the digest to its item. |

Reads capture one head and stream only its committed prefix; a candidate object beyond that head is invisible. The writer reads the head and uploads the next sequence with `If-None-Match: *`. Advancing the head with `If-Match` is the sole publication point. Since sequences have fixed object keys, a crash after upload could otherwise wedge that vault forever. On a collision, read the stored candidate, verify its link to the currently committed logical predecessor and run the same deterministic transition to help publish it. Then re-read and retry the caller's operation against the new head. Validate all preconditions before reserving a sequence. Preserve a stable operation identifier across ambiguous retries. A head CAS failure always triggers a re-read and never overwrites another writer's head.

Compare changes by client timestamp, breaking equal timestamps with a documented stable operation identity. Resolve permanent deletions before last-write-wins comparison. A permanent tombstone rejects both later metadata and later blob writes for that item ID. The head carries routing/version and tombstone information. The service sees that operational metadata and ciphertext sizes, while item names, field data and secret contents stay encrypted.

A compaction reads the committed head, builds a snapshot from winning encrypted metadata and blob references, writes the snapshot object and publishes its pointer with the same head CAS. It leaves the logical sequence and tombstones intact. The head records the encoded size of the snapshot and the sum of encoded segments published after it. The service schedules a checkpoint when the latter exceeds the former and publishes an automatic checkpoint only when it reduces replay bytes. Concurrent writers can temporarily advance the condition before a successful checkpoint. A pull supplies one snapshot or committed log segment. The desktop validates and installs that unit in one SQLite transaction with the new cursor. Durable history reclamation must account for pulls that have already read the old head.

A blob upload streams from the authenticated HTTP body to its conditional S3 PUT. The service hashes the stream and releases the final buffer to S3 only when the complete inbound digest matches the key. The client's download streams to a private temporary ciphertext file, verifies its digest incrementally, and imports it with SQLite's incremental blob API in the cursor transaction. An append verifies each referenced object exists before reserving its log key. A permanent deletion first commits the tombstone, then deletes every blob object in the deleted item's prefix. Compaction retries cleanup for tombstoned items. An upload that finishes concurrently rechecks the committed tombstone and deletes its object if the item was deleted. Ciphertext uploaded before a lost append can remain orphaned while its item has no tombstone. There is no time-based orphan reclamation.

Use a dedicated unversioned S3 bucket or an R2 bucket without retention that would preserve deleted objects. A versioned S3 bucket can retain previous versions after ordinary object deletion, so it cannot provide the required physical blob erasure through this delete path. [AWS DeleteObject semantics](https://docs.aws.amazon.com/AmazonS3/latest/API/API_DeleteObject.html) · [R2 conditional operations](https://developers.cloudflare.com/r2/api/s3/api/#object-level-operations)

HTTP handles authenticated push, pull and bootstrap. WebSocket events announce new heads and remote approval requests/results. Both clients upgrade `GET /v1/vaults/<vault ID>/events` without a bearer header. The first application frame is a WebSocket text message containing only the standard Base64 encoding of the 32-byte vault bearer. The service waits up to the existing 15-second handshake deadline for that frame and verifies the bearer before subscribing or sending a head or any other notification. A missing, malformed, or incorrect bearer closes the connection without an application response. A successful connection starts with the current head after subscription. A sync client reconnects and reconciles from its committed cursor. Pub/Sub is a wake-up channel and cannot commit changes. If Redis loses the subscription, the service closes the affected sockets so the clients reconcile after reconnecting. The desktop serializes SQLite changes with other vault operations and performs network requests outside the session lock. Redis stores only expiring request coordination and notifications. With no Redis URL, a single service instance uses one OTP process for subscriptions and expiring remote approval state. If that process exits, the service stops and clients reconnect to a fresh instance. Deployments with multiple instances require Redis for shared coordination.
The S3 signing, HTTP transport, and Redis RESP code is derived from Open Loop. When Open Loop publishes those transports as a reusable Gleam package, replace the vendored copies with a pinned dependency so both applications receive upstream fixes.


## Farview distribution

Droppass opens a separate Farview capture window for each user-initiated provider flow. Farview is built from source revision `c94256ae3aec56d7853f1c5d070b1e87c66f9471` with its own Pion and Invar toolchain. Keep its private runtime libraries and license notices together under the desktop installer’s Farview directory. Resolve the helper relative to the installed application and give it a fresh, private temporary profile. Close the process and remove the profile on completion, cancellation, or failure.

Droppass binds a loopback result listener before launch and writes a fresh random token to each child’s private stdin. Farview requires the token before sending page frames, and the host disables its agent and frame listeners in this mode. Droppass accepts one authenticated terminal message per launch, closes the channel, and invalidates the token. Save returns Playwright storageState. Closing the window cancels the capture and returns no state. Droppass stages the response for the active flow in memory. The user confirms Save in Droppass before the vault encrypts and stores the blob. Cancel, lock, and vault switch discard the staged result and wake the process cleanup path. Stored previews contain counts and domains only. Storage state does not travel over the sync or approval relay in plaintext.

Farview's release workflow packages a headless host for macOS arm64 and Linux x64, and its Windows x64 desktop archive includes the host and `libnode.dll`. Droppass needs both `pion-host` and `pion-app` from the same pinned source tree. Build `pion/cmd/host` and `pion/cmd/app` with the Pion and Invar revisions in Farview's `tools/deps.env`. Use the upstream release recipes to stage the V8 and curl-impersonate dependencies and notices, fix relative loader paths, and sign the macOS binaries with the desktop app.

The unstripped development build on macOS arm64 measured 18.51 MB for the host, 18.06 MB for the window and 68.07 MB for libnode before other libraries and compression. The macOS capture flow has native coverage. Linux has an upstream host package and Windows has an upstream desktop bundle. Droppass still needs packaged helper startup and cleanup verification on both platforms in the packaging slice.

Provider credential verification runs in the desktop worker against the selected provider’s fixed HTTPS endpoints. The worker opens the current credential locally, scopes requests to that provider, and delivers display data to the view. Codex uses PKCE S256 with a one-shot loopback callback and stores tokens encrypted. Refresh checks the vault epoch and refresh token again before applying updates, preserving other fields and any rotated token if the usage endpoint is unavailable.

## PR sequence

1. Repository foundation, CI, design, constants register and baseline images.
2. Local vertical slice: create/unlock vault, create an item and retrieve its approved field via native CLI, IPC and Invar approval. Verify exact-scope reuse and denial.
3. Desktop vault UI, CRUD, tags, favorites, search, trash, Agents, settings, Touch ID, auto-lock and local multi-vault creation and switching, and the Connect Vault interface. Capture parity by state.
4. Two-device encrypted synchronization with S3/R2: conflict resolution, tombstones, snapshots, connecting to an existing cloud vault and reconnect.
5. Remote auth: enrolled CLI, hybrid relay and approval across devices, including disconnect and replay behavior.
6. Provider/auth-method flows and isolated Farview login, using the provider catalog and matching old views. Keep browser state scoped to the user-initiated provider flow.
7. Independently usable Wasm32 web vault and remote approval, sharing Invar UI and Pion core.
8. 1Password import with attachment, duplicate and archived-item semantics and remaining documented workflows.
9. Desktop/CLI packages, Gleam/beamc deployable service, website and rewritten `skills/droppass`.

Each feature PR includes its shortest useful end-to-end check. Iterate with affected tests and run the whole current suite once before push. CI runs one job with a three-minute hard deadline. Prefer reuse and cache inputs over adding jobs. Review the necessary tests for each decision: envelope round-trip and tamper rejection, authorization scope and selection, sync CAS and tombstones, relay binding and expiry.

## Constants

A constant or limit must have a concrete reason to exist. Start by asking whether removing it preserves correct behavior. Review legacy limits independently, including rate limiting. Avoid default item limits, field-size restrictions, arbitrary retry caps and quotas. Record each retained hardcoded constant or limit in [CONSTANTS.md](CONSTANTS.md) with value, file and line, necessity, why that value, and source. List them in the introducing or modifying PR description. Protocol sizes and choices are reviewed there along with user-visible defaults and operational timeouts.
