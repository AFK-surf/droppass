# Droppass feature matrix

Legacy paths are relative to `droppass-old`. New paths refer to this
repository. A prior verification identifies its tested revision. A slice 8
entry identifies the commit containing the updated matrix. Pending rows require
direct evidence before sign-off.

## Vault lifecycle and settings

| Legacy entry | New entry | Runtime result | Commit |
| --- | --- | --- | --- |
| `web/src/components/VaultGate.tsx` — create a local vault | `apps/vault/src/view.pion` vault gate, native service and Web Worker | Native and Chromium local creation passed. Native candidate completed 20 rounds with the atomic open event | `199d3a0` baseline, slice 8 candidate |
| VaultGate — unlock with a master password, reject a wrong password | Shared gate, SQLite and IndexedDB adapters | Native open and lock/unlock fixture passed. Chromium accepts the correct password and rejects the wrong one | `199d3a0`, slice 8 candidate |
| VaultGate — create a synced vault | Shared gate, native sync worker and Web Worker | Native sync fixture and Chromium with MinIO passed | `199d3a0` |
| VaultGate — connect by ID and password | Shared gate and `packages/vault_service` setup plan | Second native device and independent Chromium context passed against MinIO | `199d3a0` |
| VaultAccessPanel — switch between local vaults | Shared vault manager, native catalog | Native fixture passed. Chromium Worker created two vaults, switched and unlocked the first | Slice 8 candidate |
| Settings — rename a vault | Shared vault manager, native catalog | Native fixture passed. Chromium Worker persisted a renamed second vault through lock and unlock | `199d3a0` native |
| Settings Danger Zone — remove a vault from this device | Shared Settings, native catalog | Native and Chromium Worker passed isolated second-vault removal with first-vault recovery. Browser rejected the wrong confirmation | `199d3a0` native |
| `electron/src/main/ipc-handlers.ts` — remote vault deletion | Sync service and Settings UI | Real MinIO passed interrupted cleanup, old-generation writer rejection, and re-registration. Two native vaults verified owner removal and an explicit peer sync error. Chromium used Settings to delete a vault, and an independent browser received the missing-vault sync error | Slice 8 candidate |
| `web/src/web-api/createWebApi.ts` — share unlock, lock and activity across same-origin tabs | SharedWorker and its single Pion Wasm session | Intentional security improvement with equivalent user-visible behavior. The old BroadcastChannel exposed raw keys; new ports receive shared state and their own command results. Chromium verified both tabs lock and unlock together, with a decrypted field reply visible only to the requesting tab | Slice 8 candidate |
| Sidebar — lock vault | Shared Sidebar and vault session | Native lock and re-unlock passed. Chromium verified locking and unlocking in one tab updates the other tab | `199d3a0` |
| Settings — persist appearance and theme | Shared Settings and native settings store | Native persistence and the Chromium Worker preference check passed | `199d3a0` native |
| Settings — approval expiry | Shared Settings and authorization policy | Native stored preferences and grants verified. Chromium Worker persisted configurable authorization expiry | Slice 8 candidate |
| Settings — idle lock | Shared idle policy and host timers | Native timer and Chromium Worker per-vault idle preference persistence passed | `199d3a0` policy |
| Setup Agent — open instructions and copy the setup command | Shared setup sheet | Native reference rendered; copy is exposed through the host clipboard | `199d3a0` |
| Settings — set the default sync server URL | Shared Settings, native preference storage and browser catalog | Chromium confirmed that the approved same-origin preference survives switching and unlocking a vault. The Worker rejects an external origin with an explicit error and leaves other saved preferences intact | Slice 8 candidate |
| Settings — enable sync for an existing local vault | Shared Settings and host-specific sync adapters | Chromium and MinIO verified that retired blobs are excluded when enabling sync | `199d3a0` |
| Browser — durable outbox across offline edits and snapshot replay | Shared sync planner and IndexedDB outbox | Previous real MinIO replay passed. Slice 8 verified against real MinIO that an offline edit retained its nonzero enqueue cursor after snapshot replay | Slice 8 candidate |
| Settings — sync now and connection state | Shared Settings and sync scheduler | Native dual-device and Chromium sync passed. Explicit control needs final verification | `199d3a0` |
| `electron/src/main/touch-id-service.ts` — save and unlock with Touch ID | Native macOS adapter and shared gate | Capability present, test hardware unpaired (LocalAuthentication -12). Password path passed. Web hides the control | `199d3a0` |
| `web/src/components/CopyableVaultId.tsx` — copy the Vault ID in Sidebar and Settings | Shared Sidebar and Settings | Chromium copied the full synthetic Vault ID and confirmed monospace IDs in both locations | `199d3a0` |

## Items and import

| Legacy entry | New entry | Runtime result | Commit |
| --- | --- | --- | --- |
| AddItemModal — create manual account and custom secret | Shared `editor_view.pion` and native/Web service | Native UI and Chromium write passed | `199d3a0` |
| AddItemModal and `web/src/auth-methods` — service and authentication method selection | Shared authentication catalog and editor | 31 authentication paths covered by native visual evidence. Web gates native-only methods; verify remaining settings actions | `199d3a0` |
| ItemDetail AuthMethodMenu — change/clear method and replace credentials | Shared editor and provider guide, native prepared credential and Web record adapters | Chromium changed to GitHub PAT, reopened and dismissed the guide, cleared the stored method, and downloaded the unrelated attachment with its original name and bytes. Native SQLite verified prepared credentials and preserved the unrelated attachment bytes | Slice 8 candidate |
| AddItemModal, VaultGate, Settings, Agents, Sidebar and editor — dismiss via Escape | Shared modal, editor and viewport key handlers | Chromium verified Escape in the existing-item method menu and credential guide. Other dialogs share the modal handler | Slice 8 candidate |
| ItemDetail — edit name, URL, tags and custom fields | Shared editor, SQLite and IndexedDB mutation adapters | Native UI and Chromium edit passed | `199d3a0` |
| ItemDetail FieldRow — reveal and copy sensitive fields | Shared field view with encrypted blob access | Native reveal and Chromium read verified, direct Web clipboard evidence pending | `199d3a0` |
| ItemDetail FieldRow — import and export attachment bytes | Shared field view, desktop file host, Web Worker | Native byte round trip and Chromium Worker export passed, including original name and binary contents | `199d3a0` native |
| ItemDetail AuditTimeline — activity and creation semantics | Shared record mutation activity and native/Web adapter | Native UI test asserts a fresh item records Created once. Chromium 1PUX detail displayed one Created event | `199d3a0` |
| ItemDetail AuthorizationRecordsSection — expire or revoke item grant | Shared authorization views and grant record effects | Native and browser grant-revocation fixtures passed. Expiry control needs final row-level proof | `199d3a0` |
| ItemList SearchBar — filter items by name | Shared item list | Shared UI filters item name, URL and tags. CLI search has its own end-to-end checks below | `199d3a0` UI |
| Sidebar — Favorites, tags and compact Collections | Shared Sidebar, ItemList and in-window sheet | Native fixtures passed. Chromium width/theme references provided in PR 7 | `199d3a0` |
| Sidebar and ItemDetail — move to Trash, restore, permanently delete | Shared item mutation and Trash views | Native lifecycle and browser Worker record deletion passed. Real Chromium confirm was dismissed and then accepted. [Transcript](evidence/web-delete-confirmation.json) | `199d3a0` |
| Sidebar — Trash badge and navigation placement | Shared Sidebar | Chromium with one trashed item shows the badge. Wide navigation now uses the legacy 2 px row gap | Slice 8 candidate |
| Import1PasswordModal — pick a 1PUX file, preview and confirm, show progress and summary | Shared `import_view.pion`, native service and Browser Worker adapter | CI runs synthetic native SQLite (`import_e2e_test.pion`) and Web Wasm (`crypto-wasm.test.mjs`) preview-to-read suites unconditionally. Real desktop OS file-picker and real 1Password export sample verification remain pending | Slice 8 candidate |
| `web/src/common/importers/one-password-1pux.ts` — skip archived items and map fields | Shared `packages/vault_service/src/one_password*.pion` | CI covers `loginFields`, Password (`005`), whitespace preservation, structured objects (`totp`, `sshKey`, `date`), fail-closed unknown objects, archived skip and section/top-level attachment bytes on synthetic fixtures; real 1Password export sample pending | Slice 8 candidate |
| Import1PasswordModal — skip duplicate sources in active vault and Trash | Shared encrypted source marker and import adapters | CI covers native Trash duplicate skip (`import_e2e_test.pion`) and Web Wasm repeat-import skip (`crypto-wasm.test.mjs`) | Slice 8 candidate |
| Import1PasswordModal — import file attachments | Shared ZIP reader, existing encrypted file blob | CI covers top-level and section-embedded attachment byte round-trips on both native SQLite and Web Wasm | Slice 8 candidate |
| Import1PasswordModal — reject an invalid archive | Shared full preflight before storage | CI covers missing top-level and section-embedded attachments rejecting the batch with zero writes | Slice 8 candidate |
| `electron/src/main/embedded-browser.ts` — interactive session capture and confirmation | Native Farview launcher and shared capture review | Native Farview fixture passed with synthetic HttpOnly cookie and localStorage. Legacy Web hides this capability | `199d3a0` |
| `electron/src/main/codex-oauth.ts` — browser login, callback and token refresh | Native Codex OAuth and shared detail cards | Native local-issuer fixture passed for callback, rotation and usage. Web hides native callback | `199d3a0` |
| `web/src/providers` — credential inspection and setup links | Shared provider details and native request adapters | Native local provider HTTP fixtures passed. Web exposes provider setup links and hides privileged HTTP inspection under its legacy capability profile | `199d3a0` native |

## Authentication methods

The legacy entries are the registered IDs in `web/src/auth-methods/index.tsx`.
The new catalog is `apps/vault/src/desktop_services.pion`. Slice 6 captured all
catalog states in the desktop app. The runtime column identifies the available
automated evidence for each method. Third-party login was represented by
isolated fixtures.

| Legacy entry | New entry | Runtime result | Commit |
| --- | --- | --- | --- |
| `openai-codex-oauth` | OpenAI · Codex OAuth | Desktop local OAuth callback, token refresh and usage fixture passed. Web omits native OAuth. | `199d3a0` |
| `openai-api-key` | OpenAI · OpenAI Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `openai-cookie` | OpenAI · OpenAI Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `anthropic-api-key` | Anthropic · Anthropic Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `anthropic-cookie` | Anthropic · Anthropic Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `linear-api-key` | Linear · Linear Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `linear-cookie` | Linear · Linear Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `notion-integration-token` | Notion · Notion Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `notion-cookie` | Notion · Notion Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `vercel-api-token` | Vercel · Vercel Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `vercel-cookie` | Vercel · Vercel Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `sentry-auth-token` | Sentry · Sentry Credentials | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `sentry-cookie` | Sentry · Sentry Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `github-pat` | GitHub · GitHub Access | Desktop catalog rendered and the provider HTTP inspection fixture passed. Web exposes manual credentials and setup links. | `199d3a0` |
| `github-cookie` | GitHub · GitHub Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `slack-bot-token` | Slack · Slack Access | Desktop guided form rendered. Web exposes manual credentials and setup links. | `199d3a0` |
| `slack-cookie` | Slack · Slack Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `google-calendar-oauth-client` | Google Calendar · OAuth Client Credentials | Desktop guided form rendered. Web exposes manual credentials and setup links. | `199d3a0` |
| `google-calendar-cookie` | Google Calendar · Google Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `aws-access-keys` | AWS · Access Keys | Desktop guided form rendered. Web exposes manual credentials and setup links. | `199d3a0` |
| `aws-cookie` | AWS · AWS Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `xiaohongshu-cookie` | 小红书 · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `x-cookie` | X · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `bilibili-cookie` | Bilibili · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `instagram-cookie` | Instagram · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `weibo-cookie` | 微博 · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `tiktok-cookie` | TikTok · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `douyin-cookie` | 抖音 · Cookie Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `website-manual` | Website · Website Secret | Shared manual editor rendered and accepts custom fields on desktop and Web. | `199d3a0` |
| `website-cookie` | Website · Browser Login | Desktop catalog rendered. Shared Farview capture passed using a local fixture. Web omits embedded browser authentication. | `199d3a0` |
| `generic-manual` | Custom · Custom Secret | Shared manual editor rendered and accepts custom fields on desktop and Web. | `199d3a0` |
| AddItemModal — Account Login fallback | Shared per-service plain username/password editor | Native CLI add and Chromium cloud item creation passed using GitHub Account Login | Slice 8 candidate |

## Agents and CLI

| Legacy entry | New entry | Runtime result | Commit |
| --- | --- | --- | --- |
| Agents — register an agent and display grants | Shared Agents and native CLI identity | Native CLI and dashboard fixture passed | `199d3a0` |
| Agents — group by agent and revoke individual or all authorizations | Shared UI, core grant records and host storage | Native and Chromium MinIO grant checks passed | `199d3a0` |
| AuthPrompt — allow, deny, show request details | Shared approval UI, native window and browser view | Native CLI approval and Chromium MinIO approvals passed | `199d3a0` |
| AuthPrompt — alternate selection and reuse scoped authorization | Shared approval policy and protocol | Native scoped reuse passed. Chromium approved alternate items, reused and revoked grants against MinIO | `199d3a0` |
| `cli/cmd/connect.go` — local and remote connect | `apps/cli/src/main.pion` and `remote.pion` | Native local and remote CLI fixtures passed | `199d3a0` |
| `cli/cmd/status.go` — local and remote status and JSON | CLI status | Native local status passed. Chromium and native CLI verified remote status produced JSON without a network request | Slice 8 candidate |
| `cli/cmd/list.go` — list with provider, tags, offset and limit | CLI and metadata-list approval | Native CLI prompted for metadata-list approval and returned a page. Remote CLI used a provider filter and browser approval against MinIO | Slice 8 candidate |
| `cli/cmd/search.go` — search with provider, tags and pagination | CLI and metadata-list approval | Native and browser-side remote search reused the metadata grant | Slice 8 candidate |
| `cli/cmd/get.go` — read metadata or selected fields | CLI and shared signed protocol | Native and remote lookup and selected-field access passed. Missing items return exit code 2 | `199d3a0` |
| `cli/cmd/add.go` — request interactive creation with provider and name hints | CLI and shared editor | Legacy Electron handler returns an explicit unimplemented reply. Slice 8 requires the working flow. Native CLI with editor creation and cancellation passed. Remote add stays unsupported as in the legacy CLI | Slice 8 candidate |
| `cli/cmd/version.go` — version and JSON | CLI version | Prints the legacy `droppass VERSION` text, including with the global JSON flag | `199d3a0` text |
| `cli/cmd/root.go` — distinguish success, denial, not found, unavailable and other errors | CLI command result and protocol error mapping | Native fixture passed for success, user cancellation, missing item, unavailable socket, and invalid argument | Slice 8 candidate |
| `cli/internal` remote receive — reconnect through transient interruption | Signed expiration and CLI receive transport | Real MinIO CLI fixture completed after three receive connections were severed | Slice 8 candidate |
| `electron/src/main/updater.ts` — offer available desktop update | Distribution workstream | Not covered in this slice. Distribution is assigned to slice 9 | Pending slice 9 |

## Repeatable evidence

- [Shared 1PUX parser and preflight tests](../packages/vault_service/src/one_password_test.pion)
- [Native synthetic 1PUX end-to-end fidelity tests](../apps/vault/src/import_e2e_test.pion)
- [Web Wasm 1PUX import and crypto tests](../apps/web/web/crypto-wasm.test.mjs)
- [Native CLI, SQLite, and import fixtures](../apps/vault/src/local_e2e_test.pion)
- [Chromium cloud, WebSocket, remote CLI, cross-tab and outbox fixture](../scripts/web-e2e.mjs)
- [Real MinIO CAS, snapshots, whole-vault deletion and re-registration](../server/test/s3_sync.py)
- [Recorded Chromium permanent-delete confirmation and dismissal](evidence/web-delete-confirmation.json)
