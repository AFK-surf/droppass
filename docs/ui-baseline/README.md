# Legacy UI baseline

Source: [droppass-old at d635d7e](https://github.com/AFK-surf/droppass-old/tree/d635d7eb2a5043aa4bfce5f79ad27326cfd806b0/web). Captured from Vite and headless Chromium on macOS with fresh local browser storage, a 1280 × 900 CSS viewport and a device scale of 2. External requests were blocked. All displayed items and imported data are fictitious. The existing authorization preview's example account and device strings were replaced with fictitious values in the capture checkout. No legacy source changes are part of this PR.

Each filename below is present under both [light](light/) and [dark](dark/). Port the old component and CSS that render each state, then compare the same fixture and viewport against `invar shot` output using `invar diff --sbs`.

| Files | Steps and source |
| --- | --- |
| `01`–`03` | Start with fresh browser storage, create a vault and reload into the password gate. See `VaultGate` and `AppLayout`. |
| `04`–`08` | Open New Item, choose GitHub, open GitHub Access, return and choose Account Login, then open the Custom editor and field chooser. See `AddItemModal`, the GitHub provider flow and `ItemDetail`. |
| `09`–`10` | Save the custom item with a dummy password, select it and open Edit. See `ItemList`, `ItemDetail`, and its field rows. |
| `11`–`13` | Open Agents, Settings and Manage Vaults. See `AgentsView`, `SettingsView` and `VaultAccessPanel`. |
| `14`–`16` | Select Import 1PUX from New Item, load a fictitious archive with one active login, and import it. See `Import1PasswordModal`. |
| `17` | Open `/?auth-preview=1` with the requested item selected and an alternate item available, using the same document theme as the rest of the captures. See `AuthPreviewPage` and `AuthPrompt`. |

The reference renders the web host at a wide viewport. Native window chrome, Touch ID and live provider callbacks require host-specific evidence in their implementation PRs.
