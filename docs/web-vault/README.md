# Web vault visual review

Each comparison shows the legacy Web app, the WebAssembly rewrite, and the Invar pixel difference from left to right. Both apps were exercised in Chromium with synthetic data. Wide viewports are 1280 × 900 CSS pixels and compact viewports are 390 × 844 CSS pixels, both captured at 2×.

| Theme and viewport | Create vault | Empty vault | Item detail |
| --- | --- | --- | --- |
| Light, wide | [Create](light-wide-create.png) | [Empty](light-wide-empty.png) | [Detail](light-wide-detail.png) |
| Light, compact | [Create](light-compact-create.png) | [Empty](light-compact-empty.png) | [Detail](light-compact-detail.png) |
| Dark, wide | [Create](dark-wide-create.png) | [Empty](dark-wide-empty.png) | [Detail](dark-wide-detail.png) |
| Dark, compact | [Create](dark-compact-create.png) | [Empty](dark-compact-empty.png) | [Detail](dark-compact-detail.png) |

## Differences

Changed pixels count any RGB difference. Mean absolute error is in RGB channel levels, from 0 to 255. Vault IDs are generated independently and appear in the wide workspace headers. Font rasterization and minor spacing differences remain.

| View | Pixels changed | Mean error |
| --- | ---: | ---: |
| [dark-compact-create](dark-compact-create.png) | 123,272 / 1,316,640 (9.36%) | 4.2803 |
| [dark-compact-detail](dark-compact-detail.png) | 36,052 / 1,316,640 (2.74%) | 1.3003 |
| [dark-compact-empty](dark-compact-empty.png) | 34,586 / 1,316,640 (2.63%) | 0.8011 |
| [dark-wide-create](dark-wide-create.png) | 100,758 / 4,608,000 (2.19%) | 0.8938 |
| [dark-wide-detail](dark-wide-detail.png) | 168,655 / 4,608,000 (3.66%) | 1.0376 |
| [dark-wide-empty](dark-wide-empty.png) | 127,816 / 4,608,000 (2.77%) | 0.6922 |
| [light-compact-create](light-compact-create.png) | 123,680 / 1,316,640 (9.39%) | 4.2695 |
| [light-compact-detail](light-compact-detail.png) | 31,168 / 1,316,640 (2.37%) | 1.3546 |
| [light-compact-empty](light-compact-empty.png) | 36,542 / 1,316,640 (2.78%) | 0.7949 |
| [light-wide-create](light-wide-create.png) | 101,254 / 4,608,000 (2.20%) | 0.8715 |
| [light-wide-detail](light-wide-detail.png) | 143,881 / 4,608,000 (3.12%) | 1.0802 |
| [light-wide-empty](light-wide-empty.png) | 117,799 / 4,608,000 (2.56%) | 0.7139 |

## Storage verification

The server's S3 integration scenario ran against isolated MinIO. A log written
before a simulated crash remained invisible until the next writer committed it.
A losing head CAS reloaded and found its committed operation. An append racing
compaction rejected the stale snapshot. A tombstone rejected an offline write and
removed the encrypted object.

The browser fixture used a Gleam instance connected to isolated real MinIO and
Redis. Chromium created a cloud vault and added a synthetic login through the
shared UI. A second Chromium context connected through the shared UI and decoded
the credential from a compacted snapshot after checking its encrypted blob digest. The first
context approved the native CLI request using the page's Allow control. The CLI
authenticated the signed encrypted reply and read the expected fixture value.

The fixture then kept one browser’s append disconnected while another browser
advanced and compacted the MinIO-backed vault. The first browser restored the
newer snapshot and retained its pending local edit with append still blocked.
After reconnecting, the second browser received that edit.

With a dedicated test server, the built Web bundle mounted at `/`, a Chromium
executable, a native Droppass CLI, and Playwright available to Node, reproduce
the browser flow using:

```sh
node scripts/web-e2e.mjs http://127.0.0.1:4040 /path/to/chromium /path/to/droppass
```

The test creates a fresh fixture vault and a temporary CLI home. Set
`DROPPASS_PLAYWRIGHT_PACKAGE` to an absolute Playwright package path if it is
installed outside the checkout.

The [browser approval screenshot](browser-alternate-approval.png) shows two
synthetic same-method entries before selecting the alternate. A real MinIO run
selected the alternate in Chromium and verified that the native CLI decrypted
its value. Both scoped approvals were then reused without prompting. Revoking
one grant removed its encrypted authorization record.

## Full Chromium comparison

The reference harness captures the same 28 states listed in the
[desktop visual review](../desktop-vault/README.md) using the Web capability
profile. It covers 110 state and viewport combinations. Collections opens as
a distinct page on compact layouts. Wide layouts show it in the sidebar.
The four delete-confirmation cases record the browser dialog text in
`native-dialogs.json`. The matching PNG captures the app immediately before
triggering the native dialog.

Use the pinned Invar toolchain to build the fixture, then capture it in
Chromium:

```sh
python3 "$INVAR_SCRIPT" web build --pkg apps/web/shots --out out/web-reference --title Droppass
node scripts/web-reference-shots.mjs out/web-reference out/web-reference-shots /path/to/chromium
```

Pass a theme, layout, or state after the Chromium path for a focused recapture.
Set `DROPPASS_PLAYWRIGHT_PACKAGE` if Node cannot resolve Playwright from this
checkout.
