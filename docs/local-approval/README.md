# Local approval reference

The old and new views use the same 1280 × 900 viewport with 2× output. Each comparison row shows the legacy React view, the Invar offscreen view and the pixel-difference image, in that order. The local authorization fixture uses an example agent and password item in both builds. The choice fixture exercises the legacy most-recent selection order with two fictitious items.

- [Light comparisons](light.png)
- [Dark comparisons](dark.png)

This slice shows the local create/unlock gate, empty vault and actual CLI-approval flow. Sidebar navigation, setup, full item editing and settings are tracked in the desktop UI PR. Provider-specific item decorations are tracked with their providers. The gate comparisons therefore record visible differences for those follow-up features.

The local approval test drives the actual Invar controls and secondary-window lifecycle through Invar Tester. It runs the native CLI as a separate process, connects over a real Unix socket and interacts with a temporary SQLite vault. Offscreen PNGs use the same view functions with fixed fixtures.

To reproduce the new frames, run `invar shot --pkg "$PWD/apps/vault/shots" --out <directory>`. The legacy base is [droppass-old at d635d7e](https://github.com/AFK-surf/droppass-old/tree/d635d7eb2a5043aa4bfce5f79ad27326cfd806b0/web). The plain local authorization images feed a fictitious metadata request into the existing `AuthPreviewPage` and `AuthPrompt`. The gate and choice comparisons use the original [legacy baselines](../ui-baseline/README.md). Run `invar diff --sbs <output.png> <old.png> <new.png>` for the comparison.
