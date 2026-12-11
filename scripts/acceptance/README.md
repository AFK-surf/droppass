# Acceptance Scripts

Release-artifact acceptance scripts imported as-is from the verification workspace.

- Matrix validator: `python3 scripts/acceptance/check-acceptance-matrix.py --matrix <path/to/final-acceptance-checklist.md> [--candidate-sha <sha>]`
- Automated release runner: `python3 scripts/acceptance/final-acceptance.py --help`
- macOS bundle verifier: `bash scripts/acceptance/check-macos-acceptance-bundle.sh <artifact_dir>`

## Scripts with external prerequisites (left as-is)

- `f029-legacy.mjs`: imports Playwright from `../old/web/node_modules/playwright/index.mjs` (legacy Electron checkout).
- `accept-f039-macos.sh`: final step invokes `farview-capture-handshake/tools/capture_fixture.py` from an external Farview checkout.
- `macos-screen-probe.swift` / `native-macos-chooser.swift`: macOS Swift helpers requiring `swiftc` and macOS Accessibility / Screen Recording permissions.
- `native-linux-drive.py` / `native-linux-capture-drive.py` / `f039-linux-driver.py`: Linux GUI drivers requiring an X11/GTK desktop session and installed release packages.
