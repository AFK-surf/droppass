# Desktop vault comparison

The legacy frames come from `droppass-old/web` at revision `d635d7eb` in isolated Playwright contexts with synthetic vaults, accounts and grants. The Invar frames come from the application's own gates, lists, views and approval dialog. Interaction scripts open the filters, item details, editor, account templates, vault forms and disclosure rather than drawing replacement mockups.

The two layouts are 1280 × 900 and 390 × 844 logical pixels. The captures have a light and dark set at 2×. The review PNGs compare the same frames at 1× logical resolution. Every comparison displays the legacy frame first, the Invar frame second and the pixel difference third.

The old permanent-delete control asks the browser to display its native confirmation. The old panel in that comparison is the Trash detail immediately before the confirmation. Playwright captured the confirmation text in both appearances. “This will permanently delete this secret. This action cannot be undone.” The Invar dialog presents the same message and requires an explicit confirmation.

The desktop follows the local-only sync path until the synchronization slice connects the API. Provider-specific setup flows and import keep their separate delivery slices. Touch ID hardware acceptance is tracked in [DESIGN.md](../../DESIGN.md). The current Invar desktop host provides the in-app confirmation. The web slice will use its browser confirmation.

## Reproduce

Render the current frames with Invar and pair those with the captured [wide](legacy-wide/) and [compact](legacy-compact/) legacy directories. Resize the native frames to 1280 × 900 or 390 × 844 before comparison so they match the checked-in legacy inputs. The comparison driver checks the input files and caches each comparison by its input images. Pass `--state item-detail` to compare a single state across both themes and widths, or repeat the flag for several states.

```sh
invar shot --pkg "$PWD/apps/vault/shots" --out /path/to/native-2x
# Resize the output into /path/to/native-1x at the logical sizes above.
python3 scripts/compare-desktop.py /path/to/invar /path/to/legacy-wide /path/to/legacy-compact /path/to/native-1x /path/to/comparisons
```

## States

| State | Wide light | Wide dark | Compact light | Compact dark |
| --- | --- | --- | --- | --- |
| Create Vault | [light](comparisons/light-create-vault.png) | [dark](comparisons/dark-create-vault.png) | [light](comparisons/light-compact-create-vault.png) | [dark](comparisons/dark-compact-create-vault.png) |
| Locked Vault | [light](comparisons/light-locked-vault.png) | [dark](comparisons/dark-locked-vault.png) | [light](comparisons/light-compact-locked-vault.png) | [dark](comparisons/dark-compact-locked-vault.png) |
| Empty Vault | [light](comparisons/light-empty-vault.png) | [dark](comparisons/dark-empty-vault.png) | [light](comparisons/light-compact-empty-vault.png) | [dark](comparisons/dark-compact-empty-vault.png) |
| Items | [light](comparisons/light-items.png) | [dark](comparisons/dark-items.png) | [light](comparisons/light-compact-items.png) | [dark](comparisons/dark-compact-items.png) |
| Item Detail | [light](comparisons/light-item-detail.png) | [dark](comparisons/dark-item-detail.png) | [light](comparisons/light-compact-item-detail.png) | [dark](comparisons/dark-compact-item-detail.png) |
| Item Edit | [light](comparisons/light-item-edit.png) | [dark](comparisons/dark-item-edit.png) | [light](comparisons/light-compact-item-edit.png) | [dark](comparisons/dark-compact-item-edit.png) |
| Agents | [light](comparisons/light-agents.png) | [dark](comparisons/dark-agents.png) | [light](comparisons/light-compact-agents.png) | [dark](comparisons/dark-compact-agents.png) |
| Agents Populated | [light](comparisons/light-agents-populated.png) | [dark](comparisons/dark-agents-populated.png) | [light](comparisons/light-compact-agents-populated.png) | [dark](comparisons/dark-compact-agents-populated.png) |
| Settings | [light](comparisons/light-settings.png) | [dark](comparisons/dark-settings.png) | [light](comparisons/light-compact-settings.png) | [dark](comparisons/dark-compact-settings.png) |
| Vault Manager | [light](comparisons/light-vault-manager.png) | [dark](comparisons/dark-vault-manager.png) | [light](comparisons/light-compact-vault-manager.png) | [dark](comparisons/dark-compact-vault-manager.png) |
| Setup Agent | [light](comparisons/light-setup-agent.png) | [dark](comparisons/dark-setup-agent.png) | [light](comparisons/light-compact-setup-agent.png) | [dark](comparisons/dark-compact-setup-agent.png) |
| Authorization | [light](comparisons/light-authorization.png) | [dark](comparisons/dark-authorization.png) | [light](comparisons/light-compact-authorization.png) | [dark](comparisons/dark-compact-authorization.png) |
| Authorization Choice | [light](comparisons/light-authorization-choice.png) | [dark](comparisons/dark-authorization-choice.png) | [light](comparisons/light-compact-authorization-choice.png) | [dark](comparisons/dark-compact-authorization-choice.png) |
| Authorization Details | [light](comparisons/light-authorization-details.png) | [dark](comparisons/dark-authorization-details.png) | [light](comparisons/light-compact-authorization-details.png) | [dark](comparisons/dark-compact-authorization-details.png) |
| Service Picker | [light](comparisons/light-service-picker.png) | [dark](comparisons/dark-service-picker.png) | [light](comparisons/light-compact-service-picker.png) | [dark](comparisons/dark-compact-service-picker.png) |
| Service Method | [light](comparisons/light-service-method.png) | [dark](comparisons/dark-service-method.png) | [light](comparisons/light-compact-service-method.png) | [dark](comparisons/dark-compact-service-method.png) |
| Add Account | [light](comparisons/light-add-account.png) | [dark](comparisons/dark-add-account.png) | [light](comparisons/light-compact-add-account.png) | [dark](comparisons/dark-compact-add-account.png) |
| Add Custom | [light](comparisons/light-add-custom.png) | [dark](comparisons/dark-add-custom.png) | [light](comparisons/light-compact-add-custom.png) | [dark](comparisons/dark-compact-add-custom.png) |
| Field Menu | [light](comparisons/light-field-menu.png) | [dark](comparisons/dark-field-menu.png) | [light](comparisons/light-compact-field-menu.png) | [dark](comparisons/dark-compact-field-menu.png) |
| Trash Detail | [light](comparisons/light-trash-detail.png) | [dark](comparisons/dark-trash-detail.png) | [light](comparisons/light-compact-trash-detail.png) | [dark](comparisons/dark-compact-trash-detail.png) |
| Danger Zone | [light](comparisons/light-danger-zone.png) | [dark](comparisons/dark-danger-zone.png) | [light](comparisons/light-compact-danger-zone.png) | [dark](comparisons/dark-compact-danger-zone.png) |
| Create Form | [light](comparisons/light-create-form.png) | [dark](comparisons/dark-create-form.png) | [light](comparisons/light-compact-create-form.png) | [dark](comparisons/dark-compact-create-form.png) |
| Connect Form | [light](comparisons/light-connect-form.png) | [dark](comparisons/dark-connect-form.png) | [light](comparisons/light-compact-connect-form.png) | [dark](comparisons/dark-compact-connect-form.png) |
| Favorites | [light](comparisons/light-favorites.png) | [dark](comparisons/dark-favorites.png) | [light](comparisons/light-compact-favorites.png) | [dark](comparisons/dark-compact-favorites.png) |
| Tags | [light](comparisons/light-tags.png) | [dark](comparisons/dark-tags.png) | [light](comparisons/light-compact-tags.png) | [dark](comparisons/dark-compact-tags.png) |
| Trash | [light](comparisons/light-trash.png) | [dark](comparisons/dark-trash.png) | [light](comparisons/light-compact-trash.png) | [dark](comparisons/dark-compact-trash.png) |
| Collections | — | — | [light](comparisons/light-compact-collections.png) | [dark](comparisons/dark-compact-collections.png) |
| Delete Confirmation | [light](comparisons/light-delete-confirmation.png) | [dark](comparisons/dark-delete-confirmation.png) | [light](comparisons/light-compact-delete-confirmation.png) | [dark](comparisons/dark-compact-delete-confirmation.png) |
