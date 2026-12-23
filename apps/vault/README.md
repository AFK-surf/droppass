# Vault app

The desktop entry point opens a local vault and handles the signed Unix-socket approval flow. The initial slice supports vault creation, password unlock, lock, adding a password item, and granting or denying CLI requests. It opens approvals in a separate Invar window on a native host that supports secondary windows.

```sh
pionc build apps/vault/desktop -o out/droppass-vault
pionc build apps/cli -o out/droppass
```

Run `bash scripts/local-e2e.sh` with the pinned Pion toolchain. The test uses a private fixture directory, real native CLI subprocesses and SQLite, and the same Invar views and window callbacks the desktop app uses. It drives cancellation, rejection, approval, reuse, lock and unlock. The local storage and authorization wire formats are in [DESIGN.md](../../DESIGN.md).

The offscreen reference entry point is `apps/vault/shots`. Run `invar shot --pkg "$PWD/apps/vault/shots" --out <directory>` from the repository root.
