---
name: droppass
description: Retrieve credentials from an authorized Droppass vault with the native CLI and the vault's approval flow.
---

# Droppass

Use the native `droppass` CLI when a task needs a credential already kept in
Droppass. Ask for the specific fields the task needs. Keep returned values out
of replies, logs and source control. Respect a denied request.

## Connect

Check `droppass version` and `droppass status`. If the executable is missing,
install the native package for your platform using the release installer and
its SHA-256 file.

For a vault on this machine, start and unlock the desktop app. Connect with
a descriptive agent name and purpose.

```sh
droppass connect local --agent-name 'Example agent' --agent-description 'Reads the credential for this task'
droppass status --json
```

For a synchronized vault, use its vault ID and HTTPS sync origin. First-time
remote agents also need a one-time registration code generated from **Setup
Agent** in the unlocked desktop or web app. Already-registered agents do not
need a new code when reconnecting. Successful remote status reports the
configured target. A credential request is the operation that actually requires
a reachable relay and approval.

```sh
droppass connect '<vault-id>' --backend 'https://sync.example.com' --code '<CODE>' --agent-name 'Example agent' --agent-description 'Reads the credential for this task'
droppass status --json
```

If a credential request fails with exit code 4 saying the agent is not
registered, ask the user for a new one-time registration code from **Setup
Agent** and rerun `droppass connect` with `--code '<CODE>'`.

## Find and read a credential

```sh
droppass list --limit 10 --offset 0 --json
droppass search 'example service' --provider github --json
droppass get --id '<item-id>' --json
droppass get --id '<item-id>' --fields token --json
```

List and search return item metadata. Use `--tags` with comma-separated tags
and `--provider` to narrow the results. List accepts `--limit` and `--offset`.
Search accepts `--limit` and `--page`.

Get by name or by `--id`. A get without `--fields` returns metadata. A get
with `--fields` requests the selected fields and returns a JSON object with
those field names and sensitive values. Grant reuse follows the agent, the
approved operation and its lifetime.

With a local connection, `droppass add --app <provider> --secret-name '<name>'`
opens the desktop form for the user to enter the credential.

## Handle the result

Use the exit code before consuming stdout. Successful `--json` output is on
stdout. Progress and diagnostics go to stderr.

| Code | Meaning |
| --- | --- |
| 0 | Success. |
| 1 | Approval was denied, expired or became unavailable. |
| 2 | The requested vault, item or field was not found. |
| 3 | The agent is unconnected, or the local vault or remote relay could not be reached. |
| 4 | Other failures, including invalid arguments. |
