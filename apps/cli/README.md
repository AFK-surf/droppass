# Droppass CLI

See the [release guide](../../docs/release.md) for installation and the
[Droppass skill](../../skills/droppass/SKILL.md) for local and remote connect,
list, search, get, add and CLI exit codes.

The native client signs each request with its own ML-DSA-87 identity.
An authorized vault can reuse a grant while it remains valid for the agent
and operation.

The desktop and CLI share a private `~/.droppass` directory by default. For
an isolated run, set `DROPPASS_DATA_DIR` to the same private directory for
both executables. The CLI creates its seed file with user-only access.
