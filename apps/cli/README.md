# CLI

The local approval slice supports `connect local`, `status`, `version` and `get`. The native client signs each request with its own ML-DSA-87 identity. The same socket carries a pending approval notification and the final response.

Start the desktop app, create a vault and add a password item. With the native binary on the path:

```sh
droppass connect local --agent-name "Fixture Agent" --agent-description "Reads a local example item"
droppass status
droppass get "Example workspace" --fields password --json
```

For a known item ID, `get --id ID --fields password` requests that field directly. With an item name, the CLI first resolves metadata and then requests the fields of the item returned after approval. A lock revokes the current local approvals.

Both programs use a private `~/.droppass` directory by default. For an isolated run, set `DROPPASS_DATA_DIR` to the same private directory for both executables. The CLI atomically creates its seed file with user-only access.
