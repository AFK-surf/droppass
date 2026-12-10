# Desktop sync UI comparison

Each image shows the legacy desktop view, the Invar view and the pixel difference at the same logical viewport. The captures use an isolated local-only fixture. Connect Vault submits to the native sync worker. The network tests in [server/test/s3_sync.py](../../server/test/s3_sync.py) exercise the cloud connection separately.

| View | Wide light | Wide dark | Compact light | Compact dark |
| --- | --- | --- | --- | --- |
| Connect Vault | [Light](light-connect-form.png) | [Dark](dark-connect-form.png) | [Light](light-compact-connect-form.png) | [Dark](dark-compact-connect-form.png) |
| Settings | [Light](light-settings.png) | [Dark](dark-settings.png) | [Light](light-compact-settings.png) | [Dark](dark-compact-settings.png) |
