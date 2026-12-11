# Deploy Droppass

Extract the server archive for the Linux host. It contains the beamc native
service, the browser vault and `start.sh`. The launcher serves the bundled
browser vault on the same origin as the API. It can also serve a separately
built bundle via `DROPPASS_WEB_ROOT`.

Use an existing unversioned bucket without object retention. Give the service
credentials for object reads, conditional writes and deletes under its prefix.
Supply credentials through your service manager or deployment secret store.

## Amazon S3

Set these environment variables, then run `./start.sh`.

```bash
export DROPPASS_STORAGE=s3://my-vault-bucket/droppass
export DROPPASS_S3_REGION=us-east-1
# Supply DROPPASS_S3_ACCESS_KEY_ID and DROPPASS_S3_SECRET_ACCESS_KEY.
./start.sh
```

When the S3 credentials are temporary, also supply
`DROPPASS_S3_SESSION_TOKEN`. For a compatible provider such as MinIO, set
`DROPPASS_S3_ENDPOINT` to its HTTPS origin.

## Cloudflare R2

Set `DROPPASS_STORAGE` to the bucket and optional path in the same format.
Set `DROPPASS_S3_REGION=auto` and
`DROPPASS_S3_ENDPOINT=https://<account-id>.r2.cloudflarestorage.com`.
Supply the R2 S3 access key ID and secret in the same environment variables,
then run `./start.sh`.

## Network and replicas

The listener defaults to `127.0.0.1:8080`. Set `DROPPASS_BIND` and
`DROPPASS_PORT` to override it. Put the service behind HTTPS and configure the
reverse proxy to forward WebSocket upgrades. Use that HTTPS origin in desktop
sync settings and for the browser vault. Check `GET /healthz` for the service's
listener status.

A single service instance handles sync and remote approval with no Redis
configuration. Multiple instances share the same bucket and prefix and need
the same `DROPPASS_REDIS_URL`. Redis holds only expiring approvals and event
notifications. Use `rediss://` when the broker requires TLS. Restarting the
service drops in-memory approvals in single-instance mode. Clients reconnect
and reconcile vault sync from the state committed in S3 or R2.
