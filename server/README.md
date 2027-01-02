# Server

Gleam/OTP service built with beamc. Owns S3/R2 sync and WebSocket relay. See [DESIGN.md](../DESIGN.md).

The S3 SigV4, conditional storage, HTTP transport and Redis RESP2 modules come from [Open Loop at `5480978`](https://github.com/AFK-surf/open-loop/tree/548097846e01c6a613e382a879de26823e266195). The S3 adapter reads Droppass environment variables and the storage cache validates vault objects against their ETags. See [the upstream MIT license](LICENSE-open-loop).

For the bundled service and browser vault, follow [Deploy Droppass](DEPLOY.md).
Build the archive with `bash scripts/release/package-server.sh /path/to/invar/scripts/invar dist`
from the repository root using the pinned Pion compiler and the native build
toolchain below.

## Build and run

Use Gleam 1.19.2 and Erlang/OTP 29.1.2 on Linux with a C compiler and the static OpenSSL development library and its static dependencies. The selected compiler must be able to resolve those archives, for example through `LIBRARY_PATH`. The build script fetches the pinned beamc distribution and compiles the OTP NIFs into the native executable.

```sh
cd server
bash scripts/build-native.sh
./build/native/droppass-server
```

Set these environment variables before launching the service.

| Variable | Purpose |
| --- | --- |
| `DROPPASS_STORAGE` | Required, `s3://bucket[/prefix]`. The bucket must already exist. |
| `DROPPASS_S3_ENDPOINT` | S3-compatible endpoint such as the R2 account endpoint or a MinIO origin. Defaults to the AWS regional endpoint. |
| `DROPPASS_S3_REGION` | SigV4 region. Use `auto` for R2. |
| `DROPPASS_S3_ACCESS_KEY_ID`, `DROPPASS_S3_SECRET_ACCESS_KEY` | Credentials granting object read and conditional write for the configured prefix. |
| `DROPPASS_S3_SESSION_TOKEN` | Session credential if the provider requires it. |
| `DROPPASS_REDIS_URL` | Redis endpoint for WebSocket events and remote approvals across instances. Omit only for a single service instance. |
| `DROPPASS_WEB_ROOT` | Optional absolute directory of the built Invar web bundle. The same listener serves both the web app and the vault API. |
| `DROPPASS_BIND`, `DROPPASS_PORT` | Listen address and port. Defaults to `127.0.0.1:8080`. |

Expose the service behind HTTPS with WebSocket Upgrade forwarded. Use an
unversioned bucket without retention or backup copies of lease objects.
Expiry blocks a new claim even if the issuing device is offline. A verified claim or
valid member patch of an expired lease deletes its object. Listing leases
also filters expired entries and attempts to delete them. Revocation cannot erase a
share already returned to a client.

## Integration checks

Run from this directory with a disposable MinIO and Redis. The harness
creates an isolated bucket and uses two server processes to verify vault
discovery, cross-instance events and lease lifecycle.

```sh
gleam build
python3 test/v4_s3_hardening.py --server-dir . --s3-endpoint http://127.0.0.1:9000 \
  --s3-access-key "$MINIO_ROOT_USER" --s3-secret-key "$MINIO_ROOT_PASSWORD" \
  --redis-url redis://127.0.0.1:6379
```

## Web vault

Build the web bundle with the repository's pinned Pion and Invar toolchain.

```sh
python3 scripts/build-web.py --invar /path/to/invar/scripts/invar --out /path/to/droppass-web
```

Set `DROPPASS_WEB_ROOT` to the output directory and open the Gleam listener at
`/`. Use HTTPS for deployed browsers. Loopback HTTP is suitable for local
testing. The page, Wasm, Worker and API use the same origin. The server sends
the CSP as a response header. The browser uses the same WebSocket endpoint and first-frame bearer authentication as desktop.
