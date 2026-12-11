# Droppass releases

Download the archive for your platform and its SHA-256 file from the same
GitHub release. Releases target macOS arm64, Linux x86-64 and Windows x86-64.

## Desktop vault

| Platform | Installation |
| --- | --- |
| macOS | Open the notarized DMG and drag Droppass into Applications, or extract the notarized app archive. |
| Linux | Extract the tarball and run `droppass-vault`. The host needs GTK 4, libepoxy, libsoup 3 and SQLite. |
| Windows | Extract the ZIP into one directory and run `droppass-vault.exe`. |

Keep the bundled `farview` directory alongside the desktop executable. On
macOS, the directory lives inside the app bundle. The vault uses its bundled
Farview host and app to open a browser and capture a sign-in.

## CLI

On macOS arm64 and Linux x86-64, use the installer reviewed in the public
release repository:

```sh
curl --proto-redir =https -fsSL https://raw.githubusercontent.com/AFK-surf/droppass/main/install.sh | bash
```

It authenticates the ML-DSA-87 manifest before downloading the tagged CLI
archive and verifies the archive digest before extraction. The default
destination is `~/.local/bin`, configurable via `DROPPASS_INSTALL_DIR`.
On Windows, extract the CLI ZIP from the latest GitHub release. Run
`droppass version` once the destination is on your PATH.

For manual verification with an installed release CLI, run
`droppass verify-release latest.json latest.json.sig ARCHIVE`. It authenticates
the manifest with the compiled public key, then checks the archive's SHA-256
and size.

## Server and website

Run `start.sh` from the Linux server archive after configuring the object
store. The archive includes the native service, browser vault and
[deployment instructions](../server/DEPLOY.md) for S3 or R2.
The separate `droppass-website.tar.gz` contains the public landing page for
any static host that serves WebAssembly with the appropriate MIME type.

## Release workflow

Run **Release Droppass** with `distribution_dry_run` enabled to build and
sign acceptance artifacts with an ephemeral key. Supply a temporary
`release_public_key` for the packaged acceptance binaries. The signing job
generates a separate one-time key to exercise the installer from the checked
out commit. The dry run does not use the production signing seed or publish
to GitHub Releases.

Pushing an approved `vMAJOR.MINOR.PATCH` tag publishes to this repository.
Manually dispatch acceptance builds from a branch.
The publish job uses the workflow token with Contents write permission. It
uploads into a draft and can retry an incomplete draft. Only a version newer
than the current latest release receives the latest designation.

- `DROPPASS_RELEASE_PUBLIC_KEY_B64` is the Base64 ML-DSA-87 public key
  compiled into the CLI and desktop app and embedded in `install.sh`.
- The `release` Actions environment accepts only `v*` tags. It holds
  `DROPPASS_RELEASE_SIGNING_SEED_B64` as an environment secret. Keep the
  matching 32-byte seed out of repository-level secrets. Tagged Unix
  packaging, manifest signing, and publishing use this environment.

The installer downloads the verifier from the latest release and pins its SHA-256 digest.
Set the Actions variable `DROPPASS_BOOTSTRAP_RUN_ID` to the dry run that
built the reviewed verifier bytes. The release reuses a platform verifier from a published release when available. For any platform without one, the workflow uses the frozen artifact, which expires after 90 days. If it has expired, run a new bootstrap dry-run and review the replacement installer hashes.
Byte-for-byte Linux verifier rebuilds depend on the runner's binutils version,
which supplies `strip --strip-unneeded`.

The tag workflow checks the public key and verifier digest for each included platform against the tagged `install.sh`.

The installer accepts older, correctly signed manifests served from
GitHub's latest release. A party with release write access could replay one
because the installer has no minimum version or manifest age check.

The tagged macOS job uses the Developer ID signing keychain and its
`AFK-Developer-ID-Keychain` notarization profile. Administrators configure
these secrets in the `release` environment:

- `MACOS_DEVELOPER_ID_KEYCHAIN_B64_1` and `MACOS_DEVELOPER_ID_KEYCHAIN_B64_2`
- `KEYCHAIN_PASSWORD_AFK`
- `DROPPASS_MAC_PROFILE_B64`, whose provisioning profile must authorize
  `D9AAN3VJK8.ai.droppass.vault` for the keychain access group

Use environment secrets for these Apple credentials. If any are missing, tagged releases omit macOS packaging and all macOS artifacts. Otherwise the Developer ID signature and notarization are required. Linux and Windows remain required for every tagged release. The website artifact shows a macOS availability message when the tag omits that platform. Release jobs build the pinned Farview host and app alongside Droppass.

## Desktop updates

Installed desktop builds read `latest.json` and `latest.json.sig` from the
public repository’s latest release on startup and every six hours. The compiled release
public key verifies the manifest before its version or archive metadata is used. If a newer stable release has a matching
asset, Droppass asks before downloading. It verifies the byte length and
SHA-256, then opens the package in Finder or its containing directory on
Windows and Linux. Install from the downloaded package and reopen Droppass.

Set `DROPPASS_DISABLE_AUTO_UPDATE=1` to disable the periodic check.
