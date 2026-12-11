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

Obtain the installer from the trusted bootstrap origin. The landing page
copies a command for that origin. Each release installer contains the expected
SHA-256 of its CLI archive and verifies it before extraction. It reads the
archive from the configured asset host or from an explicitly supplied local
directory. For a local development build with the source installer template,
supply both the archive and its local checksum.

Run `bash install.sh .` on macOS or Linux for a local archive. The default
destination is `~/.local/bin`, configurable via `DROPPASS_INSTALL_DIR`.
On Windows use `pwsh -File .\install.ps1 -SourceDir .`. Run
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

Run **Release Droppass** manually to build signed distribution artifacts.
Pushing an approved `vMAJOR.MINOR.PATCH` tag also creates a GitHub Release.
The workflow uploads assets to a draft before publishing it. A rerun can
replace an incomplete draft's assets.

Set these GitHub Actions variables before running the release workflow:

- `DROPPASS_DOWNLOAD_BASE` is the public HTTPS asset directory for archives,
  `latest.json`, and its detached binary signature `latest.json.sig`.
- `DROPPASS_INSTALL_BASE` is a separately trusted HTTPS directory for the
  generated installers. Its write access must be controlled independently of
  the asset directory. Users explicitly trust this source when streaming the
  bootstrap into a shell.
- `DROPPASS_RELEASE_PUBLIC_KEY_B64` is the Base64 ML-DSA-87 public key compiled
  into the CLI and desktop app. The Actions secret
  `DROPPASS_RELEASE_SIGNING_SEED_B64` holds the matching 32-byte seed. The
  signer checks that the key matches before any release is published.

The configured origins must be provisioned before distribution. Upload the
archives to the asset origin and the installers to the bootstrap origin before
making the signed manifest available to desktop clients. Keep the manifest and
signature paired when switching versions.

Release jobs build the pinned Farview host and app alongside Droppass. The workflow's
macOS job uses the company Developer ID signing keychain and its
`AFK-Developer-ID-Keychain` notarization profile. The Droppass Developer ID
provisioning profile must authorize `D9AAN3VJK8.ai.droppass.vault` for the
keychain access group.

## Desktop updates

Installed desktop builds read `latest.json` and `latest.json.sig` from the
configured download base on startup and every six hours. The compiled release
public key verifies the manifest before its version or archive metadata is used. If a newer stable release has a matching
asset, Droppass asks before downloading. It verifies the byte length and
SHA-256, then opens the package in Finder or its containing directory on
Windows and Linux. Install from the downloaded package and reopen Droppass.

Set `DROPPASS_DISABLE_AUTO_UPDATE=1` to disable the periodic check.
