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
curl --proto-redir =https -fsSL https://raw.githubusercontent.com/AFK-surf/droppass-releases/main/install.sh | bash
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
sign acceptance artifacts, check access to the public destination, and exercise
the public installer without publishing. Set `installer_revision` to a full
public commit SHA to test an installer PR before it lands.
Pushing an approved `vMAJOR.MINOR.PATCH` tag publishes to
`AFK-surf/droppass-releases`. The workflow uploads assets to a draft before
publishing and can replace an incomplete draft's assets.

- `DROPPASS_RELEASE_PUBLIC_KEY_B64` is the Base64 ML-DSA-87 public key
  compiled into the CLI and desktop app and embedded in the public installer.
- The private repository's Actions secret `DROPPASS_RELEASE_SIGNING_SEED_B64`
  holds the matching 32-byte seed. The signer checks that the key matches.
- `DROPPASS_RELEASES_TOKEN` is scoped to the public repository and grants
  Contents write permission. Its protected `main` requires PR approval.

The public installer verifies the digest of a fixed bootstrap verifier from
the first release before running it. The first tag must carry the exact
verifier bytes accepted by the installer PR. Set the repository Actions
variable `DROPPASS_BOOTSTRAP_RUN_ID` to the dry run that built those bytes.
For the initial setup, a first dry run produces the bootstrap artifact before
the installer PR exists. Then run the complete dry-run check with the PR SHA. Once that commit has
been reviewed, set `DROPPASS_BOOTSTRAP_INSTALLER_REV` to its full SHA. Publish
the first tag’s verifier assets before merging the public installer PR.

Release jobs build the pinned Farview host and app alongside Droppass. The workflow's
macOS job uses the company Developer ID signing keychain and its
`AFK-Developer-ID-Keychain` notarization profile. The Droppass Developer ID
provisioning profile must authorize `D9AAN3VJK8.ai.droppass.vault` for the
keychain access group.

## Desktop updates

Installed desktop builds read `latest.json` and `latest.json.sig` from the
public repository’s latest release on startup and every six hours. The compiled release
public key verifies the manifest before its version or archive metadata is used. If a newer stable release has a matching
asset, Droppass asks before downloading. It verifies the byte length and
SHA-256, then opens the package in Finder or its containing directory on
Windows and Linux. Install from the downloaded package and reopen Droppass.

Set `DROPPASS_DISABLE_AUTO_UPDATE=1` to disable the periodic check.
