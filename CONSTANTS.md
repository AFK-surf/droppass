# Constants register

| Name | Value | Definition | Necessity | Choice and source |
| --- | --- | --- | --- | --- |
| Pion revision | `0fdfa5699427b3e9aaa39ac91f7d421e529d51b0` | [ci.yml:12](.github/workflows/ci.yml#L12) | Reproducible frontend/compiler ABI. | Revision pinned by [Invar CI](https://github.com/AFK-surf/invar/blob/313ae6eeb2f27c25ee996382a5aec0f716debadd/.github/workflows/ci.yml). |
| CI image | `ubuntu-24.04` | [ci.yml:16](.github/workflows/ci.yml#L16) | The bootstrap script targets Linux x86-64 and requires a C toolchain. | GitHub-hosted Linux image used by the reference Invar Linux CI. |
| CI deadline | 3 minutes | [ci.yml:17](.github/workflows/ci.yml#L17) | Bounds resource use and enforces the delivery budget. | Pion project CI rule for all consumers. |
| Slow CI notice | 60 seconds | [ci.yml:48](.github/workflows/ci.yml#L48) | Highlights slowdowns before CI reaches the deadline. | Pion project CI rule for all consumers. |
| Bootstrap target and linker | `amd64_sysv` and system linker | [bootstrap-pion.sh:26](scripts/bootstrap-pion.sh#L26), [bootstrap-pion.sh:31](scripts/bootstrap-pion.sh#L31) | Emits seed code for the CI host and keeps link behavior stable. | Invar Linux bootstrap. |
| Initial core version | `0.1.0` | [core manifest:3](packages/core/pion.toml#L3) | Required manifest identity. | Initial pre-release package version, with no compatibility claim. |

No runtime limits are implemented in the foundation. Authorization reuse and auto-lock will carry the old visible options (5 min, 15 min, 1 hour, Never) and default (5 min) into the implementing PRs. Their implementations and source lines are recorded here when introduced.
