# droppass

Local-first credential vault for AI agents. Rewrite on Pion + Invar + Gleam + beamc.

- [Design and delivery sequence](DESIGN.md)
- [Constants register](CONSTANTS.md)
- [Installation and releases](docs/release.md)
- [Server deployment](server/DEPLOY.md)
- [Landing page comparisons](docs/landing-page/README.md)
- [Legacy UI reference captures](docs/ui-baseline/README.md)
- [Provider authentication comparisons](docs/provider-auth/README.md)

With the compiler revision listed in the CI workflow, run `pionc check packages/core` and `pionc check --target wasm32 packages/core`. On the CI Linux target, `bash scripts/bootstrap-pion.sh <pion-checkout>` builds that toolchain from its seed when the cache is empty.
