import Lake
open Lake DSL

require aeneas from "./.deps/aeneas"
require iris from git "https://github.com/leanprover-community/iris-lean" @ "v4.36.0" / "Iris"

package «droppass_members_approvals» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

@[default_target] lean_lib PionLean

lean_lib Pt where
  globs := #[.submodules `Pt]

lean_lib Px where
  globs := #[.submodules `Px]

lean_lib Models where
  globs := #[.submodules `Models]

lean_lib DropPassProofs where
  globs := #[.submodules `DropPassProofs]
