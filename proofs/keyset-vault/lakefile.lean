import Lake
open Lake DSL

-- The manifest and semantics come from the same Pion checkout as the extractor.
require aeneas from "./.deps/aeneas"
require iris from git "https://github.com/leanprover-community/iris-lean" @ "v4.36.0" / "Iris"

package «pionlean» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]
  weakLeanArgs := #["-j", "1"]

lean_lib PionLean where
  srcDir := ".deps/pion"
lean_lib Pt where
  srcDir := ".deps/generated"
lean_lib Px where
  srcDir := ".deps/generated"

@[default_target] lean_lib DropPass where
  globs := #[.submodules `DropPass]
