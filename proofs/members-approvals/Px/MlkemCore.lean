import PionLean.Sem.Rt
import Px.Sha3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

/-- The entries of the code table that this package has. -/
def Px.mlkem_core.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.mlkem_core.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.mlkem_core.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.mlkem_core.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.mlkem_core.start : PionM Unit := do
  Rt.init
  Px.sha3.exports
  Px.mlkem_core.exports
  Px.sha3.init
  Px.mlkem_core.init
  Px.sha3.threads
  Px.mlkem_core.threads
  pure ()

/-- The code table of that program. -/
def Px.mlkem_core.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.sha3.codes ++ Px.mlkem_core.codes)
