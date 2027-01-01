import PionLean.Sem.Rt

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

/-- The entries of the code table that this package has. -/
def Px.sha3.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.sha3.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.sha3.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.sha3.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.sha3.start : PionM Unit := do
  Rt.init
  Px.sha3.exports
  Px.sha3.init
  Px.sha3.threads
  pure ()

/-- The code table of that program. -/
def Px.sha3.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.sha3.codes)
