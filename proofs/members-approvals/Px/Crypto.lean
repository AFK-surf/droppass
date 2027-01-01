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
def Px.crypto.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.crypto.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.crypto.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.crypto.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.crypto.start : PionM Unit := do
  Rt.init
  Px.crypto.exports
  Px.crypto.init
  Px.crypto.threads
  pure ()

/-- The code table of that program. -/
def Px.crypto.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.crypto.codes)
