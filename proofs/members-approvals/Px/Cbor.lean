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
def Px.cbor.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.cbor.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.cbor.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.cbor.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.cbor.start : PionM Unit := do
  Rt.init
  Px.cbor.exports
  Px.cbor.init
  Px.cbor.threads
  pure ()

/-- The code table of that program. -/
def Px.cbor.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.cbor.codes)
