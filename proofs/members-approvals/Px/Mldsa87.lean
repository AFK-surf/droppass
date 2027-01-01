import PionLean.Sem.Rt
import Px.Crypto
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
def Px.mldsa87.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.mldsa87.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.mldsa87.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.mldsa87.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.mldsa87.start : PionM Unit := do
  Rt.init
  Px.crypto.exports
  Px.sha3.exports
  Px.mldsa87.exports
  Px.crypto.init
  Px.sha3.init
  Px.mldsa87.init
  Px.crypto.threads
  Px.sha3.threads
  Px.mldsa87.threads
  pure ()

/-- The code table of that program. -/
def Px.mldsa87.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.crypto.codes ++ Px.sha3.codes ++ Px.mldsa87.codes)
