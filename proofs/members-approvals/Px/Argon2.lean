import PionLean.Sem.Rt
import Px.Base64
import Px.Crypto

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

/-- The entries of the code table that this package has. -/
def Px.argon2.codes : List (ClosId × (List Val → List Val → Expr)) :=
  []

/-- C can call these functions of the package by name. -/
def Px.argon2.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.argon2.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.argon2.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.argon2.start : PionM Unit := do
  Rt.init
  Px.base64.exports
  Px.crypto.exports
  Px.argon2.exports
  Px.base64.init
  Px.crypto.init
  Px.argon2.init
  Px.base64.threads
  Px.crypto.threads
  Px.argon2.threads
  pure ()

/-- The code table of that program. -/
def Px.argon2.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.base64.codes ++ Px.crypto.codes ++ Px.argon2.codes)
