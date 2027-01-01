import PionLean.Sem.Rt
import Px.Base64
import Px.Cbor
import Px.Crypto
import Px.Argon2
import Px.Sha3
import Px.Mldsa87
import Px.MlkemCore
import Px.Mlkem768
import Px.DroppassProfile4.M0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

/-- The entries of the code table that this package has. -/
def Px.droppass_profile4.codes : List (ClosId × (List Val → List Val → Expr)) :=
  Px.droppass_profile4.«codes 0»

/-- C can call these functions of the package by name. -/
def Px.droppass_profile4.exports : PionM Unit := do
  pure ()

/-- Makes the constants of the package. -/
def Px.droppass_profile4.init : PionM Unit := do
  pure ()

/-- C can call these from threads of its own. -/
def Px.droppass_profile4.threads : PionM Unit := do
  pure ()

/-- What runs before `main` in a program whose main package this is. -/
def Px.droppass_profile4.start : PionM Unit := do
  Rt.init
  Px.base64.exports
  Px.cbor.exports
  Px.crypto.exports
  Px.argon2.exports
  Px.sha3.exports
  Px.mldsa87.exports
  Px.mlkem_core.exports
  Px.mlkem768.exports
  Px.droppass_profile4.exports
  Px.base64.init
  Px.cbor.init
  Px.crypto.init
  Px.argon2.init
  Px.sha3.init
  Px.mldsa87.init
  Px.mlkem_core.init
  Px.mlkem768.init
  Px.droppass_profile4.init
  Px.base64.threads
  Px.cbor.threads
  Px.crypto.threads
  Px.argon2.threads
  Px.sha3.threads
  Px.mldsa87.threads
  Px.mlkem_core.threads
  Px.mlkem768.threads
  Px.droppass_profile4.threads
  pure ()

/-- The code table of that program. -/
def Px.droppass_profile4.table : CodeTable :=
  Rt.tableOf (Rt.codes ++ Px.base64.codes ++ Px.cbor.codes ++ Px.crypto.codes ++ Px.argon2.codes ++ Px.sha3.codes ++ Px.mldsa87.codes ++ Px.mlkem_core.codes ++ Px.mlkem768.codes ++ Px.droppass_profile4.codes)
