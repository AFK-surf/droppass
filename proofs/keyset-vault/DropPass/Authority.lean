import DropPass.Keyset
import DropPass.Endorsement

open PionLean.Sem Pt.droppass_profile4 Px.droppass_profile4 Pt.cbor
open Aeneas.Std hiding Str

namespace DropPass

/-!
The client supplies a fixed view of the public byte buffers for this check.
Keys are compared by contents, even when two distinct allocations agree.
The recovery oracle receives the CBOR bytes of the extracted tuple.
See `endorsement_encoding` and `statement_injective`.
Neither oracle has any assumed computational security property.
-/
structure Oracle where
  bytes : Addr → List U8
  signed : AccountKeyset → Bool
  verifies : List U8 → List U8 → List U8 → Bool

noncomputable section

def signer (o : Oracle) (k : AccountKeyset) :=
  o.bytes k.recovery_envelope.recovery_sign_pk

def selfEndorsed (o : Oracle) (k : AccountKeyset) :=
  o.verifies (signer o k) (statement o.bytes k k.recovery_envelope.endorsed_key_version)
    (o.bytes k.recovery_envelope.recovery_endorsement)

def transfer (o : Oracle) (a b : AccountKeyset) : Bool :=
  if signer o a = signer o b then false
  else
    match b.recovery_envelope.transfer_authorization with
    | none => false
    | some sig => o.verifies (signer o a) (statement o.bytes b b.key_version) (o.bytes sig)

def proofs (o : Oracle) (k : AccountKeyset) :=
  (o.bytes k.recovery_envelope.recovery_endorsement,
    k.recovery_envelope.transfer_authorization.map o.bytes)

def checkedKeyset (o : Oracle) (k : AccountKeyset) :=
  p4_keyset_integrity k (o.signed k) (selfEndorsed o k)

/-- Successful composition of the extracted signature and update guards. -/
def Accepted (o : Oracle) (a b : AccountKeyset) : Prop :=
  ∃ check, checkedKeyset o b = pure check ∧
    p4_update_checked a b check
      (decide (o.bytes a.user_sign_pk = o.bytes b.user_sign_pk))
      (decide (o.bytes a.user_enc_pk = o.bytes b.user_enc_pk))
      (decide (signer o a = signer o b))
      (decide (proofs o a = proofs o b))
      (transfer o a b) = pure (.inl ())

def SameKeys (o : Oracle) (a b : AccountKeyset) : Prop :=
  o.bytes a.user_sign_pk = o.bytes b.user_sign_pk ∧
  o.bytes a.user_enc_pk = o.bytes b.user_enc_pk ∧
  signer o a = signer o b ∧
  b.recovery_envelope.recovery_pub = a.recovery_envelope.recovery_pub

def Carried (o : Oracle) (a b : AccountKeyset) : Prop :=
  b.key_version.val = a.key_version.val + 1 ∧ SameKeys o a b ∧
  b.recovery_envelope.endorsed_key_version = a.recovery_envelope.endorsed_key_version ∧
  b.recovery_envelope.sealed_root = a.recovery_envelope.sealed_root ∧
  proofs o a = proofs o b

theorem acceptance (o : Oracle) (a b : AccountKeyset) :
    Accepted o a b ↔
      checkedKeyset o b = pure (.inl ()) ∧ b.sub = a.sub ∧ a.key_version < b.key_version ∧
      (if b.recovery_envelope.endorsed_key_version = b.key_version then
        signer o a = signer o b ∨ transfer o a b = true
      else Carried o a b) := by
  simp only [Accepted, update_iff, decide_eq_true_eq, Carried, SameKeys, and_assoc]
  constructor
  · rintro ⟨check, ok, rfl, rest⟩
    exact ⟨ok, rest⟩
  · rintro ⟨ok, rest⟩
    exact ⟨_, ok, rfl, rest⟩

theorem activated_once (o : Oracle) (old : Option AccountKeyset) (k winner : AccountKeyset)
    (success : ∃ check, checkedKeyset o k = pure check ∧
      p4_activate_checked old k check = pure (.inl winner)) :
    old = none ∧ k = winner ∧ k.key_version.val = 1 ∧
    k.recovery_envelope.endorsed_key_version = k.key_version ∧
    o.signed k = true ∧ selfEndorsed o k = true := by
  obtain ⟨check, valid, ok⟩ := success
  obtain ⟨none, one, rfl, eq⟩ := (activation_iff _ _ _ _).mp ok
  obtain ⟨_, pos, le, signed, self⟩ := (integrity_iff _ _ _).mp valid
  refine ⟨none, eq, one, ?_, signed, self⟩
  have nonzero : k.recovery_envelope.endorsed_key_version.val ≠ 0 := by
    intro h
    exact pos (value_eq.mp h)
  apply value_eq.mp
  simp at le
  omega

theorem version_strict {o : Oracle} {a b : AccountKeyset} (ok : Accepted o a b) :
    b.sub = a.sub ∧ a.key_version < b.key_version ∧ o.signed b = true := by
  obtain ⟨checked, sub, lt, _⟩ := (acceptance _ _ _).mp ok
  exact ⟨sub, lt, ((integrity_iff _ _ _).mp checked).2.2.2.1⟩

theorem replay_rejected {o : Oracle} {a b : AccountKeyset}
    (old : b.key_version ≤ a.key_version) : ¬ Accepted o a b :=
  fun ok => not_lt_of_ge old (version_strict ok).2.1

/-- Authorization must be present in this upload. When the signer is
unchanged, the attached self-endorsement is the prior authorization. -/
def PriorApproval (o : Oracle) (a b : AccountKeyset) : Prop :=
  if signer o a = signer o b then
    o.verifies (signer o a) (statement o.bytes b b.key_version)
      (o.bytes b.recovery_envelope.recovery_endorsement) = true
  else
    ∃ sig, b.recovery_envelope.transfer_authorization = some sig ∧
      o.verifies (signer o a) (statement o.bytes b b.key_version) (o.bytes sig) = true

theorem fresh_approval {o : Oracle} {a b : AccountKeyset} (ok : Accepted o a b)
    (need : ¬ SameKeys o a b ∨ a.key_version.val + 1 < b.key_version.val) :
    b.recovery_envelope.endorsed_key_version = b.key_version ∧
    selfEndorsed o b = true ∧ PriorApproval o a b := by
  obtain ⟨checked, _, _, auth⟩ := (acceptance _ _ _).mp ok
  have self := ((integrity_iff _ _ _).mp checked).2.2.2.2
  split at auth
  · rename_i fresh
    refine ⟨fresh, self, ?_⟩
    unfold PriorApproval
    by_cases same : signer o a = signer o b
    · rw [ite_eq_left same, same, ← fresh]
      exact self
    · have prior := auth.resolve_left same
      unfold transfer at prior
      rw [ite_eq_right same] at prior ⊢
      split at prior
      · contradiction
      · rename_i sig supplied
        exact ⟨sig, supplied, prior⟩
  · obtain ⟨adjacent, unchanged, _⟩ := auth
    rcases need with changed | skipped
    · exact False.elim (changed unchanged)
    · omega

theorem old_device_signature_insufficient {o : Oracle} {a b : AccountKeyset}
    (changed : ¬ SameKeys o a b) (missing : ¬ PriorApproval o a b) :
    ¬ Accepted o a b :=
  fun ok => missing (fresh_approval ok (.inl changed)).2.2

theorem unendorsed_jump_rejected {o : Oracle} {a b : AccountKeyset}
    (gap : a.key_version.val + 1 < b.key_version.val)
    (missing : ¬ PriorApproval o a b) : ¬ Accepted o a b :=
  fun ok => missing (fresh_approval ok (.inr gap)).2.2

theorem transfer_requires_both {o : Oracle} {a b : AccountKeyset} (ok : Accepted o a b)
    (distinct : signer o a ≠ signer o b) :
    selfEndorsed o b = true ∧ transfer o a b = true ∧
    b.recovery_envelope.endorsed_key_version = b.key_version := by
  obtain ⟨fresh, self, _⟩ := fresh_approval ok (.inl fun same => distinct same.2.2.1)
  have auth := ((acceptance _ _ _).mp ok).2.2.2
  rw [ite_eq_left fresh] at auth
  exact ⟨self, auth.resolve_left distinct, fresh⟩

/-- No upper bound on the number of missed versions, including missed root
rotations. The device has either the original signer or its valid transfer. -/
theorem endorsed_catchup {o : Oracle} {a b : AccountKeyset}
    (valid : checkedKeyset o b = pure (.inl ())) (sub : b.sub = a.sub)
    (newer : a.key_version < b.key_version)
    (fresh : b.recovery_envelope.endorsed_key_version = b.key_version)
    (auth : signer o a = signer o b ∨ transfer o a b = true) : Accepted o a b :=
  (acceptance _ _ _).mpr ⟨valid, sub, newer, by rw [ite_eq_left fresh]; exact auth⟩

/-- Decryption must succeed. The two byte arrays represent the actual public
keys derived from its result. The expected signer comes from the local kit. -/
def Recovered (o : Oracle) (k : AccountKeyset) (expected enc sign : List U8) : Prop :=
  ∃ check, checkedKeyset o k = pure check ∧
    p4_recovery_access check (decide (signer o k = expected)) = pure (.inl ()) ∧
    p4_check_root_keys (decide (enc = o.bytes k.user_enc_pk))
      (decide (sign = o.bytes k.user_sign_pk)) = pure (.inl ())

theorem recovery_iff (o : Oracle) (k : AccountKeyset) (expected enc sign : List U8) :
    Recovered o k expected enc sign ↔
      checkedKeyset o k = pure (.inl ()) ∧ signer o k = expected ∧
      enc = o.bytes k.user_enc_pk ∧ sign = o.bytes k.user_sign_pk := by
  simp only [Recovered, recovery_access_iff, recovered_root_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨check, verified, ⟨rfl, identity⟩, keys⟩
    exact ⟨verified, identity, keys⟩
  · rintro ⟨verified, identity, keys⟩
    exact ⟨_, verified, ⟨rfl, identity⟩, keys⟩

theorem wrong_kit_rejected {o : Oracle} {k : AccountKeyset} {expected enc sign : List U8}
    (mismatch : signer o k ≠ expected) : ¬ Recovered o k expected enc sign :=
  fun ok => mismatch ((recovery_iff _ _ _ _ _).mp ok).2.1

theorem recovery_uses_endorsed_version {o : Oracle} {k : AccountKeyset} {expected enc sign : List U8}
    (ok : Recovered o k expected enc sign) :
    k.recovery_envelope.endorsed_key_version ≠ 0#u64 ∧
    k.recovery_envelope.endorsed_key_version ≤ k.key_version ∧
    o.verifies expected (statement o.bytes k k.recovery_envelope.endorsed_key_version)
      (o.bytes k.recovery_envelope.recovery_endorsement) = true := by
  obtain ⟨valid, rfl, _⟩ := (recovery_iff _ _ _ _ _).mp ok
  obtain ⟨_, pos, le, _, self⟩ := (integrity_iff _ _ _).mp valid
  exact ⟨pos, le, self⟩

theorem routine_edit_recoverable {o : Oracle} {a b : AccountKeyset} {expected enc sign : List U8}
    (ok : Accepted o a b) (same : SameKeys o a b)
    (before : Recovered o a expected enc sign) : Recovered o b expected enc sign := by
  obtain ⟨_, pin, encMatch, signMatch⟩ := (recovery_iff _ _ _ _ _).mp before
  exact (recovery_iff _ _ _ _ _).mpr ⟨((acceptance _ _ _).mp ok).1,
    same.2.2.1.symm.trans pin, encMatch.trans same.2.1, signMatch.trans same.1⟩

/-- Fix the 24-word kit. Opening the sealed root is an abstract function of
the associated context and ciphertext, followed by deriving its public keys. -/
abbrev OpenRoot := Str → U64 → Str → Str → Option (List U8 × List U8)

def CanRecover (openRoot : OpenRoot) (o : Oracle) (k : AccountKeyset) (expected : List U8) :=
  ∃ enc sign, openRoot k.sub k.recovery_envelope.endorsed_key_version
    k.recovery_envelope.recovery_pub k.recovery_envelope.sealed_root = some (enc, sign) ∧
    Recovered o k expected enc sign

theorem carried_envelope_still_opens {openRoot : OpenRoot} {o : Oracle}
    {a b : AccountKeyset} {expected : List U8}
    (ok : Accepted o a b) (carried : b.recovery_envelope.endorsed_key_version ≠ b.key_version)
    (before : CanRecover openRoot o a expected) : CanRecover openRoot o b expected := by
  obtain ⟨_, sub, _, changes⟩ := (acceptance _ _ _).mp ok
  rw [ite_eq_right carried] at changes
  obtain ⟨_, same, version, sealedRoot, _⟩ := changes
  obtain ⟨enc, sign, opened, valid⟩ := before
  refine ⟨enc, sign, ?_, routine_edit_recoverable ok same valid⟩
  rw [sub, version, same.2.2.2, sealedRoot]
  exact opened

end
end DropPass
