import DropPass.Upload
open PionLean.Sem Pt.droppass_profile4 Px.droppass_profile4
open Aeneas.Std hiding Str

namespace DropPass

abbrev Verification := Sum Unit Profile4Error

theorem integrity_iff (k : AccountKeyset) (signed endorsed : Bool) :
    p4_keyset_integrity k signed endorsed = pure (.inl ()) ↔
      k.version.val = 4 ∧ k.recovery_envelope.endorsed_key_version ≠ 0#u64 ∧
      k.recovery_envelope.endorsed_key_version ≤ k.key_version ∧
      signed = true ∧ endorsed = true := by
  simp [p4_keyset_integrity, PROFILE4_VERSION, ite_eq_iff, not_or, and_assoc]

theorem activation_iff (old : Option AccountKeyset) (k accepted : AccountKeyset)
    (checked : Verification) :
    p4_activate_checked old k checked = pure (.inl accepted) ↔
      old = none ∧ k.key_version.val = 1 ∧ checked = .inl () ∧ k = accepted := by
  cases old <;> cases checked <;> simp [p4_activate_checked, ite_eq_iff]

theorem activation_unique (old k : AccountKeyset) (checked : Verification) :
    p4_activate_checked (some old) k checked = pure (.inr .VersionConflict) := by
  simp [p4_activate_checked]

theorem recovery_access_iff (checked : Verification) (matchesKey : Bool) :
    p4_recovery_access checked matchesKey = pure (.inl ()) ↔
      checked = .inl () ∧ matchesKey = true := by
  cases checked <;> simp [p4_recovery_access]

theorem recovered_root_iff (enc sign : Bool) :
    p4_check_root_keys enc sign = pure (.inl ()) ↔ enc = true ∧ sign = true := by
  simp [p4_check_root_keys, not_or]

theorem update_iff (a b : AccountKeyset) (checked : Verification)
    (sign enc signer proofs transfer : Bool) :
    p4_update_checked a b checked sign enc signer proofs transfer = pure (.inl ()) ↔
      checked = .inl () ∧ b.sub = a.sub ∧ a.key_version < b.key_version ∧
      (if b.recovery_envelope.endorsed_key_version = b.key_version then
        signer = true ∨ transfer = true
      else
        b.key_version.val = a.key_version.val + 1 ∧
        sign = true ∧ enc = true ∧ signer = true ∧
        b.recovery_envelope.recovery_pub = a.recovery_envelope.recovery_pub ∧
        b.recovery_envelope.endorsed_key_version = a.recovery_envelope.endorsed_key_version ∧
        b.recovery_envelope.sealed_root = a.recovery_envelope.sealed_root ∧ proofs = true) := by
  cases checked with
  | inr => simp [p4_update_checked]
  | inl =>
    have ha : a.key_version.val < 2^64 := a.key_version.bv.isLt
    have hb : b.key_version.val < 2^64 := b.key_version.bv.isLt
    by_cases fresh : b.recovery_envelope.endorsed_key_version = b.key_version
    · simp [p4_update_checked, fresh, ite_eq_iff, not_and]
      grind
    · simp [p4_update_checked, fresh, ite_eq_iff, not_or, and_assoc]
      rw [U64.size_eq]
      grind

end DropPass
