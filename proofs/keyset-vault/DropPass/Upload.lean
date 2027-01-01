import DropPass.Basic
open PionLean.Sem Pt.cbor Pt.droppass_profile4 Px.droppass_profile4
open Aeneas.Std hiding Str

namespace DropPass

/-!
These are exhaustive constructor equations for the extracted types. A new
field, including in either nested envelope or its box, breaks the equation.
The array lemmas also fix the exact wire projection consumed by the serializer.
They make no secrecy claim about arbitrary user-provided strings or ciphertext.
-/

theorem upload_schema (k : AccountKeyset) :
    k = AccountKeyset.mk k.version k.sub k.key_version k.user_enc_pk k.user_sign_pk
      k.recovery_envelope k.device_envelopes k.updated_by_device k.signature := rfl

theorem recovery_schema (r : RecoveryEnvelope) :
    r = RecoveryEnvelope.mk r.recovery_pub r.sealed_root r.recovery_sign_pk
      r.recovery_endorsement r.endorsed_key_version r.transfer_authorization := rfl

theorem device_schema (d : DeviceEnvelope) :
    d = DeviceEnvelope.mk d.device_id d.device_enc_pk_hash d.wrapped_root := rfl

theorem box_schema (b : HybridBox) :
    b = HybridBox.mk b.responder_share b.nonce b.ciphertext := rfl

theorem keyset_body_layout (k : AccountKeyset) (recovery devices : Arr CborValue) :
    p4_keyset_fields k recovery devices false = Rt.Array.lit CborValue [
      .Unsigned k.version, .Text k.sub, .Unsigned k.key_version, .Bytes k.user_enc_pk,
      .Bytes k.user_sign_pk, .Array_ recovery, .Array_ devices, .Text k.updated_by_device] := by
  simp [p4_keyset_fields]
  exact bind_pure _

/-- The signed upload appends just the user signature to the same eight
fields, with no additional read of any local password state. -/
theorem keyset_upload_layout (k : AccountKeyset) (recovery devices : Arr CborValue) :
    p4_keyset_fields k recovery devices true = (do
      let fields ← p4_keyset_fields k recovery devices false
      Rt.Array.push CborValue fields (.Bytes k.signature)
      pure fields) := by
  rw [keyset_body_layout]
  simp [p4_keyset_fields]

theorem device_layout (d : DeviceEnvelope) (wrapped : CborValue) :
    p4_device_fields d wrapped = Rt.Array.lit CborValue [
      .Text d.device_id, .Text d.device_enc_pk_hash, wrapped] := by
  simp [p4_device_fields]

theorem box_layout (b : HybridBox) :
    hybrid_box_value b = (do
      let fields ← Rt.Array.lit CborValue [.Bytes b.responder_share, .Bytes b.nonce, .Bytes b.ciphertext]
      pure (CborValue.Array_ fields)) := rfl

theorem recovery_layout (kv : U64) (r : RecoveryEnvelope) :
    p4_recovery_fields kv r = Rt.Array.lit CborValue (
      [.Text r.recovery_pub, .Text r.sealed_root, .Bytes r.recovery_sign_pk,
        .Bytes r.recovery_endorsement] ++
      match r.transfer_authorization with
      | some transfer => [.Unsigned r.endorsed_key_version, .Bytes transfer]
      | none => if r.endorsed_key_version = kv then [] else [.Unsigned r.endorsed_key_version]) := by
  cases h : r.transfer_authorization <;> by_cases same : r.endorsed_key_version = kv <;>
    simp [p4_recovery_fields, h, same] <;> exact bind_pure _

theorem endorsement_layout (sub : Str) (kv : U64) (sign enc : Addr) (pub : Str) (recKey : Addr) :
    p4_endorsement_fields sub kv sign enc pub recKey = Rt.Array.lit CborValue [
      .Unsigned 4#u64, .Text sub, .Unsigned kv, .Bytes sign, .Bytes enc, .Text pub, .Bytes recKey] := by
  simp [p4_endorsement_fields, PROFILE4_VERSION]

end DropPass
