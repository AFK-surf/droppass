import DropPass.Aad
import DropPass.Upload

open PionLean.Sem Pt.droppass_profile4 Px.droppass_profile4
open Aeneas.Std hiding Str

namespace DropPass

/-- Public bytes signed by either recovery key. The encryption and signing
keys are resolved in the heap snapshot used to verify this message. -/
def statement (bytes : Addr → List U8) (k : AccountKeyset) (v : U64) : List U8 :=
  cborHead 4 7 ++ cborUInt 4#u64 (cborText k.sub (cborUInt v
    (cborBytes (bytes k.user_sign_pk) (cborBytes (bytes k.user_enc_pk)
      (cborText k.recovery_envelope.recovery_pub
        (cborBytes (bytes k.recovery_envelope.recovery_sign_pk) []))))))

theorem endorsement_encoding (bytes : Addr → List U8) (k : AccountKeyset)
    (v : U64) (wire : List U8) :
    Encoded (p4_endorsement_fields k.sub v k.user_sign_pk k.user_enc_pk
      k.recovery_envelope.recovery_pub k.recovery_envelope.recovery_sign_pk) wire bytes ↔
      statement bytes k v = wire := by
  rw [endorsement_layout]
  simp only [Encoded, array_fields, exists_eq_left']
  simp [cborArray, cborAtoms, statement]

def StatementFits (bytes : Addr → List U8) (k : AccountKeyset) : Prop :=
  Fits k.sub ∧ (bytes k.user_sign_pk).length < 2^64 ∧ (bytes k.user_enc_pk).length < 2^64 ∧
    Fits k.recovery_envelope.recovery_pub ∧ (bytes k.recovery_envelope.recovery_sign_pk).length < 2^64

/-- Two serialized endorsements can agree only on the same six inputs, even
when the messages were produced in distinct heaps. -/
theorem statement_injective {readA readB : Addr → List U8} {a b : AccountKeyset} {v w : U64}
    (ha : StatementFits readA a) (hb : StatementFits readB b)
    (eq : statement readA a v = statement readB b w) :
    a.sub = b.sub ∧ v = w ∧
    readA a.user_sign_pk = readB b.user_sign_pk ∧ readA a.user_enc_pk = readB b.user_enc_pk ∧
    a.recovery_envelope.recovery_pub = b.recovery_envelope.recovery_pub ∧
    readA a.recovery_envelope.recovery_sign_pk = readB b.recovery_envelope.recovery_sign_pk := by
  obtain ⟨subA, signA, encA, pubA, recA⟩ := ha
  obtain ⟨subB, signB, encB, pubB, recB⟩ := hb
  unfold statement at eq
  obtain ⟨_, tail⟩ := cborUInt_cancel (List.append_cancel_left eq)
  obtain ⟨sub, tail⟩ := cborText_cancel subA subB tail
  obtain ⟨version, tail⟩ := cborUInt_cancel tail
  obtain ⟨sign, tail⟩ := cborBytes_cancel signA signB tail
  obtain ⟨enc, tail⟩ := cborBytes_cancel encA encB tail
  obtain ⟨pub, tail⟩ := cborText_cancel pubA pubB tail
  exact ⟨sub, version, sign, enc, pub, (cborBytes_cancel recA recB tail).1⟩

end DropPass
