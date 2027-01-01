import DropPass.Cbor
open PionLean.Sem Px.droppass_profile4 Pt.cbor Aeneas.Data.Coinductive
open Aeneas.Std hiding Str

namespace DropPass

/-- The first heap event of an array literal uniquely fixes all its fields. -/
theorem array_fields {α : Type} [Codec α] (xs ys : List α) :
    Rt.Array.lit α xs = Rt.Array.lit α ys ↔ xs = ys := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  have lit (vs : List α) : Rt.Array.lit α vs =
      ITree.vis (E := PionE) (.alloc (Codec.encode vs)) (fun l => ITree.ret ⟨l⟩) := by
    unfold Rt.Array.lit Rt.alloc allocM
    rw [show ∀ {α β : Type} (m : PionM α) (f : α → PionM β), (m >>= f) = m.bind f from
      fun _ _ => rfl]
    rw [PionLean.Sem.itree_vis_bind]
    simp only [PionLean.Sem.itree_ret_bind]
    rfl
  rw [lit, lit] at h
  have he := vis_inj_effect h
  injection he with enc
  exact Codec.encode_inj enc

/-- Exact inputs to the canonical CBOR encoder, including the version word. -/
def aadFields (v : Str) (e : U64) (i f : Str) (r : U64) (del : Bool) : List CborValue :=
  [.Unsigned 4#u64, .Text v, .Unsigned e, .Text i, .Text f, .Unsigned r] ++
    if del then [.Text (Str.lit "tombstone")] else []

theorem aad_layout (v : Str) (e : U64) (i f : Str) (r : U64) (del : Bool) :
    p4_aad_fields v e i f r del = Rt.Array.lit CborValue (aadFields v e i f r del) := by
  cases del <;> simp [p4_aad_fields, PROFILE4_VERSION, aadFields] <;> exact bind_pure _

theorem aad_fields_injective (v w : Str) (e d : U64) (i j f g : Str) (r s : U64) (a b : Bool) :
    p4_aad_fields v e i f r a = p4_aad_fields w d j g s b ↔
      a = b ∧ v = w ∧ e = d ∧ i = j ∧ f = g ∧ r = s := by
  rw [aad_layout, aad_layout, array_fields]
  cases a <;> cases b <;> simp [aadFields]

/-- A wire value is the deterministic CBOR encoding of the array allocated
by the extracted constructor. No injectivity property of CBOR is assumed. -/
def Encoded (app : PionM Addr) (wire : List U8) (bytes : Addr → List U8 := fun _ => []) : Prop :=
  ∃ fields, app = Rt.Array.lit CborValue fields ∧ cborArray bytes fields = some wire

def aadBytes (v : Str) (e : U64) (i f : Str) (r : U64) (del : Bool) : List U8 :=
  cborHead 4 (if del then 7 else 6) ++
    cborUInt 4#u64 (cborText v (cborUInt e (cborText i (cborText f (cborUInt r
      (if del then cborText (Str.lit "tombstone") [] else []))))))

theorem aad_encoding (v : Str) (e : U64) (i f : Str) (r : U64) (del : Bool) (wire : List U8) :
    Encoded (p4_aad_fields v e i f r del) wire ↔ aadBytes v e i f r del = wire := by
  rw [aad_layout]
  simp only [Encoded, array_fields, exists_eq_left']
  cases del <;> simp [cborArray, aadFields, cborAtoms, aadBytes]

/-- Pion uses signed 32-bit byte lengths. The proof needs only the much
weaker bound of a representable CBOR text length. -/
def Fits (s : Str) := s.bytes.length < 2^64

theorem aad_bytes_injective {v w : Str} {e d : U64} {i j f g : Str}
    {r s : U64} {a b : Bool} {wire : List U8}
    (hv : Fits v) (hw : Fits w) (hi : Fits i) (hj : Fits j) (hf : Fits f) (hg : Fits g)
    (left : Encoded (p4_aad_fields v e i f r a) wire)
    (right : Encoded (p4_aad_fields w d j g s b) wire) :
    a = b ∧ v = w ∧ e = d ∧ i = j ∧ f = g ∧ r = s := by
  rw [aad_encoding] at left right
  obtain ⟨tag, body⟩ := cborHead_cancel 4 (if a then 7 else 6) (if b then 7 else 6)
    _ _ (by decide) (by split <;> decide) (by split <;> decide) (left.trans right.symm)
  have ab : a = b := by cases a <;> cases b <;> simp at tag ⊢
  obtain ⟨_, rest⟩ := cborUInt_cancel body
  obtain ⟨vault, rest⟩ := cborText_cancel hv hw rest
  obtain ⟨epoch, rest⟩ := cborUInt_cancel rest
  obtain ⟨item, rest⟩ := cborText_cancel hi hj rest
  obtain ⟨field, rest⟩ := cborText_cancel hf hg rest
  exact ⟨ab, vault, epoch, item, field, (cborUInt_cancel rest).1⟩

theorem aad_domains_disjoint (v w : Str) (e d : U64) (i j f g : Str)
    (r s : U64) (wire : List U8)
    (live : Encoded (p4_aad_fields v e i f r false) wire) :
    ¬ Encoded (p4_aad_fields w d j g s true) wire := by
  intro tomb
  rw [aad_encoding] at live tomb
  have tag := (cborHead_cancel 4 6 7 _ _ (by decide) (by decide) (by decide)
    (live.trans tomb.symm)).1
  contradiction

end DropPass
