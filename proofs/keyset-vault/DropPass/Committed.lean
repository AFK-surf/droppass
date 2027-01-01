import DropPass.Vault
open PionLean.Sem Pt.droppass_profile4 Px.droppass_profile4 Aeneas.Data.Coinductive
open Aeneas.Std hiding Str

namespace DropPass

/-!
Read the actual Pion map. Its contents live in the heap, so treating maps as
pure Lean functions (or comparing addresses) would miss which map was read.
-/
abbrev Refs := List (U64 × Str)
abbrev ReadResult := Sum (ClientWatermark × Addr) Profile4Error

theorem vis_cancel {α β : Type} {i : PionE.I} {k : PionE.O i → PionM α}
    {f g : α → PionM β} (eq : (ITree.vis i k).bind f = (ITree.vis i k).bind g) (x : PionE.O i) :
    (k x).bind f = (k x).bind g := by
  rw [PionLean.Sem.itree_vis_bind, PionLean.Sem.itree_vis_bind] at eq
  exact congrFun (eq_of_heq (vis_inj eq).2) x

theorem load_cancel {α β : Type} [Codec α] (atMap : Addr) (x : α) (f g : α → PionM β)
    (eq : (Rt.load α atMap >>= f) = (Rt.load α atMap >>= g)) : f x = g x := by
  change (Rt.load α atMap).bind f = (Rt.load α atMap).bind g at eq
  unfold Rt.load readM readE at eq
  rw [PionLean.Sem.itree_bind_assoc, PionLean.Sem.itree_bind_assoc] at eq
  have start := vis_cancel eq ()
  have finish := vis_cancel start (Codec.encode x)
  simp only [PionLean.Sem.itree_ret_bind, Codec.decode_encode] at finish
  exact finish

/-- Exactly one load from the specified map, followed by an immediate result
when that map contains `entries`. No directory scan or second read is allowed. -/
def Reads (program : PionM ReadResult) (atMap : Addr) (entries : Refs) (result : ReadResult) : Prop :=
  ∃ k : Refs → PionM ReadResult, program = (Rt.load Refs atMap >>= k) ∧ k entries = pure result

theorem reads_iff (atMap : Addr) (entries : Refs) (k : Refs → PionM ReadResult) (result : ReadResult) :
    Reads (Rt.load Refs atMap >>= k) atMap entries result ↔ k entries = pure result := by
  constructor
  · rintro ⟨g, same, ret⟩
    exact (load_cancel atMap entries k g same).trans ret
  · exact fun h => ⟨k, rfl, h⟩

theorem no_reads_on_error (error : Profile4Error) (atMap : Addr) (entries : Refs)
    (result : ReadResult) : ¬ Reads (pure (.inr error)) atMap entries result := by
  rintro ⟨k, eq, _⟩
  change ITree.ret (E := PionE) _ = (Rt.load Refs atMap).bind k at eq
  unfold Rt.load readM readE at eq
  rw [PionLean.Sem.itree_bind_assoc, PionLean.Sem.itree_vis_bind] at eq
  have bad := congrArg ITree.unfold eq
  simp only [PionLean.Sem.unfold_ret, PionLean.Sem.unfold_vis] at bad
  contradiction

theorem head_returns (w : ClientWatermark) (h : VaultHeadP4) :
    ∃ result, p4_accept_head w h = pure result := by
  unfold p4_accept_head P4_EMPTY_REFS_HASH
  repeat' first | split | exact ⟨_, rfl⟩ | simp only [pure_bind]

theorem object_match_iff (pinned after : ClientWatermark) (i high : U64) (ref : Option Str) (digest : Str) (raw returned : Addr) :
    p4_match_object pinned i high ref digest raw = pure (.inl (after, returned)) ↔
      pinned = after ∧ i ≠ 0#u64 ∧ i ≤ high ∧ ref = some digest ∧ raw = returned := by
  cases ref <;> simp [p4_match_object, ite_eq_iff, not_or]
  grind

theorem bind_ret {α : Type} (m : PionM α) : (m >>= ITree.ret) = m := bind_pure m

theorem ref_present {rows : Refs} {i : U64} {digest : Str}
    (found : Rt.Map.find rows i = some digest) : (i, digest) ∈ rows := by
  unfold Rt.Map.find at found
  obtain ⟨⟨k, d⟩, entry, rfl⟩ := Option.map_eq_some_iff.mp found
  have key := List.find?_some entry
  have same : k = i := (Rt.Map.keq_iff k i rfl).mp key
  subst k
  exact List.mem_of_find?_eq_some entry

/-- Both paths inspect exactly one index at the very head accepted by the
extracted watermark guard. Success identifies the buffer and the new pin. -/
theorem log_read_iff (before after : ClientWatermark) (head : VaultReadHeadP4)
    (seq : U64) (refs : Refs) (digest : Str) (raw returned : Addr) :
    Reads (p4_read_from_head before head (.Log seq) digest raw)
      head.log_refs refs (.inl (after, returned)) ↔
      p4_accept_head before head.summary = pure (.inl after) ∧ seq ≠ 0#u64 ∧
      seq ≤ head.summary.seq ∧ Rt.Map.find refs seq = some digest ∧ raw = returned := by
  obtain ⟨result, run⟩ := head_returns before head.summary
  cases result with
  | inr err =>
    simp [p4_read_from_head, run]
    exact no_reads_on_error err _ _ _
  | inl pin =>
    have load : p4_read_from_head before head (.Log seq) digest raw =
        (Rt.load Refs head.log_refs >>= fun rs =>
          p4_match_object pin seq head.summary.seq (Rt.Map.find rs seq) digest raw) := by
      simp [p4_read_from_head, run, Rt.Map.get, bind_assoc, bind_ret]
    rw [load, reads_iff, object_match_iff, run]
    simp

theorem staged_log_invisible (before after : ClientWatermark) (head : VaultReadHeadP4)
    (seq : U64) (refs : Refs) (digest : Str) (raw returned : Addr)
    (unpublished : Rt.Map.find refs seq ≠ some digest) :
    ¬ Reads (p4_read_from_head before head (.Log seq) digest raw)
      head.log_refs refs (.inl (after, returned)) :=
  fun ok => unpublished ((log_read_iff _ _ _ _ _ _ _ _).mp ok).2.2.2.1

theorem manifest_read_iff (before after : ClientWatermark) (head : VaultReadHeadP4)
    (rev : U64) (refs : Refs) (digest : Str) (raw returned : Addr) :
    Reads (p4_read_from_head before head (.Manifest rev) digest raw)
      head.manifest_refs refs (.inl (after, returned)) ↔
      p4_accept_head before head.summary = pure (.inl after) ∧ rev ≠ 0#u64 ∧
      rev ≤ head.summary.manifest_rev ∧ Rt.Map.find refs rev = some digest ∧ raw = returned := by
  obtain ⟨result, run⟩ := head_returns before head.summary
  cases result with
  | inr err =>
    simp [p4_read_from_head, run]
    exact no_reads_on_error err _ _ _
  | inl pin =>
    have load : p4_read_from_head before head (.Manifest rev) digest raw =
        (Rt.load Refs head.manifest_refs >>= fun rs =>
          p4_match_object pin rev head.summary.manifest_rev (Rt.Map.find rs rev) digest raw) := by
      simp [p4_read_from_head, run, Rt.Map.get, bind_assoc, bind_ret]
    rw [load, reads_iff, object_match_iff, run]
    simp

theorem staged_manifest_invisible (before after : ClientWatermark) (head : VaultReadHeadP4)
    (rev : U64) (refs : Refs) (digest : Str) (raw returned : Addr)
    (unpublished : Rt.Map.find refs rev ≠ some digest) :
    ¬ Reads (p4_read_from_head before head (.Manifest rev) digest raw)
      head.manifest_refs refs (.inl (after, returned)) :=
  fun ok => unpublished ((manifest_read_iff _ _ _ _ _ _ _ _).mp ok).2.2.2.1

/-- The digest is evaluated on the exact candidate buffer. The returned bytes
are pinned by a reference of the right kind. No collision assumption is used. -/
theorem committed_read_pinned {digest : Addr → Str} {before after : ClientWatermark}
    {head : VaultReadHeadP4} {logs manifests : Refs} {request : VaultObjectP4}
    {raw returned : Addr}
    (ok : Reads (p4_read_from_head before head request (digest raw) raw)
      (match request with | .Log _ => head.log_refs | .Manifest _ => head.manifest_refs)
      (match request with | .Log _ => logs | .Manifest _ => manifests)
      (.inl (after, returned))) :
    p4_accept_head before head.summary = pure (.inl after) ∧
    before.max_epoch ≤ after.max_epoch ∧ before.max_seq ≤ after.max_seq ∧ returned = raw ∧
    match request with
    | .Log seq => (seq, digest returned) ∈ logs
    | .Manifest rev => (rev, digest returned) ∈ manifests := by
  cases request with
  | Log s =>
    obtain ⟨pin, _, _, entry, rfl⟩ := (log_read_iff _ _ _ _ _ _ _ _).mp ok
    obtain ⟨seq, epoch, _⟩ := watermark_step (.head pin)
    exact ⟨pin, epoch, seq, rfl, ref_present entry⟩
  | Manifest r =>
    obtain ⟨pin, _, _, entry, rfl⟩ := (manifest_read_iff _ _ _ _ _ _ _ _).mp ok
    obtain ⟨seq, epoch, _⟩ := watermark_step (.head pin)
    exact ⟨pin, epoch, seq, rfl, ref_present entry⟩

end DropPass
