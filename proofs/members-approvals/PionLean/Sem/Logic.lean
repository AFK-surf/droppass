/-
Iris separation logic for Pion's operational semantics.
Uses only built-in Iris ghost maps (`GhostMapG`) and exclusive tokens (`TokenG`)
with zero custom CMRAs:
- `l ↦{dq} v` / `l ↦ v` track unexposed heap cells (`heapName ↪◯MAP[l]{dq} (.unexposed v)`).
- `exposed l sh` is a persistent assertion for C-exposed cells with relational
  shape `sh : ShapeRel` (`ShapeRel.IsPreorder sh`), paired with splittable
  fractional access permission `exAcc l dq v0` (`heapName ↪◯MAP[l]{dq} (.exposed v0)`),
  tracking a baseline value `v0` such that `sh v0 c.val`. By transitivity of `sh`,
  `exAcc l dq v0` stays valid across arbitrary C mutations, reading yields `v` with
  `sh v0 v`, and Pion's own writes (`write`, `atomicWrite`, `cas`, `rmw`) update
  `exAcc l (.own 1) v0` to `exAcc l (.own 1) v_new` without checking `sh`
  (only checking `allExposed v_new.locs`).
- Re-exposing an already-exposed cell is a no-op that preserves `exposed l sh`.
- `traceIs t` is an exclusive assertion for `PionState.trace` (recording `.call`
  with unexposed lent buffer contents at entry, `.ret` with unexposed lent buffer
  contents at return, and `.abort`). Exposed cell contents are NOT recorded in
  `trace` because foreign C threads may mutate exposed cells at any time.
- `extStart` and `extRet` are single atomic steps, enabling trace invariants to
  be opened around external calls even when synchronous callbacks perform nested IO.
- One-shot `lend` buffers accept BOTH unexposed cells (`LendPre.unexposed`) and
  already-exposed cells (`LendPre.exposed`), keeping `(lend.map LendSpec.loc).Nodup`.
- `tidToken t` / `tidOwned t dq` track allocated Pion thread IDs (main = `0`,
  spawned threads = fresh even IDs `2, 4, ...`; `#any_thread` C callbacks receive
  arbitrary odd IDs `cTid % 2 = 1`).
- `cbRegistryTid N P` (and main-thread specialization `cbRegistry N P`) governs
  synchronous callbacks inheriting caller thread ID `t`, while `#any_thread`
  callbacks (`anyThread = true`) fork a driver that may invoke them concurrently
  with any odd `cTid % 2 = 1`.
- `panicE msg` is proved `NotStuck` in `WP` (`wp_panic`), while `TWP` rules out
  both panics and divergence.
-/

import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.Lifting
import Iris.ProgramLogic.TotalLifting
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.Token
import Iris.Instances.Lib.Invariants
import Iris.ProofMode
import PionLean.Sem.Lang

namespace PionLean.Sem

open Aeneas.Data.Coinductive
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.ProgramLogic.Language Iris.ProgramLogic.Language.Notation
open Iris.Std Iris.Algebra

/-! ## 1. Logical heap slots, active reader-count helper & finite-map utilities -/

/-- Logical value stored in the heap/read/write ghost maps:
    - `.unexposed v`: cell is unexposed and holds exact value `v`.
    - `.exposed v0`: cell is exposed to C and its physical value `c.val` satisfies
      `c.shape v0 c.val` (invariant across C mutations by transitivity of `c.shape`,
      and updated to `.exposed v'` whenever Pion writes `v'`). -/
inductive HeapSlot : Type 0 where
  | unexposed (v : Val)
  | exposed (v0 : Val)

/-- Count active non-atomic readers of location `l` in the reader-receipt map `rmap`. -/
def readCount (rmap : PionMapF (Loc × DFrac × HeapSlot)) (l : Loc) : Nat :=
  (rmap.toList.filter (fun kv => kv.2.1 == l)).length

theorem readCount_empty (l : Loc) : readCount ∅ l = 0 := by
  unfold readCount; rfl

private theorem pionMap_toList_nodup {V : Type 0} (m : PionMapF V) : m.toList.Nodup :=
  m.distinct_keys_toList.imp (fun hne heq => by subst heq; simp at hne)

theorem toList_insert_perm {V : Type 0} (m : PionMapF V) (k : Nat) (v : V)
    (hnone : Iris.Std.get? m k = none) :
    (Iris.Std.insert m k v).toList.Perm ((k, v) :: m.toList) := by
  have hnd1 : (Iris.Std.insert m k v).toList.Nodup :=
    pionMap_toList_nodup (Iris.Std.insert m k v)
  have hnd2 : ((k, v) :: m.toList).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, pionMap_toList_nodup m⟩
    intro hmem
    have hget := (LawfulFiniteMap.toList_get (m := m)).mp hmem
    rw [hnone] at hget; cases hget
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro ⟨k', v'⟩
  have h1 : (k', v') ∈ (Iris.Std.insert m k v).toList ↔
      Iris.Std.get? (Iris.Std.insert m k v) k' = some v' :=
    LawfulFiniteMap.toList_get (m := Iris.Std.insert m k v)
  have h2 : (k', v') ∈ m.toList ↔ Iris.Std.get? m k' = some v' :=
    LawfulFiniteMap.toList_get (m := m)
  rw [h1, List.mem_cons, h2]
  by_cases hkk : k' = k
  · subst hkk
    rw [LawfulPartialMap.get?_insert_eq rfl, hnone]
    constructor
    · intro h; cases h; left; rfl
    · rintro (h | h)
      · cases h; rfl
      · cases h
  · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hkk)]
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · cases h; exact (hkk rfl).elim
      · exact h

theorem toList_delete_perm {V : Type 0} (m : PionMapF V) (k : Nat) (v : V)
    (hget : Iris.Std.get? m k = some v) :
    m.toList.Perm ((k, v) :: (Iris.Std.delete m k).toList) := by
  have hnd1 : m.toList.Nodup := pionMap_toList_nodup m
  have hnd2 : ((k, v) :: (Iris.Std.delete m k).toList).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, pionMap_toList_nodup (Iris.Std.delete m k)⟩
    intro hmem
    have hg := (LawfulFiniteMap.toList_get (m := Iris.Std.delete m k)).mp hmem
    rw [LawfulPartialMap.get?_delete_eq rfl] at hg; cases hg
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro ⟨k', v'⟩
  have h1 : (k', v') ∈ m.toList ↔ Iris.Std.get? m k' = some v' :=
    LawfulFiniteMap.toList_get (m := m)
  have h2 : (k', v') ∈ (Iris.Std.delete m k).toList ↔
      Iris.Std.get? (Iris.Std.delete m k) k' = some v' :=
    LawfulFiniteMap.toList_get (m := Iris.Std.delete m k)
  rw [h1, List.mem_cons, h2]
  by_cases hkk : k' = k
  · subst hkk
    rw [hget, LawfulPartialMap.get?_delete_eq rfl]
    constructor
    · intro h; cases h; left; rfl
    · rintro (h | h)
      · cases h; rfl
      · cases h
  · rw [LawfulPartialMap.get?_delete_ne (Ne.symm hkk)]
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · cases h; exact (hkk rfl).elim
      · exact h

theorem readCount_insert_eq (rmap : PionMapF (Loc × DFrac × HeapSlot)) (rid : Nat)
    (hnone : Iris.Std.get? rmap rid = none) (l : Loc) (dq : DFrac) (ov : HeapSlot) :
    readCount (Iris.Std.insert rmap rid (l, dq, ov)) l = readCount rmap l + 1 := by
  unfold readCount
  have hp := (toList_insert_perm rmap rid (l, dq, ov) hnone).filter (fun kv => kv.2.1 == l)
  rw [hp.length_eq]
  simp

theorem readCount_insert_ne (rmap : PionMapF (Loc × DFrac × HeapSlot)) (rid : Nat)
    (hnone : Iris.Std.get? rmap rid = none) (l l' : Loc) (hne : l ≠ l')
    (dq : DFrac) (ov : HeapSlot) :
    readCount (Iris.Std.insert rmap rid (l, dq, ov)) l' = readCount rmap l' := by
  unfold readCount
  have hp := (toList_insert_perm rmap rid (l, dq, ov) hnone).filter (fun kv => kv.2.1 == l')
  rw [hp.length_eq]
  have hbeq : (l == l') = false := beq_false_of_ne hne
  simp [hbeq]

theorem readCount_delete_eq (rmap : PionMapF (Loc × DFrac × HeapSlot)) (rid : Nat)
    (l : Loc) (dq : DFrac) (ov : HeapSlot)
    (hget : Iris.Std.get? rmap rid = some (l, dq, ov)) :
    readCount rmap l = readCount (Iris.Std.delete rmap rid) l + 1 := by
  unfold readCount
  have hp := (toList_delete_perm rmap rid (l, dq, ov) hget).filter (fun kv => kv.2.1 == l)
  rw [hp.length_eq]
  simp

theorem readCount_delete_ne (rmap : PionMapF (Loc × DFrac × HeapSlot)) (rid : Nat)
    (l l' : Loc) (hne : l ≠ l') (dq : DFrac) (ov : HeapSlot)
    (hget : Iris.Std.get? rmap rid = some (l, dq, ov)) :
    readCount rmap l' = readCount (Iris.Std.delete rmap rid) l' := by
  unfold readCount
  have hp := (toList_delete_perm rmap rid (l, dq, ov) hget).filter (fun kv => kv.2.1 == l')
  rw [hp.length_eq]
  have hbeq : (l == l') = false := beq_false_of_ne hne
  simp [hbeq]

theorem exists_mem_of_readCount_pos (rmap : PionMapF (Loc × DFrac × HeapSlot)) (l : Loc)
    (hpos : 0 < readCount rmap l) :
    ∃ rid dq ov, Iris.Std.get? rmap rid = some (l, dq, ov) := by
  unfold readCount at hpos
  cases hf : rmap.toList.filter (fun kv => kv.2.1 == l) with
  | nil => rw [hf] at hpos; cases hpos
  | cons kv tl =>
    have hmem : kv ∈ rmap.toList.filter (fun kv => kv.2.1 == l) := by
      rw [hf]; exact List.mem_cons_self ..
    obtain ⟨hmem_list, hbeq⟩ := List.mem_filter.mp hmem
    have hl : kv.2.1 = l := eq_of_beq hbeq
    have hget := (LawfulFiniteMap.toList_get (m := rmap)).mp hmem_list
    refine ⟨kv.1, kv.2.2.1, kv.2.2.2, ?_⟩
    rcases kv with ⟨rid, l', dq, ov⟩
    dsimp only at hl hget
    subst hl
    exact hget

/-- Insert every `(l, v)` pair from `entries` into a `PionMapF`. -/
def insertMany {V : Type 0} (m : PionMapF V) (entries : List (Loc × V)) : PionMapF V :=
  entries.foldl (fun acc kv => Iris.Std.insert acc kv.1 kv.2) m

theorem get?_insertMany_not_mem {V : Type 0} (m : PionMapF V) (entries : List (Loc × V)) (l : Loc)
    (hnot : l ∉ entries.map Prod.fst) :
    Iris.Std.get? (insertMany m entries) l = Iris.Std.get? m l := by
  unfold insertMany
  induction entries generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.foldl_cons]
    rw [ih _ hnot.2, LawfulPartialMap.get?_insert_ne (Ne.symm hnot.1)]

theorem get?_insertMany_mem {V : Type 0} (m : PionMapF V) (entries : List (Loc × V))
    (hnd : (entries.map Prod.fst).Nodup) {l : Loc} {v : V} (hmem : (l, v) ∈ entries) :
    Iris.Std.get? (insertMany m entries) l = some v := by
  unfold insertMany
  induction entries generalizing m with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact (get?_insertMany_not_mem _ tl l hnd.1).trans (LawfulPartialMap.get?_insert_eq rfl)
    · exact ih _ hnd.2 htl

/-- Finite list of `(l, val, shape)` triples newly allocated by C in `h2` compared to `h1`. -/
def newExposedList (h1 h2 : PionMapF Cell) : List (Loc × Val × ShapeRel) :=
  (h2.toList.filter (fun kv => (Iris.Std.get? h1 kv.1).isNone)).map (fun kv => (kv.1, kv.2.val, kv.2.shape))

theorem newExposedList_nodup (h1 h2 : PionMapF Cell) :
    ((newExposedList h1 h2).map Prod.fst).Nodup := by
  unfold newExposedList
  have hmap : ((h2.toList.filter (fun kv => (Iris.Std.get? h1 kv.1).isNone)).map
      (fun kv => (kv.1, kv.2.val, kv.2.shape))).map Prod.fst =
      (h2.toList.filter (fun kv => (Iris.Std.get? h1 kv.1).isNone)).map Prod.fst := by
    simp [List.map_map]
  rw [hmap]
  have hnd : (h2.toList.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (h2.distinct_keys_toList.imp (fun hne heq => by rw [heq] at hne; simp at hne))
  have hsub : List.Sublist
      ((h2.toList.filter (fun kv => (Iris.Std.get? h1 kv.1).isNone)).map Prod.fst)
      (h2.toList.map Prod.fst) :=
    List.Sublist.map Prod.fst (List.filter_sublist)
  exact hnd.sublist hsub

theorem mem_newExposedList_iff (h1 h2 : PionMapF Cell) (l : Loc) (v : Val) (sh : ShapeRel) :
    (l, v, sh) ∈ newExposedList h1 h2 ↔
      Iris.Std.get? h1 l = none ∧ ∃ c2 : Cell, Iris.Std.get? h2 l = some c2 ∧ c2.val = v ∧ c2.shape = sh := by
  unfold newExposedList
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨l', c2⟩, hmem, heq⟩
    cases heq
    obtain ⟨hmem2, hnone⟩ := List.mem_filter.mp hmem
    have hg2 : Iris.Std.get? h2 l' = some c2 := (LawfulFiniteMap.toList_get (m := h2)).mp hmem2
    exact ⟨Option.isNone_iff_eq_none.mp hnone, c2, hg2, rfl, rfl⟩
  · rintro ⟨hnone, c2, hg2, rfl, rfl⟩
    refine ⟨(l, c2), List.mem_filter.mpr ⟨(LawfulFiniteMap.toList_get (m := h2)).mpr hg2, ?_⟩, rfl⟩
    simp [hnone]

theorem mem_newExposedList_fst_iff (h1 h2 : PionMapF Cell) (l : Loc) :
    l ∈ (newExposedList h1 h2).map Prod.fst ↔
      Iris.Std.get? h1 l = none ∧ ∃ c2 : Cell, Iris.Std.get? h2 l = some c2 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨l', v, sh⟩, hmem, rfl⟩
    obtain ⟨hnone, c2, hg2, _, _⟩ := (mem_newExposedList_iff h1 h2 l' v sh).mp hmem
    exact ⟨hnone, c2, hg2⟩
  · rintro ⟨hnone, c2, hg2⟩
    exact ⟨(l, c2.val, c2.shape),
      (mem_newExposedList_iff h1 h2 l c2.val c2.shape).mpr ⟨hnone, c2, hg2, rfl, rfl⟩, rfl⟩

/-! ## 2. Pure heap-coherence invariant & Iris ghost state (`PionGS`, `PionS`) -/

/-- Coherence between the physical `Cell` map and the four heap ghost maps:
    access ownership (`ghMap : PionMapF HeapSlot`), active non-atomic readers (`rmap`),
    active non-atomic writers (`wmap`), and exposed-cell relational shapes (`expMap`). -/
def HeapConsistent
    (heap : PionMapF Cell)
    (ghMap : PionMapF HeapSlot)
    (rmap : PionMapF (Loc × DFrac × HeapSlot))
    (wmap : PionMapF HeapSlot)
    (expMap : PionMapF ShapeRel) : Prop :=
  ∀ l : Loc,
    match Iris.Std.get? heap l with
    | none =>
      Iris.Std.get? ghMap l = none ∧
      Iris.Std.get? expMap l = none ∧
      readCount rmap l = 0 ∧
      Iris.Std.get? wmap l = none
    | some c =>
      ∃ ghVal : HeapSlot,
        Iris.Std.get? ghMap l = some ghVal ∧
        (if c.exposed then
          (∃ v0 : Val, ghVal = .exposed v0 ∧ c.shape v0 c.val) ∧
          Iris.Std.get? expMap l = some c.shape ∧
          ShapeRel.IsPreorder c.shape ∧
          c.val.allLocs (isExposed heap)
        else
          ghVal = .unexposed c.val ∧
          Iris.Std.get? expMap l = none) ∧
        match c.lock with
        | .idle => readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none
        | .reading n => readCount rmap l = n + 1 ∧ Iris.Std.get? wmap l = none
        | .writing => readCount rmap l = 0 ∧ Iris.Std.get? wmap l = some ghVal

theorem HeapConsistent.isExposed_iff {heap : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent heap ghMap rmap wmap expMap) (l : Loc) :
    isExposed heap l ↔ ∃ sh, Iris.Std.get? expMap l = some sh := by
  have hc := hcons l
  cases hg : Iris.Std.get? heap l with
  | none =>
    rw [hg] at hc
    constructor
    · rintro ⟨c, h, _⟩; rw [hg] at h; cases h
    · rintro ⟨sh, h⟩; rw [hc.2.1] at h; cases h
  | some c =>
    rw [hg] at hc
    obtain ⟨ghVal, _, hexpPart, _⟩ := hc
    cases hexp : c.exposed with
    | true =>
      simp only [hexp, ↓reduceIte] at hexpPart
      constructor
      · intro _; exact ⟨c.shape, hexpPart.2.1⟩
      · intro _; exact ⟨c, hg, hexp⟩
    | false =>
      simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
      constructor
      · rintro ⟨c', h, he⟩; rw [hg] at h; cases h; rw [hexp] at he; cases he
      · rintro ⟨sh, h⟩; rw [hexpPart.2] at h; cases h

theorem HeapConsistent.isExposedWith_iff {heap : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent heap ghMap rmap wmap expMap) (l : Loc) (sh : ShapeRel) :
    isExposedWith heap l sh ↔ Iris.Std.get? expMap l = some sh := by
  have hc := hcons l
  cases hg : Iris.Std.get? heap l with
  | none =>
    rw [hg] at hc
    constructor
    · rintro ⟨c, h, _, _⟩; rw [hg] at h; cases h
    · intro h; rw [hc.2.1] at h; cases h
  | some c =>
    rw [hg] at hc
    obtain ⟨ghVal, _, hexpPart, _⟩ := hc
    cases hexp : c.exposed with
    | true =>
      simp only [hexp, ↓reduceIte] at hexpPart
      constructor
      · rintro ⟨c', h, _, rfl⟩; rw [hg] at h; cases h; exact hexpPart.2.1
      · intro h; rw [hexpPart.2.1] at h; cases h; exact ⟨c, hg, hexp, rfl⟩
    | false =>
      simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
      constructor
      · rintro ⟨c', h, he, _⟩; rw [hg] at h; cases h; rw [hexp] at he; cases he
      · intro h; rw [hexpPart.2] at h; cases h

theorem HeapConsistent.wellExposed {heap : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent heap ghMap rmap wmap expMap) :
    ∀ l c, Iris.Std.get? heap l = some c → c.exposed = true →
      ShapeRel.IsPreorder c.shape ∧ c.val.allLocs (isExposed heap) := by
  intro l c hg hexp
  have hc := hcons l
  rw [hg] at hc
  obtain ⟨_, _, hexpPart, _⟩ := hc
  simp only [hexp, ↓reduceIte] at hexpPart
  exact ⟨hexpPart.2.2.1, hexpPart.2.2.2⟩

theorem HeapConsistent.ext_preserve {h1 h2 : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent h1 ghMap rmap wmap expMap) (hrel : ExtHeapRel h1 h2) :
    HeapConsistent h2
      (insertMany ghMap ((newExposedList h1 h2).map fun p => (p.1, HeapSlot.exposed p.2.1)))
      rmap wmap
      (insertMany expMap ((newExposedList h1 h2).map fun p => (p.1, p.2.2))) := by
  let newL := newExposedList h1 h2
  have hnd : (newL.map Prod.fst).Nodup := newExposedList_nodup h1 h2
  have hfst_gh : ((newL.map fun p => (p.1, HeapSlot.exposed p.2.1)).map Prod.fst) = newL.map Prod.fst := by
    simp [List.map_map]
  have hnd_gh : ((newL.map fun p => (p.1, HeapSlot.exposed p.2.1)).map Prod.fst).Nodup := hfst_gh ▸ hnd
  have hfst_exp : ((newL.map fun p => (p.1, p.2.2)).map Prod.fst) = newL.map Prod.fst := by
    simp [List.map_map]
  have hnd_exp : ((newL.map fun p => (p.1, p.2.2)).map Prod.fst).Nodup := hfst_exp ▸ hnd
  intro l
  have hc := hcons l
  have hr := hrel l
  cases hg1 : Iris.Std.get? h1 l with
  | none =>
    rw [hg1] at hc hr
    rcases hr with hg2 | ⟨c2, hg2, hexp2, hlk2, hpre2, hlocs2⟩
    · have hnot : l ∉ newL.map Prod.fst := by
        intro hm
        obtain ⟨_, c2, hc2⟩ := (mem_newExposedList_fst_iff h1 h2 l).mp hm
        rw [hg2] at hc2; cases hc2
      rw [hg2, get?_insertMany_not_mem _ _ l (hfst_gh ▸ hnot),
          get?_insertMany_not_mem _ _ l (hfst_exp ▸ hnot)]
      exact hc
    · have hmem : (l, c2.val, c2.shape) ∈ newL :=
        (mem_newExposedList_iff h1 h2 l c2.val c2.shape).mpr ⟨hg1, c2, hg2, rfl, rfl⟩
      have hmem_gh : (l, HeapSlot.exposed c2.val) ∈ newL.map fun p => (p.1, HeapSlot.exposed p.2.1) :=
        List.mem_map.mpr ⟨(l, c2.val, c2.shape), hmem, rfl⟩
      have hmem_exp : (l, c2.shape) ∈ newL.map fun p => (p.1, p.2.2) :=
        List.mem_map.mpr ⟨(l, c2.val, c2.shape), hmem, rfl⟩
      rw [hg2, get?_insertMany_mem _ _ hnd_gh hmem_gh,
          get?_insertMany_mem _ _ hnd_exp hmem_exp]
      refine ⟨.exposed c2.val, rfl, ?_, ?_⟩
      · simp only [hexp2, ↓reduceIte]
        exact ⟨⟨c2.val, rfl, hpre2.1 c2.val⟩, trivial, hpre2, hlocs2⟩
      · simp only [hlk2]
        exact ⟨hc.2.2.1, hc.2.2.2⟩
  | some c1 =>
    rw [hg1] at hc hr
    have hnot : l ∉ newL.map Prod.fst := by
      intro hm
      obtain ⟨hnone, _⟩ := (mem_newExposedList_fst_iff h1 h2 l).mp hm
      rw [hg1] at hnone; cases hnone
    rw [get?_insertMany_not_mem _ _ l (hfst_gh ▸ hnot),
        get?_insertMany_not_mem _ _ l (hfst_exp ▸ hnot)]
    obtain ⟨ghVal, hgh1, hexpPart, hlkPart⟩ := hc
    cases hexp : c1.exposed with
    | true =>
      simp only [hexp, ↓reduceIte] at hexpPart hr
      obtain ⟨⟨v0, rfl, hsh0⟩, hexp_get, hpre1, _⟩ := hexpPart
      obtain ⟨v2, hstep, hlocs2, hg2⟩ := hr
      rw [hg2]
      refine ⟨.exposed v0, hgh1, ?_, hlkPart⟩
      simp only [↓reduceIte]
      exact ⟨⟨v0, rfl, hpre1.2 v0 c1.val v2 hsh0 hstep⟩, hexp_get, hpre1, hlocs2⟩
    | false =>
      simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart hr
      rw [hr]
      refine ⟨ghVal, hgh1, ?_, hlkPart⟩
      simp only [hexp, Bool.false_eq_true, ↓reduceIte]
      exact hexpPart

/-- Ghost functor pre-bundle required to instantiate `PionGS`.
    Arbitrary user `GF` containing these functors can export Iris-free adequacy. -/
class PionGpreS (hlc : outParam HasLC) (GF : BundledGFunctors) extends InvGpreS GF where
  heapG : GhostMapG GF Nat HeapSlot PionMapF
  readG : GhostMapG GF Nat (Loc × DFrac × HeapSlot) PionMapF
  exposedG : GhostMapG GF Nat ShapeRel PionMapF
  traceG : GhostMapG GF Nat Trace PionMapF
  cbG : GhostMapG GF Nat (List CallbackEntry) PionMapF
  tidG : GhostMapG GF Nat Unit PionMapF
  tokenG : TokenG GF

attribute [reducible, instance] PionGpreS.heapG PionGpreS.readG PionGpreS.exposedG
attribute [reducible, instance] PionGpreS.traceG PionGpreS.cbG PionGpreS.tidG PionGpreS.tokenG

/-- Active ghost state for Pion verification, pinning the immutable `CodeTable`
    and ghost map names for the heap, in-flight reads/writes, exposed cells,
    external trace, registered synchronous callbacks, and allocated Pion thread IDs. -/
class PionGS (hlc : outParam HasLC) (GF : BundledGFunctors) where
  [invGS : InvGS_gen hlc GF]
  heapG : GhostMapG GF Nat HeapSlot PionMapF
  readG : GhostMapG GF Nat (Loc × DFrac × HeapSlot) PionMapF
  exposedG : GhostMapG GF Nat ShapeRel PionMapF
  traceG : GhostMapG GF Nat Trace PionMapF
  cbG : GhostMapG GF Nat (List CallbackEntry) PionMapF
  tidG : GhostMapG GF Nat Unit PionMapF
  tokenG : TokenG GF
  heapName : GName
  readName : GName
  writeName : GName
  exposedName : GName
  traceName : GName
  cbName : GName
  tidName : GName
  ct : CodeTable

attribute [reducible, instance] PionGS.heapG PionGS.readG PionGS.exposedG
attribute [reducible, instance] PionGS.traceG PionGS.cbG PionGS.tidG PionGS.tokenG

/-- Extend Pion's ghost functors (indices `0..10`) with arbitrary user functors
    at indices `11, 12, ...`. -/
def PionSWith (extra : Nat → GFunctor) : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView Nat (Agree (DiscreteO HeapSlot)) PionMapF)⟩
  | 5 => ⟨constOF (HeapView Nat (Agree (DiscreteO (Loc × DFrac × HeapSlot))) PionMapF)⟩
  | 6 => ⟨constOF (HeapView Nat (Agree (DiscreteO Trace)) PionMapF)⟩
  | 7 => ⟨TokenF⟩
  | 8 => ⟨constOF (HeapView Nat (Agree (DiscreteO ShapeRel)) PionMapF)⟩
  | 9 => ⟨constOF (HeapView Nat (Agree (DiscreteO (List CallbackEntry))) PionMapF)⟩
  | 10 => ⟨constOF (HeapView Nat (Agree (DiscreteO Unit)) PionMapF)⟩
  | n + 11 => extra n

/-- Default concrete `BundledGFunctors` containing invariants, later credits,
    heap/read/exposed/trace/callback/tid ghost maps, and exclusive tokens. -/
abbrev PionS : BundledGFunctors :=
  PionSWith (fun _ => ⟨constOF Unit⟩)

instance instPionGpreS_with (extra : Nat → GFunctor) :
    PionGpreS .hasLC (PionSWith extra) where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3
  heapG := ⟨⟨4, rfl⟩⟩
  readG := ⟨⟨5, rfl⟩⟩
  traceG := ⟨⟨6, rfl⟩⟩
  tokenG := @TokenG.mk (PionSWith extra) ⟨7, rfl⟩
  exposedG := ⟨⟨8, rfl⟩⟩
  cbG := ⟨⟨9, rfl⟩⟩
  tidG := ⟨⟨10, rfl⟩⟩

/-! ## 3. User-facing assertions (`↦`, `exposed`, `exAcc`, `tidToken`, `traceIs`, `cbRegistry`) -/

section Assertions

variable {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF]
local bi (IProp GF)

/-- Fractional points-to assertion for an unexposed heap location. -/
def pointsTo (l : Loc) (dq : DFrac) (v : Val) : IProp GF :=
  PionGS.heapName (hlc := hlc) (GF := GF) ↪◯MAP[l]{dq} (HeapSlot.unexposed v)

notation:55 l:56 " ↦{" dq "} " v:56 => pointsTo l dq v
notation:55 l:56 " ↦ " v:56 => pointsTo l (DFrac.own 1) v

/-- Splittable fractional Pion-side access permission for a C-exposed heap cell,
    recording a baseline value `v0` such that the cell's physical value `c.val`
    always satisfies `c.shape v0 c.val`. Preserved across arbitrary C mutations
    by transitivity of `c.shape`, and updated to `v_new` on Pion writes. -/
def exAcc (l : Loc) (dq : DFrac) (v0 : Val) : IProp GF :=
  PionGS.heapName (hlc := hlc) (GF := GF) ↪◯MAP[l]{dq} (HeapSlot.exposed v0)

/-- Persistent assertion that heap location `l` is exposed to C with relational shape `shape`. -/
def exposed (l : Loc) (shape : ShapeRel) : IProp GF :=
  PionGS.exposedName (hlc := hlc) (GF := GF) ↪◯MAP[l]{.discard} shape

/-- Persistent assertion that every location in `ls` is exposed with some relational shape. -/
def allExposed (ls : List Loc) : IProp GF :=
  iprop([∗list] l ∈ ls, ∃ sh : ShapeRel, exposed l sh)

/-- Fractional ownership of an allocated Pion thread ID (`0` for main, `2, 4, ...` for spawned). -/
def tidOwned (t : Nat) (dq : DFrac) : IProp GF :=
  PionGS.tidName (hlc := hlc) (GF := GF) ↪◯MAP[t]{dq} ()

/-- Exclusive token certifying uniqueness of Pion thread ID `t`. -/
abbrev tidToken (t : Nat) : IProp GF := tidOwned t (.own 1)

/-- Exclusive assertion stating that the trace is currently `t`. -/
def traceIs (t : Trace) : IProp GF :=
  PionGS.traceName (hlc := hlc) (GF := GF) ↪◯MAP[0]{.own 1} t

/-- Exclusive assertion stating that the registered synchronous C callback list is `cbs`. -/
def cbListIs (cbs : List CallbackEntry) : IProp GF :=
  PionGS.cbName (hlc := hlc) (GF := GF) ↪◯MAP[0]{.own 1} cbs

/-- Exclusive assertion that no synchronous C callbacks have been registered (`σ.callbacks = []`). -/
abbrev noCallbacks : IProp GF := cbListIs []

/-- Internal unified heap element (`.unexposed v` = `l ↦{dq} v`, `.exposed v0` = `exAcc l dq v0`). -/
private abbrev heapElem (l : Loc) (dq : DFrac) (slot : HeapSlot) : IProp GF :=
  PionGS.heapName (hlc := hlc) (GF := GF) ↪◯MAP[l]{dq} slot

/-- Internal ghost receipt for an in-flight non-atomic read or `.readOnly` lend. -/
private abbrev readReceipt (rid : Nat) (l : Loc) (dq : DFrac) (slot : HeapSlot) : IProp GF :=
  PionGS.readName (hlc := hlc) (GF := GF) ↪◯MAP[rid]{.own 1} (l, dq, slot)

/-- Internal ghost receipt for an in-flight non-atomic write or `.readWrite` lend. -/
private abbrev writeReceipt (l : Loc) (slot : HeapSlot) : IProp GF :=
  PionGS.writeName (hlc := hlc) (GF := GF) ↪◯MAP[l]{.own 1} slot

instance instPointsToTimeless (l : Loc) (dq : DFrac) (v : Val) :
    Timeless (PROP := IProp GF) (l ↦{dq} v) := by
  unfold pointsTo; infer_instance

instance instPointsToPersistent (l : Loc) (v : Val) :
    Persistent (PROP := IProp GF) (l ↦{.discard} v) := by
  unfold pointsTo; infer_instance

instance instPointsToFractional (l : Loc) (v : Val) :
    Fractional (PROP := IProp GF) (fun q : Qp => l ↦{.own q} v) := by
  unfold pointsTo; infer_instance

instance instPointsToAsFractional (l : Loc) (v : Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (l ↦{.own q} v) ioΦ (fun q => l ↦{.own q} v) ioq q := by
  unfold pointsTo; infer_instance

instance instExAccTimeless (l : Loc) (dq : DFrac) (v0 : Val) :
    Timeless (PROP := IProp GF) (exAcc l dq v0) := by
  unfold exAcc; infer_instance

instance instExAccPersistent (l : Loc) (v0 : Val) :
    Persistent (PROP := IProp GF) (exAcc l .discard v0) := by
  unfold exAcc; infer_instance

instance instExAccFractional (l : Loc) (v0 : Val) :
    Fractional (PROP := IProp GF) (fun q : Qp => exAcc l (.own q) v0) := by
  unfold exAcc; infer_instance

instance instExAccAsFractional (l : Loc) (v0 : Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (exAcc l (.own q) v0) ioΦ (fun q => exAcc l (.own q) v0) ioq q := by
  unfold exAcc; infer_instance

instance instExposedTimeless (l : Loc) (sh : ShapeRel) :
    Timeless (PROP := IProp GF) (exposed l sh) := by
  unfold exposed; infer_instance

instance instExposedPersistent (l : Loc) (sh : ShapeRel) :
    Persistent (PROP := IProp GF) (exposed l sh) := by
  unfold exposed; infer_instance

instance instAllExposedTimeless (ls : List Loc) :
    Timeless (PROP := IProp GF) (allExposed ls) := by
  unfold allExposed; infer_instance

instance instAllExposedPersistent (ls : List Loc) :
    Persistent (PROP := IProp GF) (allExposed ls) := by
  unfold allExposed; infer_instance

instance instTidOwnedTimeless (t : Nat) (dq : DFrac) :
    Timeless (PROP := IProp GF) (tidOwned t dq) := by
  unfold tidOwned; infer_instance

instance instTidOwnedPersistent (t : Nat) :
    Persistent (PROP := IProp GF) (tidOwned t .discard) := by
  unfold tidOwned; infer_instance

instance instTidOwnedFractional (t : Nat) :
    Fractional (PROP := IProp GF) (fun q : Qp => tidOwned t (.own q)) := by
  unfold tidOwned; infer_instance

instance instTidOwnedAsFractional (t : Nat) (q : Qp) :
    AsFractional (PROP := IProp GF) (tidOwned t (.own q)) ioΦ (fun q => tidOwned t (.own q)) ioq q := by
  unfold tidOwned; infer_instance

instance instTraceIsTimeless (t : Trace) :
    Timeless (PROP := IProp GF) (traceIs t) := by
  unfold traceIs; infer_instance

instance instCbListIsTimeless (cbs : List CallbackEntry) :
    Timeless (PROP := IProp GF) (cbListIs cbs) := by
  unfold cbListIs; infer_instance

instance instPointsToCombineSepGives (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepGives (PROP := IProp GF) (l ↦{dq1} v1) (l ↦{dq2} v2)
      iprop(⌜✓ (dq1 • dq2) ∧ v1 = v2⌝) where
  combine_sep_gives := by
    unfold pointsTo
    iintro ⟨H1, H2⟩
    icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, heq⟩
    ipureintro; exact ⟨hval, by cases heq; rfl⟩

instance instPointsToCombineSepAs (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepAs (PROP := IProp GF) (l ↦{dq1} v1) (l ↦{dq2} v2)
      (l ↦{dq1 • dq2} v1) where
  combine_sep_as := by
    unfold pointsTo
    iintro ⟨H1, H2⟩
    icombine H1 H2 as H
    iexact H

instance instExAccCombineSepGives (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepGives (PROP := IProp GF) (exAcc l dq1 v1) (exAcc l dq2 v2)
      iprop(⌜✓ (dq1 • dq2) ∧ v1 = v2⌝) where
  combine_sep_gives := by
    unfold exAcc
    iintro ⟨H1, H2⟩
    icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, heq⟩
    ipureintro; exact ⟨hval, by cases heq; rfl⟩

instance instExAccCombineSepAs (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepAs (PROP := IProp GF) (exAcc l dq1 v1) (exAcc l dq2 v2)
      (exAcc l (dq1 • dq2) v1) where
  combine_sep_as := by
    unfold exAcc
    iintro ⟨H1, H2⟩
    icombine H1 H2 as H
    iexact H

instance instExposedCombineSepGives (l : Loc) (sh1 sh2 : ShapeRel) :
    CombineSepGives (PROP := IProp GF) (exposed l sh1) (exposed l sh2)
      iprop(⌜sh1 = sh2⌝) where
  combine_sep_gives := by
    unfold exposed
    iintro ⟨H1, H2⟩
    icases ghost_map_elem_agree $$ [$H1 $H2] with %heq
    ipureintro; exact heq

instance instTidOwnedCombineSepGives (t : Nat) (dq1 dq2 : DFrac) :
    CombineSepGives (PROP := IProp GF) (tidOwned t dq1) (tidOwned t dq2)
      iprop(⌜✓ (dq1 • dq2)⌝) where
  combine_sep_gives := by
    unfold tidOwned
    iintro ⟨H1, H2⟩
    icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, _⟩
    ipureintro; exact hval

instance instTidOwnedCombineSepAs (t : Nat) (dq1 dq2 : DFrac) :
    CombineSepAs (PROP := IProp GF) (tidOwned t dq1) (tidOwned t dq2)
      (tidOwned t (dq1 • dq2)) where
  combine_sep_as := by
    unfold tidOwned
    iintro ⟨H1, H2⟩
    icombine H1 H2 as H
    iexact H

theorem pointsTo_persist (l : Loc) (dq : DFrac) (v : Val) :
    (l ↦{dq} v) ⊢ |==> (l ↦{.discard} v) := by
  unfold pointsTo
  iintro H
  iapply ghost_map_elem_persist $$ H

theorem exAcc_persist (l : Loc) (dq : DFrac) (v0 : Val) :
    exAcc l dq v0 ⊢ |==> exAcc l .discard v0 := by
  unfold exAcc
  iintro H
  iapply ghost_map_elem_persist $$ H

theorem pointsTo_agree (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    (l ↦{dq1} v1) ∗ (l ↦{dq2} v2) ⊢ ⌜v1 = v2⌝ := by
  unfold pointsTo
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_agree $$ [$H1 $H2] with %heq
  ipureintro; cases heq; rfl

theorem exAcc_agree (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    exAcc l dq1 v1 ∗ exAcc l dq2 v2 ⊢ ⌜v1 = v2⌝ := by
  unfold exAcc
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_agree $$ [$H1 $H2] with %heq
  ipureintro; cases heq; rfl

theorem exposed_agree (l : Loc) (sh1 sh2 : ShapeRel) :
    exposed l sh1 ∗ exposed l sh2 ⊢ ⌜sh1 = sh2⌝ := by
  unfold exposed
  iintro ⟨H1, H2⟩
  iapply ghost_map_elem_agree $$ [$H1 $H2]

theorem dfrac_own_one_op_invalid (dq : DFrac) : ¬ ✓ ((DFrac.own 1) • dq) := fun hv => by
  have hlt := DFrac.valid_own_op hv
  change (1 : Rat) < 1 at hlt
  simp at hlt

private theorem heapElem_one_excl (l : Loc) (dq : DFrac) (s1 s2 : HeapSlot) :
    heapElem l (.own 1) s1 ∗ heapElem l dq s2 ⊢ False := by
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, _⟩
  exact (dfrac_own_one_op_invalid dq hval).elim

/-- Exclusive ownership `l ↦ v1` cannot coexist with any other points-to for `l`. -/
theorem pointsTo_one_excl (l : Loc) (dq : DFrac) (v1 v2 : Val) :
    (l ↦ v1) ∗ (l ↦{dq} v2) ⊢ False :=
  heapElem_one_excl l dq (.unexposed v1) (.unexposed v2)

/-- Exclusive `exAcc l (.own 1) v1` cannot coexist with any other `exAcc l dq v2`. -/
theorem exAcc_one_excl (l : Loc) (dq : DFrac) (v1 v2 : Val) :
    exAcc l (.own 1) v1 ∗ exAcc l dq v2 ⊢ False :=
  heapElem_one_excl l dq (.exposed v1) (.exposed v2)

/-- Unexposed points-to and exposed `exAcc` for the same location cannot coexist. -/
theorem pointsTo_exAcc_excl (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    (l ↦{dq1} v1) ∗ exAcc l dq2 v2 ⊢ False := by
  unfold pointsTo exAcc
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_agree $$ [$H1 $H2] with %heq
  cases heq

/-- Exclusive `tidToken t` cannot coexist with any other `tidOwned t dq`. -/
theorem tidToken_excl (t : Nat) (dq : DFrac) :
    tidToken t ∗ tidOwned t dq ⊢ False := by
  unfold tidToken tidOwned
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, _⟩
  exact (dfrac_own_one_op_invalid dq hval).elim

/-- Two exclusive `tidToken`s always have distinct thread IDs. -/
theorem tidToken_ne (t1 t2 : Nat) :
    tidToken t1 ∗ tidToken t2 ⊢ ⌜t1 ≠ t2⌝ := by
  iintro ⟨H1, H2⟩
  by_cases h : t1 = t2
  · subst h; iexfalso; iapply tidToken_excl t1 (.own 1) $$ [$H1 $H2]
  · ipureintro; exact h

/-- An exclusive `tidToken t2` is distinct from any fractional `tidOwned t1 dq`. -/
theorem tidOwned_tidToken_ne (t1 t2 : Nat) (dq : DFrac) :
    tidOwned t1 dq ∗ tidToken t2 ⊢ ⌜t1 ≠ t2⌝ := by
  iintro ⟨H1, H2⟩
  by_cases h : t1 = t2
  · subst h; iexfalso; iapply tidToken_excl t1 dq $$ [$H2 $H1]
  · ipureintro; exact h

/-- Exclusive trace assertion `traceIs t1` cannot coexist with another `traceIs t2`. -/
theorem traceIs_excl (t1 t2 : Trace) :
    traceIs t1 ∗ traceIs t2 ⊢ False := by
  unfold traceIs
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, _⟩
  exact (dfrac_own_one_op_invalid (.own 1) hval).elim

/-- Exclusive callback-list assertion `cbListIs cbs1` cannot coexist with `cbListIs cbs2`. -/
theorem cbListIs_excl (cbs1 cbs2 : List CallbackEntry) :
    cbListIs cbs1 ∗ cbListIs cbs2 ⊢ False := by
  unfold cbListIs
  iintro ⟨H1, H2⟩
  icases ghost_map_elem_valid_2 $$ [$H1 $H2] with %⟨hval, _⟩
  exact (dfrac_own_one_op_invalid (.own 1) hval).elim

instance instPointsToExAccCombineSepGives (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepGives (PROP := IProp GF) (l ↦{dq1} v1) (exAcc l dq2 v2) iprop(False) where
  combine_sep_gives := (pointsTo_exAcc_excl l dq1 dq2 v1 v2).trans BI.false_elim

instance instExAccPointsToCombineSepGives (l : Loc) (dq1 dq2 : DFrac) (v1 v2 : Val) :
    CombineSepGives (PROP := IProp GF) (exAcc l dq2 v2) (l ↦{dq1} v1) iprop(False) where
  combine_sep_gives := BI.sep_symm.trans ((pointsTo_exAcc_excl l dq1 dq2 v1 v2).trans BI.false_elim)

instance instTraceIsCombineSepGives (t1 t2 : Trace) :
    CombineSepGives (PROP := IProp GF) (traceIs t1) (traceIs t2) iprop(False) where
  combine_sep_gives := (traceIs_excl t1 t2).trans BI.false_elim

instance instCbListIsCombineSepGives (cbs1 cbs2 : List CallbackEntry) :
    CombineSepGives (PROP := IProp GF) (cbListIs cbs1) (cbListIs cbs2) iprop(False) where
  combine_sep_gives := (cbListIs_excl cbs1 cbs2).trans BI.false_elim

theorem allExposed_nil : (True : IProp GF) ⊢ allExposed [] := by
  unfold allExposed; iintro _; iapply BigSepL.bigSepL_nil.mpr; itrivial

theorem allExposed_singleton (l : Loc) (sh : ShapeRel) :
    exposed l sh ⊢ allExposed [l] := by
  unfold allExposed
  iintro #H
  iapply BigSepL.bigSepL_cons.mpr
  isplitr
  · iexists sh; iexact H
  · iapply BigSepL.bigSepL_nil.mpr; itrivial

theorem allExposed_append (l1 l2 : List Loc) :
    allExposed l1 ∗ allExposed l2 ⊢ allExposed (l1 ++ l2) := by
  unfold allExposed
  iintro ⟨H1, H2⟩
  iapply BigSepL.bigSepL_append.mpr
  iframe H1 H2

theorem allExposed_of_lookup (expMap : PionMapF ShapeRel) (ls : List Loc)
    (hmem : ∀ l ∈ ls, ∃ sh, Iris.Std.get? expMap l = some sh) :
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢ allExposed ls := by
  induction ls with
  | nil =>
    iintro _
    unfold allExposed; isimp; itrivial
  | cons hd tl ih =>
    iintro #Hmap
    unfold allExposed
    iapply BigSepL.bigSepL_cons.mpr
    obtain ⟨sh, hsh⟩ := hmem hd (List.mem_cons_self ..)
    isplitr
    · iexists sh
      icases (BigSepM.bigSepM_delete hsh).mp $$ Hmap with ⟨#Hhd, _⟩
      iexact Hhd
    · unfold allExposed at ih
      iapply ih (fun l hl => hmem l (List.mem_cons_of_mem hd hl)) $$ Hmap

theorem allExposed_to_pure (expMap : PionMapF ShapeRel) (ls : List Loc) :
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗ allExposed ls ⊢
      ⌜∀ l ∈ ls, ∃ sh, Iris.Std.get? expMap l = some sh⌝ := by
  induction ls with
  | nil =>
    iintro _
    ipureintro; intro l hl; cases hl
  | cons hd tl ih =>
    unfold allExposed
    iintro ⟨HexpA, Hall⟩
    icases BigSepL.bigSepL_cons.mp $$ Hall with ⟨⟨%sh, Hhd⟩, Htl⟩
    ihave %Hhd_get : ⌜Iris.Std.get? expMap hd = some sh⌝ $$ [HexpA Hhd]
    · unfold exposed
      icases ghost_map_lookup $$ HexpA Hhd with %hg
      ipureintro; exact hg
    ihave %Htl_get : ⌜∀ l ∈ tl, ∃ sh', Iris.Std.get? expMap l = some sh'⌝ $$ [HexpA Htl]
    · unfold allExposed at ih
      iapply ih $$ [$HexpA $Htl]
    ipureintro
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact ⟨sh, Hhd_get⟩
    · exact Htl_get l hmem

theorem exposedMap_oracle (expMap : PionMapF ShapeRel) :
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢
      □ (∀ (l : Loc) (sh : ShapeRel), ⌜Iris.Std.get? expMap l = some sh⌝ -∗ exposed l sh) := by
  iintro #Hmap !> %l %sh %hget
  icases (BigSepM.bigSepM_delete hget).mp $$ Hmap with ⟨#Hl, _⟩
  iexact Hl

/-- Persistent implication oracle for exposed cells: given `expRel l P` (i.e.
    `isExposedSub`), yields the cell's real relational shape `sh'` (a preorder)
    and a snapshot value `v_snap` such that every C-reachable value from `v_snap`
    satisfies `P`, together with `exposed l sh'`. -/
def exposedSubOracle (expRel : ExpRel) : IProp GF := iprop%
  □ (∀ (l : Loc) (P : Val → Prop), ⌜expRel l P⌝ -∗
      ∃ (sh' : ShapeRel) (v_snap : Val),
        ⌜ShapeRel.IsPreorder sh' ∧ ∀ v', sh' v_snap v' → P v'⌝ ∗ exposed l sh')

instance instExposedSubOraclePersistent (expRel : ExpRel) :
    Persistent (PROP := IProp GF) (exposedSubOracle expRel) := by
  unfold exposedSubOracle; infer_instance

theorem exposedMap_sub_oracle {h : PionMapF Cell} {expMap : PionMapF ShapeRel}
    (hExpWith : ∀ l sh, isExposedWith h l sh ↔ Iris.Std.get? expMap l = some sh) :
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢ exposedSubOracle (isExposedSub h) := by
  unfold exposedSubOracle
  iintro #Hmap !> %l %P %hsub
  obtain ⟨c, hg, hexp, hpre, himp⟩ := hsub
  iexists c.shape, c.val
  isplitr; · ipureintro; exact ⟨hpre, himp⟩
  iapply exposedMap_oracle expMap $$ Hmap %l %c.shape
    %((hExpWith l c.shape).mp ⟨c, hg, hexp, rfl⟩)

/-- Persistent oracle produced by `extRet`: if `expRel l P` holds, then either
    `l` is exposed with some real preorder shape `sh'` and snapshot `v_snap`
    implying `P`, OR `l` is one of the unexposed lent locations in `unexpLocs`
    and `P` holds for its returned value in `lentOut`. -/
def extRetOracle (specs : List LendSpec) (unexpLocs : List Loc) (lentOut : List Val)
    (expRel : ExpRel) : IProp GF := iprop%
  □ (∀ (l : Loc) (P : Val → Prop), ⌜expRel l P⌝ -∗
      (∃ (sh' : ShapeRel) (v_snap : Val),
        ⌜ShapeRel.IsPreorder sh' ∧ ∀ v', sh' v_snap v' → P v'⌝ ∗ exposed l sh') ∨
      ⌜l ∈ specs.map LendSpec.loc ∧
        ∀ (i : Nat) (v' : Val),
          unexpLocs[i]? = some l → lentOut[i]? = some v' → P v'⌝)

instance instExtRetOraclePersistent (specs : List LendSpec) (unexpLocs : List Loc)
    (lentOut : List Val) (expRel : ExpRel) :
    Persistent (PROP := IProp GF) (extRetOracle specs unexpLocs lentOut expRel) := by
  unfold extRetOracle; infer_instance

theorem extRetOracle_nil {lentOut : List Val} {expRel : ExpRel} :
    extRetOracle [] [] lentOut expRel ⊢ exposedSubOracle expRel := by
  unfold extRetOracle exposedSubOracle
  iintro #Hor !> %l %P %he
  icases Hor $$ %l %P %he with (Hexp | %hlent)
  · iexact Hexp
  · cases hlent.1

/-- Postcondition required of a callback's return value `v` so `checkRetE retShape v`
    succeeds without getting stuck: all locations in `v` are exposed, and there is a
    witness list of `(loc, dq, v0, sh')` assertions whose exposure and baseline values
    imply `retShape expRel v` for any `expRel` respecting relational shape closure. -/
def cbRetPost (retShape : ExpRel → Val → Prop) (v : Val) : IProp GF := iprop%
  allExposed v.locs ∗
  (∃ witnesses : List (Loc × DFrac × Val × ShapeRel),
    ([∗list] p ∈ witnesses, exposed p.1 p.2.2.2 ∗ exAcc p.1 p.2.1 p.2.2.1) ∗
    ⌜∀ expRel : ExpRel,
      (∀ l dq v0 sh', (l, dq, v0, sh') ∈ witnesses →
        ∀ P, (∀ u, sh' v0 u → P u) → expRel l P) →
      retShape expRel v⌝)

theorem cbRetPost_const {retShape : ExpRel → Val → Prop} {v : Val}
    (h : ∀ expRel, retShape expRel v) :
    allExposed v.locs ⊢ cbRetPost retShape v := by
  iintro #Hexp
  unfold cbRetPost
  iframe Hexp
  iexists []
  isplitr
  · iapply BigSepL.bigSepL_nil.mpr; itrivial
  · ipureintro; intro expRel _; exact h expRel

theorem cbRetPost_ref {α : Type 0} [Codec α] {l : Loc} {dq : DFrac} {v0 : Val} {sh' : ShapeRel}
    (himp : ∀ u, sh' v0 u → Codec.Matches α u) :
    exposed l sh' ∗ exAcc l dq v0 ⊢ cbRetPost (Codec.retOk (Ref α)) (.loc l) := by
  iintro ⟨#Hexp, Hacc⟩
  unfold cbRetPost
  isplitr
  · unfold allExposed
    simp only [Val.locs_loc]
    iapply BigSepL.bigSepL_cons.mpr
    isplitr
    · iexists sh'; iexact Hexp
    · iapply BigSepL.bigSepL_nil.mpr; itrivial
  · iexists [(l, dq, v0, sh')]
    isplitl [Hacc]
    · iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hacc]; · iframe Hexp Hacc
      iapply BigSepL.bigSepL_nil.mpr; itrivial
    · ipureintro
      intro expRel hw
      exact ⟨l, rfl, hw l dq v0 sh' (List.mem_cons_self ..) (Codec.Matches α) himp⟩

private theorem exposedWitnesses_to_pure (ghMap : PionMapF HeapSlot) (expMap : PionMapF ShapeRel)
    (witnesses : List (Loc × DFrac × Val × ShapeRel)) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗list] p ∈ witnesses, exposed p.1 p.2.2.2 ∗ exAcc p.1 p.2.1 p.2.2.1) ⊢
      ⌜∀ l dq v0 sh', (l, dq, v0, sh') ∈ witnesses →
        Iris.Std.get? expMap l = some sh' ∧ Iris.Std.get? ghMap l = some (.exposed v0)⌝ := by
  induction witnesses with
  | nil =>
    iintro _
    ipureintro; intro _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    iintro ⟨Hgh, HexpA, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨HhdExp, HhdAcc⟩, Htl⟩
    ihave %Hhd_exp : ⌜Iris.Std.get? expMap hd.1 = some hd.2.2.2⌝ $$ [HexpA HhdExp]
    · unfold exposed
      icases ghost_map_lookup $$ HexpA HhdExp with %hg
      ipureintro; exact hg
    ihave %Hhd_gh : ⌜Iris.Std.get? ghMap hd.1 = some (.exposed hd.2.2.1)⌝ $$ [Hgh HhdAcc]
    · unfold exAcc
      icases ghost_map_lookup $$ Hgh HhdAcc with %hg
      ipureintro; exact hg
    ihave %Htl_get : ⌜∀ l dq v0 sh', (l, dq, v0, sh') ∈ tl →
        Iris.Std.get? expMap l = some sh' ∧ Iris.Std.get? ghMap l = some (.exposed v0)⌝ $$ [Hgh HexpA Htl]
    · iapply ih $$ [$Hgh $HexpA $Htl]
    ipureintro
    intro l dq v0 sh' hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨Hhd_exp, Hhd_gh⟩
    · exact Htl_get l dq v0 sh' htl

/-- State interpretation linking `PionState` to the heap, read/write lock,
    exposed-cell map, trace, synchronous callback-list, and thread-ID ghost maps. -/
instance instPionStateInterp : StateInterp PionState Empty GF where
  stateInterp σ _ _ _ := iprop%
    ⌜σ.ct = PionGS.ct (hlc := hlc) (GF := GF)⌝ ∗
    (PionGS.traceName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF Trace) 0 σ.trace)) ∗
    (PionGS.cbName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF (List CallbackEntry)) 0 σ.callbacks)) ∗
    (∃ tidMap : PionMapF Unit,
      ⌜∀ t : Nat, Iris.Std.get? tidMap t = some () ↔ t % 2 = 0 ∧ t ≤ 2 * σ.nextTid⌝ ∗
      (PionGS.tidName (hlc := hlc) (GF := GF) ↪●MAP tidMap)) ∗
    (∃ (ghMap : PionMapF HeapSlot) (rmap : PionMapF (Loc × DFrac × HeapSlot))
        (wmap : PionMapF HeapSlot) (expMap : PionMapF ShapeRel),
      ⌜HeapConsistent σ.heap ghMap rmap wmap expMap⌝ ∗
      (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
      (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
      (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
      (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
      ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
      ([∗map] l ↦ ov ∈ wmap, heapElem l (.own 1) ov) ∗
      ([∗map] l ↦ sh ∈ expMap, exposed l sh))

instance instPionIrisGS : IrisGS_gen hlc Expr GF where
  invGS := PionGS.invGS
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by
    let := @PionGS.invGS hlc GF _
    iintro $

/-- Thread-ID-aware persistent specification required of every synchronous C callback
    (`anyThread = false`), parameterized by caller-owned resource `P t` (indexed by
    the calling thread's ID `t`, inherited by the synchronous callback). -/
def cbSpecTid (P : Nat → IProp GF) (cb : CallbackEntry) : IProp GF := iprop%
  ∃ body : List Val → List Val → Expr,
    ⌜PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body⌝ ∗
    □ (∀ (t : Nat) (cbArgs : List Val) (expRel : ExpRel),
        ⌜cb.argShape expRel cbArgs⌝ -∗
        exposedSubOracle expRel -∗
        allExposed (Val.locsList cbArgs) -∗
        P t -∗
        WP (bindTid t (body cb.env cbArgs)) @ Stuckness.NotStuck ; ⊤ {{ v,
          P t ∗ cbRetPost cb.retShape v }})

instance instCbSpecTidPersistent (P : Nat → IProp GF) (cb : CallbackEntry) :
    Persistent (PROP := IProp GF) (cbSpecTid P cb) := by
  unfold cbSpecTid; infer_instance

/-- Persistent specification required of an `#any_thread` callback (`anyThread = true`),
    which runs on a forked external thread with an arbitrary odd C-thread ID `cTid % 2 = 1`
    and without access to caller resource `P`. -/
def anyThreadCbSpec (cb : CallbackEntry) : IProp GF := iprop%
  ∃ body : List Val → List Val → Expr,
    ⌜PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body⌝ ∗
    □ (∀ (cTid : Nat) (cbArgs : List Val) (expRel : ExpRel),
        ⌜cTid % 2 = 1⌝ -∗
        ⌜cb.argShape expRel cbArgs⌝ -∗
        exposedSubOracle expRel -∗
        allExposed (Val.locsList cbArgs) -∗
        WP (bindTid cTid (body cb.env cbArgs)) @ Stuckness.NotStuck ; ⊤ {{ v,
          cbRetPost cb.retShape v }})

instance instAnyThreadCbSpecPersistent (cb : CallbackEntry) :
    Persistent (PROP := IProp GF) (anyThreadCbSpec cb) := by
  unfold anyThreadCbSpec; infer_instance

/-- Shared Iris invariant maintaining the registered synchronous callback list and
    their persistent thread-ID-aware specifications parameterized by `P : Nat → IProp GF`. -/
def cbRegistryTid (N : Namespace) (P : Nat → IProp GF) : IProp GF :=
  inv N (iprop(∃ cbs : List CallbackEntry, cbListIs cbs ∗ [∗list] cb ∈ cbs, cbSpecTid P cb))

instance instCbRegistryTidPersistent (N : Namespace) (P : Nat → IProp GF) :
    Persistent (PROP := IProp GF) (cbRegistryTid N P) := by
  unfold cbRegistryTid; infer_instance

instance instCbRegistryTidIsExcept0 (N : Namespace) (P : Nat → IProp GF) :
    IsExcept0 (cbRegistryTid N P) := by
  unfold cbRegistryTid; infer_instance

instance instCbRegistryTidIntoInv (N : Namespace) (P : Nat → IProp GF) :
    IntoInv (cbRegistryTid N P) N := {}

set_option synthInstance.checkSynthOrder false in
instance instCbRegistryTidIntoAcc (N : Namespace) (P : Nat → IProp GF) (E : CoPset) :
    IntoAcc (X := Unit) (cbRegistryTid N P) (↑N ⊆ E) iprop(True)
      (fupd E (E \ ↑N)) (fupd (E \ ↑N) E)
      (fun _ => iprop(▷ (∃ cbs : List CallbackEntry, cbListIs cbs ∗ [∗list] cb ∈ cbs, cbSpecTid P cb)))
      (fun _ => iprop(▷ (∃ cbs : List CallbackEntry, cbListIs cbs ∗ [∗list] cb ∈ cbs, cbSpecTid P cb)))
      (fun _ => none) := by
  unfold cbRegistryTid; exact intoAcc_inv N _ E

/-- Allocate a shared `cbRegistryTid N P` invariant from the initial `noCallbacks` token. -/
theorem cbRegistryTid_alloc (N : Namespace) (P : Nat → IProp GF) :
    noCallbacks ⊢ |={⊤}=> cbRegistryTid N P := by
  iintro Hcb
  unfold cbRegistryTid
  iapply inv_alloc N ⊤ _ $$ [Hcb]
  inext
  iexists []
  iframe Hcb
  iapply BigSepL.bigSepL_nil.mpr; itrivial

/-- Main-thread convenience callback registry (`t = 0`, caller resource `P : IProp GF`). -/
abbrev cbRegistry (N : Namespace) (P : IProp GF) : IProp GF :=
  cbRegistryTid N (fun t => iprop(⌜t = 0⌝ ∗ P))

/-- Allocate a main-thread `cbRegistry N P` invariant from `noCallbacks`. -/
theorem cbRegistry_alloc (N : Namespace) (P : IProp GF) :
    noCallbacks ⊢ |={⊤}=> cbRegistry N P :=
  cbRegistryTid_alloc N (fun t => iprop(⌜t = 0⌝ ∗ P))

/-! ### Logical descriptors for one-shot borrowed (`lend`) buffers -/

/-- Logical ownership entry for one cell passed in a `lend` list to an external C call:
    - `.unexposed l mode sh dq v`: unexposed cell locked for the call and recorded in `lendVals`.
    - `.exposed l mode sh cellSh`: already-exposed cell permitted in `lend` without locking
      or recording in `lendVals`; evolves at `extRet` by its own `cellSh`. -/
inductive LendPre : Type 0 where
  | unexposed (loc : Loc) (mode : LendMode) (shape : Val → Prop) (dq : DFrac) (val : Val)
  | exposed (loc : Loc) (mode : LendMode) (shape : Val → Prop) (cellShape : ShapeRel)

def LendPre.loc : LendPre → Loc
  | .unexposed l _ _ _ _ => l
  | .exposed l _ _ _ => l

def LendPre.mode : LendPre → LendMode
  | .unexposed _ m _ _ _ => m
  | .exposed _ m _ _ => m

def LendPre.shape : LendPre → (Val → Prop)
  | .unexposed _ _ sh _ _ => sh
  | .exposed _ _ sh _ => sh

def LendPre.toSpec (lp : LendPre) : LendSpec := ⟨lp.loc, lp.mode, lp.shape⟩

/-- Values of the unexposed entries in `lends` (matching `lendVals σ.heap (lends.map toSpec)`). -/
def LendPre.unexposedVals (lends : List LendPre) : List Val :=
  lends.filterMap fun
    | .unexposed _ _ _ _ v => some v
    | .exposed _ _ _ _ => none

/-- Locations of the unexposed entries in `lends`. -/
def LendPre.unexposedLocs (lends : List LendPre) : List Loc :=
  lends.filterMap fun
    | .unexposed l _ _ _ _ => some l
    | .exposed _ _ _ _ => none

def lendPreRes : LendPre → IProp GF
  | .unexposed l .readOnly _ dq v => l ↦{dq} v
  | .unexposed l .readWrite _ _ v => l ↦ v
  | .exposed l _ _ cellSh => exposed l cellSh

/-- Required exposed locations in the initial value of a lent cell:
    - unexposed `readOnly` lends may reference other cells in the same lend batch;
    - unexposed `readWrite` lends must have every referenced location already exposed
      and an initial value satisfying `shape`;
    - already-exposed lends require no extra location premise. -/
def lendPreLocsExposed (batch : List Loc) : LendPre → IProp GF
  | .unexposed _ .readOnly _ _ v => allExposed (v.locs.filter (fun l' => !(l' ∈ batch)))
  | .unexposed _ .readWrite sh _ v => iprop(⌜sh v⌝ ∗ allExposed v.locs)
  | .exposed _ _ _ _ => iprop(True)

instance instLendPreLocsExposedPersistent (batch : List Loc) (lp : LendPre) :
    Persistent (lendPreLocsExposed (hlc := hlc) (GF := GF) batch lp) := by
  unfold lendPreLocsExposed
  cases lp with
  | unexposed _ m _ _ _ => cases m <;> infer_instance
  | exposed _ _ _ _ => infer_instance

/-- Receipt returned by `extStart` and consumed by `extRet` to restore lent cells. -/
inductive LendReceiptItem : Type 0 where
  | read (rid : Nat) (loc : Loc) (dq : DFrac) (val : Val)
  | write (loc : Loc) (val : Val) (shape : Val → Prop)
  | exposed (loc : Loc) (cellShape : ShapeRel)

def LendReceiptItem.loc : LendReceiptItem → Loc
  | .read _ l _ _ => l
  | .write l _ _ => l
  | .exposed l _ => l

def LendReceiptItem.isUnexposed : LendReceiptItem → Bool
  | .read _ _ _ _ => true
  | .write _ _ _ => true
  | .exposed _ _ => false

def LendReceiptItem.matchesSpec : LendReceiptItem → LendSpec → Prop
  | .read _ l _ _, s => s.loc = l ∧ s.mode = .readOnly
  | .write l _ sh, s => s.loc = l ∧ s.mode = .readWrite ∧ s.shape = sh
  | .exposed l _, s => s.loc = l

def LendReceiptsMatch (specs : List LendSpec) (rcpts : List LendReceiptItem) : Prop :=
  List.Forall₂ (fun s r => r.matchesSpec s) specs rcpts

/-- Stronger receipt-matching predicate against logical `LendPre` entries. -/
def LendReceiptItem.matchesPre : LendReceiptItem → LendPre → Prop
  | .read _ l dq v, .unexposed l' m _ dq' v' => l' = l ∧ m = .readOnly ∧ dq' = dq ∧ v' = v
  | .write l v sh, .unexposed l' m sh' _ v' => l' = l ∧ m = .readWrite ∧ sh' = sh ∧ v' = v
  | .exposed l sh, .exposed l' _ _ sh' => l' = l ∧ sh' = sh
  | _, _ => False

def LendReceiptsMatchPre (lends : List LendPre) (rcpts : List LendReceiptItem) : Prop :=
  List.Forall₂ (fun lp r => r.matchesPre lp) lends rcpts

theorem LendReceiptsMatchPre.toSpecs {lends : List LendPre} {rcpts : List LendReceiptItem}
    (h : LendReceiptsMatchPre lends rcpts) :
    LendReceiptsMatch (lends.map LendPre.toSpec) rcpts := by
  induction h with
  | nil => exact .nil
  | @cons lp r _ _ hsr _ ih =>
    apply List.Forall₂.cons _ ih
    cases r <;> cases lp
    · exact ⟨hsr.1, hsr.2.1⟩
    · exact hsr.elim
    · exact ⟨hsr.1, hsr.2.1, hsr.2.2.1⟩
    · exact hsr.elim
    · exact hsr.elim
    · exact hsr.1

theorem LendReceiptsMatchPre.unexposedLocs_eq {lends : List LendPre} {rcpts : List LendReceiptItem}
    (h : LendReceiptsMatchPre lends rcpts) :
    (rcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc =
      LendPre.unexposedLocs lends := by
  induction h with
  | nil => rfl
  | @cons lp r _ _ hsr _ ih =>
    cases r <;> cases lp
    · simp only [LendReceiptItem.isUnexposed, List.filter_cons, ↓reduceIte, List.map_cons,
        LendReceiptItem.loc, LendPre.unexposedLocs, List.filterMap_cons, hsr.1]
      congr 1
    · exact hsr.elim
    · simp only [LendReceiptItem.isUnexposed, List.filter_cons, ↓reduceIte, List.map_cons,
        LendReceiptItem.loc, LendPre.unexposedLocs, List.filterMap_cons, hsr.1]
      congr 1
    · exact hsr.elim
    · exact hsr.elim
    · simp only [LendReceiptItem.isUnexposed, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
        LendPre.unexposedLocs, List.filterMap_cons]
      exact ih

def lendReceiptRes : LendReceiptItem → IProp GF
  | .read rid l dq v => readReceipt rid l dq (.unexposed v)
  | .write l v _ => writeReceipt l (.unexposed v)
  | .exposed l sh => exposed l sh

/-- Postcondition resource for one unexposed lent cell receipt tied to its exact
    returned value `vOut` recorded in `TraceEvent.ret cid ret lentOut`. -/
def lendPostResAt : LendReceiptItem → Val → IProp GF
  | .read _ l dq v, vOut => iprop(⌜vOut = v⌝ ∗ l ↦{dq} v)
  | .write l _ sh, vOut => iprop(⌜sh vOut⌝ ∗ allExposed vOut.locs ∗ l ↦ vOut)
  | .exposed l sh, _ => exposed l sh

def lendPostRes : LendReceiptItem → IProp GF
  | .read _ l dq v => l ↦{dq} v
  | .write l _ sh => iprop(∃ v' : Val, ⌜sh v'⌝ ∗ allExposed v'.locs ∗ l ↦ v')
  | .exposed l sh => exposed l sh

theorem lendPostResAt_to_lendPostRes (r : LendReceiptItem) (vOut : Val) :
    lendPostResAt r vOut ⊢ lendPostRes r := by
  cases r with
  | read _ l dq v =>
    unfold lendPostResAt lendPostRes
    iintro ⟨_, Hl⟩
    iexact Hl
  | write l _ sh =>
    unfold lendPostResAt lendPostRes
    iintro ⟨%hsh, #Hexp, Hl⟩
    iexists vOut
    isplitr; · ipureintro; exact hsh
    iframe Hexp Hl
  | exposed l sh =>
    unfold lendPostResAt lendPostRes
    iintro H; iexact H

/-- Postcondition resource for a `LendPre` after `extRet` completes. -/
def lendPrePostRes : LendPre → IProp GF
  | .unexposed l .readOnly _ dq v => l ↦{dq} v
  | .unexposed l .readWrite sh _ _ => iprop(∃ v' : Val, ⌜sh v'⌝ ∗ allExposed v'.locs ∗ l ↦ v')
  | .exposed l _ _ cellSh => exposed l cellSh

end Assertions

/-! ## 4. Primitive `TWP` and `WP` rules -/

section PrimRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PionGS hlc GF]
local bi (IProp GF)
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}

/-- Helper: exclusive `heapElem l (.own 1) slot` implies `l` is allocated, matches `slot`,
    and has `c.lock = .idle`, `readCount rmap l = 0`, `wmap[l] = none`. -/
private theorem heapElem_one_idle {h : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    {l : Loc} {slot : HeapSlot} (hcons : HeapConsistent h ghMap rmap wmap expMap) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    heapElem l (.own 1) slot ⊢
      ⌜∃ c : Cell, Iris.Std.get? h l = some c ∧
        (if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
         else slot = .unexposed c.val) ∧
        c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ := by
  iintro ⟨Hgh, Hrm, Hwm, Hl⟩
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some slot⌝ $$ [Hgh Hl]
  · icases ghost_map_lookup $$ Hgh Hl with %hg
    ipureintro; exact hg
  have hc := hcons l
  cases hcell : Iris.Std.get? h l with
  | none =>
    rw [hcell] at hc
    rw [hc.1] at HgetGh; cases HgetGh
  | some c =>
    rw [hcell] at hc
    obtain ⟨ghVal, hgh_c, hexpPart, hlock_c⟩ := hc
    rw [hgh_c] at HgetGh; cases HgetGh
    have hslot_ok : if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
        else slot = .unexposed c.val := by
      cases he : c.exposed with
      | true => simp only [he, ↓reduceIte] at hexpPart ⊢; exact hexpPart.1
      | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at hexpPart ⊢; exact hexpPart.1
    cases hlk : c.lock with
    | idle =>
      rw [hlk] at hlock_c
      ipureintro
      exact ⟨c, rfl, hslot_ok, hlk, hlock_c.1, hlock_c.2⟩
    | reading n =>
      rw [hlk] at hlock_c
      have hpos : 0 < readCount rmap l := by omega
      obtain ⟨rid, dq', ov', hrm_get⟩ := exists_mem_of_readCount_pos rmap l hpos
      icases (BigSepM.bigSepM_delete hrm_get).mp $$ Hrm with ⟨Hentry, _⟩
      iexfalso
      iapply heapElem_one_excl l dq' _ ov' $$ [$Hl $Hentry]
    | writing =>
      rw [hlk] at hlock_c
      icases (BigSepM.bigSepM_delete hlock_c.2).mp $$ Hwm with ⟨Hw, _⟩
      iexfalso
      iapply heapElem_one_excl l (.own 1) _ _ $$ [$Hl $Hw]

/-- Helper: any fractional `heapElem l dq slot` implies `l` is allocated, matches `slot`,
    and is NOT `.writing`. -/
private theorem heapElem_frac_not_writing {h : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    {l : Loc} {dq : DFrac} {slot : HeapSlot} (hcons : HeapConsistent h ghMap rmap wmap expMap) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    heapElem l dq slot ⊢
      ⌜∃ c : Cell, Iris.Std.get? h l = some c ∧
        (if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
         else slot = .unexposed c.val) ∧
        c.lock ≠ .writing ∧ Iris.Std.get? wmap l = none⌝ := by
  iintro ⟨Hgh, Hwm, Hl⟩
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some slot⌝ $$ [Hgh Hl]
  · icases ghost_map_lookup $$ Hgh Hl with %hg
    ipureintro; exact hg
  have hc := hcons l
  cases hcell : Iris.Std.get? h l with
  | none =>
    rw [hcell] at hc
    rw [hc.1] at HgetGh; cases HgetGh
  | some c =>
    rw [hcell] at hc
    obtain ⟨ghVal, hgh_c, hexpPart, hlock_c⟩ := hc
    rw [hgh_c] at HgetGh; cases HgetGh
    have hslot_ok : if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
        else slot = .unexposed c.val := by
      cases he : c.exposed with
      | true => simp only [he, ↓reduceIte] at hexpPart ⊢; exact hexpPart.1
      | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at hexpPart ⊢; exact hexpPart.1
    cases hlk : c.lock with
    | idle =>
      simp only [hlk] at hlock_c
      ipureintro
      exact ⟨c, rfl, hslot_ok, (by rw [hlk]; intro h; cases h), hlock_c.2⟩
    | reading n =>
      simp only [hlk] at hlock_c
      ipureintro
      exact ⟨c, rfl, hslot_ok, (by rw [hlk]; intro h; cases h), hlock_c.2⟩
    | writing =>
      simp only [hlk] at hlock_c
      icases (BigSepM.bigSepM_delete hlock_c.2).mp $$ Hwm with ⟨Hw, _⟩
      iexfalso
      iapply heapElem_one_excl l dq _ _ $$ [$Hw $Hl]

/-- Helper: `exposed l sh` implies `l` is allocated, exposed with `c.shape = sh`,
    `ShapeRel.IsPreorder sh`, and `c.val.allLocs (isExposed h)`. -/
private theorem exposed_cell_info {h : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    {l : Loc} {sh : ShapeRel} (hcons : HeapConsistent h ghMap rmap wmap expMap) :
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗ exposed l sh ⊢
      ⌜∃ c : Cell, Iris.Std.get? h l = some c ∧ c.exposed = true ∧
        c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed h)⌝ := by
  iintro ⟨HexpA, Hexp⟩
  ihave %HgetExp : ⌜Iris.Std.get? expMap l = some sh⌝ $$ [HexpA Hexp]
  · unfold exposed
    icases ghost_map_lookup $$ HexpA Hexp with %hg
    ipureintro; exact hg
  have hc := hcons l
  cases hcell : Iris.Std.get? h l with
  | none =>
    rw [hcell] at hc
    rw [hc.2.1] at HgetExp; cases HgetExp
  | some c =>
    rw [hcell] at hc
    obtain ⟨_, _, hexpPart, _⟩ := hc
    cases hexp : c.exposed with
    | false =>
      simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
      rw [hexpPart.2] at HgetExp; cases HgetExp
    | true =>
      simp only [hexp, ↓reduceIte] at hexpPart
      rw [hexpPart.2.1] at HgetExp; cases HgetExp
      ipureintro
      exact ⟨c, rfl, hexp, rfl, hexpPart.2.2.1, hexpPart.2.2.2⟩

/-- Helper: modifying only `val` and/or `lock` of an existing cell `l` (preserving
    `exposed`) leaves `isExposed` unchanged everywhere. -/
private theorem isExposed_insert_same_exposed {h : PionMapF Cell} {l : Loc} {c c' : Cell}
    (hget : Iris.Std.get? h l = some c) (hexp : c'.exposed = c.exposed) (l' : Loc) :
    isExposed (Iris.Std.insert h l c') l' ↔ isExposed h l' := by
  by_cases hll : l' = l
  · subst l'
    constructor
    · rintro ⟨c1, hc1, he1⟩
      rw [LawfulPartialMap.get?_insert_eq rfl] at hc1; cases hc1
      exact ⟨c, hget, hexp ▸ he1⟩
    · rintro ⟨c1, hc1, he1⟩
      rw [hget] at hc1; cases hc1
      exact ⟨c', LawfulPartialMap.get?_insert_eq rfl, hexp.trans he1⟩
  · constructor
    · rintro ⟨c1, hc1, he1⟩
      rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll)] at hc1
      exact ⟨c1, hc1, he1⟩
    · rintro ⟨c1, hc1, he1⟩
      exact ⟨c1, by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hc1], he1⟩

/-- Single-cell update preservation for `HeapConsistent` when `c'.exposed = c0.exposed`. -/
private theorem HeapConsistent.update_same_exposed
    {h : PionMapF Cell} {ghMap ghMap' : PionMapF HeapSlot}
    {rmap rmap' : PionMapF (Loc × DFrac × HeapSlot)}
    {wmap wmap' : PionMapF HeapSlot} {expMap : PionMapF ShapeRel}
    {l : Loc} {c0 c' : Cell} {ghVal' : HeapSlot}
    (hcons : HeapConsistent h ghMap rmap wmap expMap)
    (hget0 : Iris.Std.get? h l = some c0)
    (hexp_eq : c'.exposed = c0.exposed)
    (hgh_ne : ∀ l', l' ≠ l → Iris.Std.get? ghMap' l' = Iris.Std.get? ghMap l')
    (hrc_ne : ∀ l', l' ≠ l → readCount rmap' l' = readCount rmap l')
    (hw_ne : ∀ l', l' ≠ l → Iris.Std.get? wmap' l' = Iris.Std.get? wmap l')
    (hgh_at : Iris.Std.get? ghMap' l = some ghVal')
    (hexp_at : if c'.exposed then
        (∃ v0, ghVal' = .exposed v0 ∧ c'.shape v0 c'.val) ∧
        Iris.Std.get? expMap l = some c'.shape ∧ ShapeRel.IsPreorder c'.shape ∧
        c'.val.allLocs (isExposed h)
      else ghVal' = .unexposed c'.val ∧ Iris.Std.get? expMap l = none)
    (hlk_at : match c'.lock with
      | .idle => readCount rmap' l = 0 ∧ Iris.Std.get? wmap' l = none
      | .reading n => readCount rmap' l = n + 1 ∧ Iris.Std.get? wmap' l = none
      | .writing => readCount rmap' l = 0 ∧ Iris.Std.get? wmap' l = some ghVal') :
    HeapConsistent (Iris.Std.insert h l c') ghMap' rmap' wmap' expMap := by
  intro l'
  have hisExp := isExposed_insert_same_exposed hget0 hexp_eq
  by_cases hll : l' = l
  · subst l'
    rw [LawfulPartialMap.get?_insert_eq rfl]
    refine ⟨ghVal', hgh_at, ?_, hlk_at⟩
    cases he : c'.exposed <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hexp_at ⊢
    · exact hexp_at
    · exact ⟨hexp_at.1, hexp_at.2.1, hexp_at.2.2.1,
        Val.allLocs_mono (fun x hx => (hisExp x).mpr hx) hexp_at.2.2.2⟩
  · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll),
        hgh_ne l' hll, hrc_ne l' hll, hw_ne l' hll]
    have hc := hcons l'
    cases hg : Iris.Std.get? h l' with
    | none => rw [hg] at hc; exact hc
    | some c1 =>
      rw [hg] at hc
      obtain ⟨gv1, hgv1, hexp1, hlk1⟩ := hc
      refine ⟨gv1, hgv1, ?_, hlk1⟩
      cases he1 : c1.exposed with
      | false => simp only [he1, Bool.false_eq_true, ↓reduceIte] at hexp1 ⊢; exact hexp1
      | true =>
        simp only [he1, ↓reduceIte] at hexp1 ⊢
        exact ⟨hexp1.1, hexp1.2.1, hexp1.2.2.1,
          Val.allLocs_mono (fun x hx => (hisExp x).mpr hx) hexp1.2.2.2⟩

/-- Overwriting key `0` in a singleton `PionMapF` replaces its value directly. -/
private theorem singleton_map_insert_eq {V : Type} (v₀ v₁ : V) :
    Iris.Std.insert (Iris.Std.insert (∅ : PionMapF V) 0 v₀) 0 v₁ =
      Iris.Std.insert (∅ : PionMapF V) 0 v₁ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change Iris.Std.get? (M := PionMapF) _ k = Iris.Std.get? (M := PionMapF) _ k
  by_cases hk : k = 0
  · subst hk; rw [LawfulPartialMap.get?_insert_eq rfl, LawfulPartialMap.get?_insert_eq rfl]
  · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hk),
        LawfulPartialMap.get?_insert_ne (Ne.symm hk),
        LawfulPartialMap.get?_insert_ne (Ne.symm hk)]

/-- Extract equality from the authoritative singleton map and a fragment at key `0`. -/
private theorem singleton_ghost_eq {V : Type} [GhostMapG GF Nat V PionMapF] (γ : GName) (v₀ v₁ : V) :
    (γ ↪●MAP (Iris.Std.insert (∅ : PionMapF V) 0 v₀)) ∗ (γ ↪◯MAP[0]{.own 1} v₁) ⊢
      ⌜v₀ = v₁⌝ := by
  iintro ⟨Ha, Hf⟩
  icases ghost_map_lookup $$ Ha Hf with %hg
  rw [LawfulPartialMap.get?_insert_eq rfl] at hg
  ipureintro; exact Option.some.inj hg

/-- Repack an unfolded `stateInterp` directly from its ghost components. -/
private theorem stateInterp_intro
    {heap : PionMapF Cell} {trace : Trace} {callbacks : List CallbackEntry} {ct : CodeTable}
    {nextTid : Nat}
    {ghMap : PionMapF HeapSlot} {rmap : PionMapF (Loc × DFrac × HeapSlot)}
    {wmap : PionMapF HeapSlot} {expMap : PionMapF ShapeRel}
    (hct : ct = PionGS.ct (hlc := hlc) (GF := GF))
    (hcons : HeapConsistent heap ghMap rmap wmap expMap) :
    (PionGS.traceName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF Trace) 0 trace)) ∗
    (PionGS.cbName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF (List CallbackEntry)) 0 callbacks)) ∗
    (∃ tidMap : PionMapF Unit,
      ⌜∀ t : Nat, Iris.Std.get? tidMap t = some () ↔ t % 2 = 0 ∧ t ≤ 2 * nextTid⌝ ∗
      (PionGS.tidName (hlc := hlc) (GF := GF) ↪●MAP tidMap)) ∗
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
    (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l ↦ ov ∈ wmap, heapElem l (.own 1) ov) ∗
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢
      ⌜ct = PionGS.ct (hlc := hlc) (GF := GF)⌝ ∗
      (PionGS.traceName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF Trace) 0 trace)) ∗
      (PionGS.cbName (hlc := hlc) (GF := GF) ↪●MAP (Iris.Std.insert (∅ : PionMapF (List CallbackEntry)) 0 callbacks)) ∗
      (∃ tidMap : PionMapF Unit,
        ⌜∀ t : Nat, Iris.Std.get? tidMap t = some () ↔ t % 2 = 0 ∧ t ≤ 2 * nextTid⌝ ∗
        (PionGS.tidName (hlc := hlc) (GF := GF) ↪●MAP tidMap)) ∗
      (∃ ghMap rmap wmap expMap,
        ⌜HeapConsistent heap ghMap rmap wmap expMap⌝ ∗
        (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
        (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
        (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
        (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
        ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
        ([∗map] l ↦ ov ∈ wmap, heapElem l (.own 1) ov) ∗
        ([∗map] l ↦ sh ∈ expMap, exposed l sh)) := by
  iintro ⟨Htr, Hcb, Htid, Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  isplitr; · ipureintro; exact hct
  iframe Htr Hcb Htid
  iexists ghMap, rmap, wmap, expMap
  isplitr; · ipureintro; exact hcons
  iframe Hgh HrA HwA HexpA Hrm Hwm HexpM

/-- Close the post-step value & empty-fork goal of `twp.lift_atomic_step`. -/
private theorem twp_atomic_ret_post (v : Val) (Φ : Val → IProp GF) :
    Φ v ⊢
      (∃ v' : Val, ⌜toVal (ITree.ret (E := PionE) v) = some v'⌝ ∧ Φ v') ∗
      [∗list] ef ∈ ([] : List Expr), WP ef @ s ; ⊤ [{ IrisGS_gen.forkPost Expr PionState Empty }] := by
  iintro HΦ
  isplitl [HΦ]
  · iexists v; isplit; · ipureintro; exact toVal_ret v
    iexact HΦ
  · isimp; itrivial

/-- First-order `WP` bind rule for `ITree.bind` (no manual evaluation context `K`). -/
theorem wp_bind_expr (e : Expr) (k : Val → Expr) (Φ : Val → IProp GF) :
    WP e @ s ; E {{ v, WP (k v) @ s ; E {{ Φ }} }} ⊢
      WP (e.bind k) @ s ; E {{ Φ }} := by
  iintro He
  iapply wp_bind (K := fun x : Expr => x.bind k)
  iapply wp_wand $$ He
  iintro %v Hv
  isimp only [ofVal_bind]
  iexact Hv

/-- First-order `TWP` bind rule for `ITree.bind` (no manual evaluation context `K`). -/
theorem twp_bind_expr (e : Expr) (k : Val → Expr) (Φ : Val → IProp GF) :
    WP e @ s ; E [{ v, WP (k v) @ s ; E [{ Φ }] }] ⊢
      WP (e.bind k) @ s ; E [{ Φ }] := by
  iintro He
  iapply twp.bind (K := fun x : Expr => x.bind k)
  iapply twp.wand $$ He
  iintro %v Hv
  isimp only [ofVal_bind]
  iexact Hv

/-- Helper: allocating a list of fresh exposed cells into `ghMap` (as `.exposed v`)
    and `expMap` (as `sh`) yields `exposed l sh ∗ exAcc l (.own 1) v` for every entry. -/
private theorem ghost_alloc_new_exposed
    (ghMap : PionMapF HeapSlot) (expMap : PionMapF ShapeRel)
    (entries : List (Loc × Val × ShapeRel))
    (hnd : (entries.map Prod.fst).Nodup)
    (hfresh : ∀ l v sh, (l, v, sh) ∈ entries →
      Iris.Std.get? ghMap l = none ∧ Iris.Std.get? expMap l = none) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢
      |==> ((PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP
              insertMany ghMap (entries.map fun p => (p.1, HeapSlot.exposed p.2.1))) ∗
            (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP
              insertMany expMap (entries.map fun p => (p.1, p.2.2))) ∗
            ([∗map] l ↦ sh ∈ insertMany expMap (entries.map fun p => (p.1, p.2.2)), exposed l sh) ∗
            ([∗list] p ∈ entries, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1)) := by
  induction entries generalizing ghMap expMap with
  | nil =>
    have h1 : insertMany ghMap (([] : List (Loc × Val × ShapeRel)).map fun p => (p.1, HeapSlot.exposed p.2.1)) = ghMap := rfl
    have h2 : insertMany expMap (([] : List (Loc × Val × ShapeRel)).map fun p => (p.1, p.2.2)) = expMap := rfl
    rw [h1, h2]
    iintro ⟨Hgh, HexpA, HexpM⟩
    imodintro
    iframe Hgh HexpA HexpM
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons hd tl ih =>
    have h1 : insertMany ghMap ((hd :: tl).map fun p => (p.1, HeapSlot.exposed p.2.1)) =
        insertMany (Iris.Std.insert ghMap hd.1 (.exposed hd.2.1)) (tl.map fun p => (p.1, HeapSlot.exposed p.2.1)) := rfl
    have h2 : insertMany expMap ((hd :: tl).map fun p => (p.1, p.2.2)) =
        insertMany (Iris.Std.insert expMap hd.1 hd.2.2) (tl.map fun p => (p.1, p.2.2)) := rfl
    rw [h1, h2]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ⟨hgh0, hexp0⟩ := hfresh hd.1 hd.2.1 hd.2.2 (List.mem_cons_self ..)
    have htl_fresh : ∀ l v sh, (l, v, sh) ∈ tl →
        Iris.Std.get? (Iris.Std.insert ghMap hd.1 (.exposed hd.2.1)) l = none ∧
        Iris.Std.get? (Iris.Std.insert expMap hd.1 hd.2.2) l = none := by
      intro l v sh hmem
      have hne : hd.1 ≠ l := fun heq => hnd.1 (List.mem_map.mpr ⟨(l, v, sh), hmem, heq.symm⟩)
      rw [LawfulPartialMap.get?_insert_ne hne, LawfulPartialMap.get?_insert_ne hne]
      exact hfresh l v sh (List.mem_cons_of_mem hd hmem)
    iintro ⟨Hgh, HexpA, HexpM⟩
    imod ghost_map_insert hd.1 (HeapSlot.exposed hd.2.1) hgh0 $$ Hgh with ⟨Hgh', Hhd_acc⟩
    imod ghost_map_insert hd.1 hd.2.2 hexp0 $$ HexpA with ⟨HexpA', Hhd_raw⟩
    imod ghost_map_elem_persist $$ Hhd_raw with #Hhd_exp
    ihave Hmap' : [∗map] l ↦ sh ∈ Iris.Std.insert expMap hd.1 hd.2.2, exposed l sh $$ [HexpM]
    · iapply (BigSepM.bigSepM_insert hexp0).mpr
      iframe HexpM
      unfold exposed; iexact Hhd_exp
    imod ih (Iris.Std.insert ghMap hd.1 (.exposed hd.2.1)) (Iris.Std.insert expMap hd.1 hd.2.2)
      hnd.2 htl_fresh $$ [$Hgh' $HexpA' $Hmap'] with ⟨Hgh'', HexpA'', HexpM'', Htl_res⟩
    imodintro
    iframe Hgh'' HexpA'' HexpM''
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hhd_acc]
    · isplitr
      · unfold exposed; iexact Hhd_exp
      · unfold exAcc; iexact Hhd_acc
    · iexact Htl_res

/-! #### `alloc` -/

theorem twp_alloc (v : Val) :
    (∀ l : Loc, l ↦ v -∗ Φ (.loc l)) ⊢ WP (allocE v) @ s ; E [{ Φ }] := by
  iintro HΦ
  iapply twp.lift_atomic_step (show toVal (allocE v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      obtain ⟨l, hl⟩ := exists_fresh_key σ₁.heap
      exact ⟨_, _, [], PionPrimStep.alloc_step hl⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : allocE v = lhs at Hstep
  cases Hstep with
  | alloc_step hfresh =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rename_i l
    have hfresh_gh : Iris.Std.get? ghMap l = none := by
      have hc := hcons l; rw [hfresh] at hc; exact hc.1
    imod ghost_map_insert l (HeapSlot.unexposed v) hfresh_gh $$ Hgh with ⟨Hgh', Hl⟩
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · have hcons' : HeapConsistent
          (Iris.Std.insert σ₁.heap l (Cell.mk v .idle false (fun _ _ => True)))
          (Iris.Std.insert ghMap l (.unexposed v)) rmap wmap expMap := by
        intro l'
        by_cases hll : l' = l
        · subst l'
          rw [LawfulPartialMap.get?_insert_eq rfl, LawfulPartialMap.get?_insert_eq rfl]
          have hc := hcons l; rw [hfresh] at hc
          refine ⟨.unexposed v, rfl, ?_, hc.2.2.1, hc.2.2.2⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hc.2.1⟩
        · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll),
              LawfulPartialMap.get?_insert_ne (Ne.symm hll)]
          have hc := hcons l'
          cases hg : Iris.Std.get? σ₁.heap l' with
          | none => rw [hg] at hc; exact hc
          | some c' =>
            rw [hg] at hc
            obtain ⟨gv', hgv', hexpPart, hlkPart⟩ := hc
            refine ⟨gv', hgv', ?_, hlkPart⟩
            cases hexp : c'.exposed with
            | false => simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart ⊢; exact hexpPart
            | true =>
              simp only [hexp, ↓reduceIte] at hexpPart ⊢
              refine ⟨hexpPart.1, hexpPart.2.1, hexpPart.2.2.1, ?_⟩
              refine Val.allLocs_mono (fun l'' hl'' => ?_) hexpPart.2.2.2
              obtain ⟨c'', hc'', he''⟩ := hl''
              have hne'' : l'' ≠ l := fun heq'' => by subst heq''; rw [hfresh] at hc''; cases hc''
              exact ⟨c'', by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hne''), hc''], he''⟩
      iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post (.loc l) Φ
    unfold pointsTo; iapply HΦ $$ Hl
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_alloc (v : Val) :
    (▷ ∀ l : Loc, l ↦ v -∗ Φ (.loc l)) ⊢ WP (allocE v) @ s ; E {{ Φ }} := by
  iintro HΦ
  iapply twp.wp_step _ (show toVal (allocE v) = none from toVal_vis _ _) $$ HΦ
  iapply twp_alloc v
  iintro %l Hl HΦ
  imodintro
  iapply HΦ $$ Hl

/-! #### Unified two-phase non-atomic reads & writes (both unexposed and exposed cells) -/

private theorem twp_readStart (l : Loc) (dq : DFrac) (slot : HeapSlot) :
    heapElem l dq slot ∗ (∀ rid : Nat, readReceipt rid l dq slot -∗ Φ .unit) ⊢
      WP (readStartE l) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (readStartE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
       else slot = .unexposed c.val) ∧
      c.lock ≠ .writing ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hwm Hl]
  · iapply heapElem_frac_not_writing hcons; iframe Hgh Hwm Hl
  obtain ⟨c0, hget0, _, hnw0, hw0⟩ := Hok
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      cases hlk0 : c0.lock with
      | idle => exact ⟨_, _, [], PionPrimStep.readStart_idle_step hget0 hlk0⟩
      | reading n => exact ⟨_, _, [], PionPrimStep.readStart_reading_step hget0 hlk0⟩
      | writing => exact (hnw0 hlk0).elim
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  have hinv : ∃ m : Nat,
      κ = [] ∧
      e₂ = ITree.ret .unit ∧
      σ₂ = { σ₁ with heap := Iris.Std.insert σ₁.heap l { c0 with lock := .reading m } } ∧
      eₜ = [] ∧ readCount rmap l = m := by
    generalize heq : readStartE l = lhs at Hstep
    cases Hstep with
    | readStart_idle_step hget hlock =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget
      have hc := hcons l; rw [hget0] at hc
      obtain ⟨_, _, _, hlkc⟩ := hc; simp only [hlock] at hlkc
      exact ⟨0, rfl, rfl, rfl, rfl, hlkc.1⟩
    | @readStart_reading_step _ _ n _ _ hget hlock =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget
      have hc := hcons l; rw [hget0] at hc
      obtain ⟨_, _, _, hlkc⟩ := hc; simp only [hlock] at hlkc
      exact ⟨n + 1, rfl, rfl, rfl, rfl, hlkc.1⟩
    | div_step => exact (ITree.vis_ne_div heq).elim
    | _ => cases (ITree.vis_inj heq).1
  obtain ⟨m, rfl, rfl, rfl, rfl, hrcm⟩ := hinv
  obtain ⟨rid, hrid⟩ := exists_fresh_key rmap
  imod ghost_map_insert rid (l, dq, slot) hrid $$ HrA with ⟨HrA', Hrcpt⟩
  imodintro
  isplitr; · itrivial
  have hc0 := hcons l; rw [hget0] at hc0
  obtain ⟨gv0, hgv0, hexp0, _⟩ := hc0
  have hcons' := hcons.update_same_exposed (c' := { c0 with lock := .reading m })
    (ghMap' := ghMap) (rmap' := Iris.Std.insert rmap rid (l, dq, slot)) (wmap' := wmap)
    (ghVal' := gv0)
    hget0 rfl (fun _ _ => rfl)
    (fun l' hll => readCount_insert_ne rmap rid hrid l l' (Ne.symm hll) dq slot)
    (fun _ _ => rfl) hgv0 hexp0
    ⟨by rw [readCount_insert_eq rmap rid hrid l dq slot, hrcm], hw0⟩
  isplitl [Htr Hcb Htid Hgh HrA' HwA HexpA Hrm Hwm HexpM Hl]
  · iapply stateInterp_intro hct hcons'
    iframe Htr Hcb Htid Hgh HrA' HwA HexpA Hwm HexpM
    iapply (BigSepM.bigSepM_insert hrid).mpr; iframe Hl Hrm
  · iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hrcpt

private theorem twp_readFinish_unexposed (rid : Nat) (l : Loc) (dq : DFrac) (v : Val) :
    readReceipt rid l dq (.unexposed v) ∗ (l ↦{dq} v -∗ Φ v) ⊢
      WP (readFinishE l) @ s ; E [{ Φ }] := by
  iintro ⟨Hrcpt, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (readFinishE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HgetR : ⌜Iris.Std.get? rmap rid = some (l, dq, .unexposed v)⌝ $$ [HrA Hrcpt]
  · icases ghost_map_lookup $$ HrA Hrcpt with %hg; ipureintro; exact hg
  have hrc_eq := readCount_delete_eq rmap rid l dq (.unexposed v) HgetR
  icases (BigSepM.bigSepM_delete HgetR).mp $$ Hrm with ⟨Hl, Hrm'⟩
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some (.unexposed v)⌝ $$ [Hgh Hl]
  · icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
  have hcell_info : ∃ c : Cell, ∃ n : Nat,
      Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = false ∧
      c.val = v ∧ c.lock = .reading n ∧ readCount (Iris.Std.delete rmap rid) l = n ∧
      Iris.Std.get? wmap l = none := by
    have hc := hcons l
    cases hg : Iris.Std.get? σ₁.heap l with
    | none => rw [hg] at hc; rw [hc.1] at HgetGh; cases HgetGh
    | some c =>
      rw [hg] at hc
      obtain ⟨gv, hgv, hexpPart, hlkPart⟩ := hc
      rw [hgv] at HgetGh; cases HgetGh
      cases hexp : c.exposed with
      | true =>
        simp only [hexp, ↓reduceIte] at hexpPart
        obtain ⟨_, heq, _⟩ := hexpPart.1; cases heq
      | false =>
        simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
        cases hexpPart.1
        cases hlk : c.lock with
        | idle => simp only [hlk] at hlkPart; omega
        | writing => simp only [hlk] at hlkPart; omega
        | reading n => simp only [hlk] at hlkPart; exact ⟨c, n, rfl, hexp, rfl, hlk, by omega, hlkPart.2⟩
  obtain ⟨c0, n0, hget0, hexp0, hval0, hlk0, hrc_del, hw0⟩ := hcell_info
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      cases n0 with
      | zero => exact ⟨_, _, [], PionPrimStep.readFinish_last_step hget0 hexp0 hlk0⟩
      | succ m => exact ⟨_, _, [], PionPrimStep.readFinish_more_step hget0 hexp0 hlk0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  have hinv : ∃ lk' : LockState,
      κ = [] ∧
      e₂ = ITree.ret c0.val ∧
      σ₂ = { σ₁ with heap := Iris.Std.insert σ₁.heap l { c0 with lock := lk' } } ∧
      eₜ = [] ∧
      match lk' with
      | .idle => readCount (Iris.Std.delete rmap rid) l = 0
      | .reading m => readCount (Iris.Std.delete rmap rid) l = m + 1
      | .writing => False := by
    generalize heq : readFinishE l = lhs at Hstep
    cases Hstep with
    | readFinish_last_step hget hexp hlock =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget; rw [hlk0] at hlock; cases hlock
      exact ⟨.idle, rfl, rfl, rfl, rfl, hrc_del⟩
    | @readFinish_more_step _ _ m _ _ hget hexp hlock =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget; rw [hlk0] at hlock; cases hlock
      exact ⟨.reading m, rfl, rfl, rfl, rfl, hrc_del⟩
    | readFinish_exposed_last_step hget hexp _ _ _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget; rw [hexp0] at hexp; cases hexp
    | readFinish_exposed_more_step hget hexp _ _ _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget; rw [hexp0] at hexp; cases hexp
    | div_step => exact (ITree.vis_ne_div heq).elim
    | _ => cases (ITree.vis_inj heq).1
  obtain ⟨lk', rfl, rfl, rfl, rfl, hlk'⟩ := hinv
  subst hval0
  imod ghost_map_delete $$ HrA Hrcpt with HrA'
  imodintro
  isplitr; · itrivial
  have hc0 := hcons l; rw [hget0] at hc0
  obtain ⟨gv0, hgv0, hexpPart0, _⟩ := hc0
  have hcons' := hcons.update_same_exposed (c' := { c0 with lock := lk' })
    (ghMap' := ghMap) (rmap' := Iris.Std.delete rmap rid) (wmap' := wmap) (ghVal' := gv0)
    hget0 rfl (fun _ _ => rfl)
    (fun l' hll => (readCount_delete_ne rmap rid l l' (Ne.symm hll) dq (.unexposed c0.val) HgetR).symm)
    (fun _ _ => rfl) hgv0 hexpPart0
    (by cases lk' with | idle => exact ⟨hlk', hw0⟩ | reading _ => exact ⟨hlk', hw0⟩ | writing => exact hlk'.elim)
  isplitl [Htr Hcb Htid Hgh HrA' HwA HexpA Hrm' Hwm HexpM]
  · iapply stateInterp_intro hct hcons'
    iframe Htr Hcb Htid Hgh HrA' HwA HexpA Hrm' Hwm HexpM
  · iapply twp_atomic_ret_post c0.val Φ; unfold pointsTo; iapply HΦ $$ Hl

private theorem twp_readFinish_exposed (rid : Nat) (l : Loc) (dq : DFrac) (v0 : Val) (sh : ShapeRel) :
    exposed l sh ∗ readReceipt rid l dq (.exposed v0) ∗
    (∀ v : Val, ⌜sh v0 v⌝ -∗ allExposed v.locs -∗ exAcc l dq v0 -∗ Φ v) ⊢
      WP (readFinishE l) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, Hrcpt, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (readFinishE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HexpM⟩ !>
  ihave %HgetR : ⌜Iris.Std.get? rmap rid = some (l, dq, .exposed v0)⌝ $$ [HrA Hrcpt]
  · icases ghost_map_lookup $$ HrA Hrcpt with %hg; ipureintro; exact hg
  have hrc_eq := readCount_delete_eq rmap rid l dq (.exposed v0) HgetR
  icases (BigSepM.bigSepM_delete HgetR).mp $$ Hrm with ⟨Hl, Hrm'⟩
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some (.exposed v0)⌝ $$ [Hgh Hl]
  · icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  obtain ⟨c0, hget0, hexp0, hsh0, hpre0, hval_locs0⟩ := Hinfo
  have hlock_info : sh v0 c0.val ∧ ∃ n : Nat, c0.lock = .reading n ∧
      readCount (Iris.Std.delete rmap rid) l = n ∧ Iris.Std.get? wmap l = none := by
    have hc := hcons l; rw [hget0] at hc
    obtain ⟨gv, hgv, hexpPart, hlkPart⟩ := hc
    rw [hgv] at HgetGh; cases HgetGh
    simp only [hexp0, ↓reduceIte] at hexpPart
    obtain ⟨v0', hv0eq, hsh_v0⟩ := hexpPart.1; cases hv0eq
    rw [hsh0] at hsh_v0
    refine ⟨hsh_v0, ?_⟩
    cases hlk : c0.lock with
    | idle => simp only [hlk] at hlkPart; omega
    | writing => simp only [hlk] at hlkPart; omega
    | reading n => simp only [hlk] at hlkPart; exact ⟨n, rfl, by omega, hlkPart.2⟩
  obtain ⟨hsh_v0_c0, n0, hlk0, hrc_del, hw0⟩ := hlock_info
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      cases n0 with
      | zero =>
        exact ⟨_, _, [], PionPrimStep.readFinish_exposed_last_step hget0 hexp0 hlk0
          (hsh0.symm ▸ hpre0.1 c0.val) hval_locs0⟩
      | succ m =>
        exact ⟨_, _, [], PionPrimStep.readFinish_exposed_more_step hget0 hexp0 hlk0
          (hsh0.symm ▸ hpre0.1 c0.val) hval_locs0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  have hinv : ∃ (lk' : LockState) (v : Val),
      κ = [] ∧
      e₂ = ITree.ret v ∧
      σ₂ = { σ₁ with heap := Iris.Std.insert σ₁.heap l { c0 with lock := lk' } } ∧
      eₜ = [] ∧ sh v0 v ∧ v.allLocs (isExposed σ₁.heap) ∧
      match lk' with
      | .idle => readCount (Iris.Std.delete rmap rid) l = 0
      | .reading m => readCount (Iris.Std.delete rmap rid) l = m + 1
      | .writing => False := by
    generalize heq : readFinishE l = lhs at Hstep
    cases Hstep with
    | @readFinish_exposed_last_step _ _ v _ _ hget hexp hlock hshv hlocsv =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget; rw [hlk0] at hlock; cases hlock
      have hsh_step : sh c0.val v := hsh0 ▸ hshv
      exact ⟨.idle, v, rfl, rfl, rfl, rfl, hpre0.2 v0 c0.val v hsh_v0_c0 hsh_step, hlocsv, hrc_del⟩
    | @readFinish_exposed_more_step _ _ m v _ _ hget hexp hlock hshv hlocsv =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget; rw [hlk0] at hlock; cases hlock
      have hsh_step : sh c0.val v := hsh0 ▸ hshv
      exact ⟨.reading m, v, rfl, rfl, rfl, rfl, hpre0.2 v0 c0.val v hsh_v0_c0 hsh_step, hlocsv, hrc_del⟩
    | readFinish_last_step hget hexp _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget; rw [hexp0] at hexp; cases hexp
    | readFinish_more_step hget hexp _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget; rw [hexp0] at hexp; cases hexp
    | div_step => exact (ITree.vis_ne_div heq).elim
    | _ => cases (ITree.vis_inj heq).1
  obtain ⟨lk', v, rfl, rfl, rfl, rfl, hshv', hlocsv, hlk'⟩ := hinv
  imod ghost_map_delete $$ HrA Hrcpt with HrA'
  imodintro
  isplitr; · itrivial
  have hc0 := hcons l; rw [hget0] at hc0
  obtain ⟨gv0, hgv0, hexpPart0, _⟩ := hc0
  have hcons' := hcons.update_same_exposed (c' := { c0 with lock := lk' })
    (ghMap' := ghMap) (rmap' := Iris.Std.delete rmap rid) (wmap' := wmap) (ghVal' := gv0)
    hget0 rfl (fun _ _ => rfl)
    (fun l' hll => (readCount_delete_ne rmap rid l l' (Ne.symm hll) dq (.exposed v0) HgetR).symm)
    (fun _ _ => rfl) hgv0 hexpPart0
    (by cases lk' with | idle => exact ⟨hlk', hw0⟩ | reading _ => exact ⟨hlk', hw0⟩ | writing => exact hlk'.elim)
  isplitl [Htr Hcb Htid Hgh HrA' HwA HexpA Hrm' Hwm]
  · iapply stateInterp_intro hct hcons'
    iframe Htr Hcb Htid Hgh HrA' HwA HexpA Hrm' Hwm HexpM
  · iapply twp_atomic_ret_post v Φ
    ihave #HvExp : allExposed v.locs $$ []
    · iapply allExposed_of_lookup expMap v.locs
        (fun l' hl' => (hcons.isExposed_iff l').mp (hlocsv l' hl')) $$ HexpM
    unfold exAcc; iapply HΦ $$ %v %hshv' HvExp Hl

private theorem twp_writeStart (l : Loc) (slot : HeapSlot) :
    heapElem l (.own 1) slot ∗ (writeReceipt l slot -∗ Φ .unit) ⊢
      WP (writeStartE l) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (writeStartE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0, slot = .exposed v0 ∧ c.shape v0 c.val
       else slot = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; iframe Hgh Hrm Hwm Hl
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some slot⌝ $$ [Hgh Hl]
  · icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
  obtain ⟨c0, hget0, _, hlk0, hrc0, hw0⟩ := Hok
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.writeStart_step hget0 hlk0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : writeStartE l = lhs at Hstep
  cases Hstep with
  | writeStart_step hget hlock =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    imod ghost_map_insert l slot hw0 $$ HwA with ⟨HwA', Hwrcpt⟩
    imodintro
    isplitr; · itrivial
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨gv0, hgv0, hexpPart0, _⟩ := hc0
    rw [hgv0] at HgetGh; cases HgetGh
    have hcons' := hcons.update_same_exposed (c' := { c0 with lock := .writing })
      (ghMap' := ghMap) (rmap' := rmap) (wmap' := Iris.Std.insert wmap l slot) (ghVal' := slot)
      hget0 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll))
      hgv0 hexpPart0 ⟨hrc0, LawfulPartialMap.get?_insert_eq rfl⟩
    isplitl [Htr Hcb Htid Hgh HrA HwA' HexpA Hrm Hwm HexpM Hl]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh HrA HwA' HexpA Hrm HexpM
      iapply (BigSepM.bigSepM_insert hw0).mpr; iframe Hl Hwm
    · iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hwrcpt
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

private theorem twp_writeFinish_unexposed (l : Loc) (v0 v : Val) :
    writeReceipt l (.unexposed v0) ∗ (l ↦ v -∗ Φ .unit) ⊢
      WP (writeFinishE l v) @ s ; E [{ Φ }] := by
  iintro ⟨Hwrcpt, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (writeFinishE l v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HgetW : ⌜Iris.Std.get? wmap l = some (.unexposed v0)⌝ $$ [HwA Hwrcpt]
  · icases ghost_map_lookup $$ HwA Hwrcpt with %hg; ipureintro; exact hg
  icases (BigSepM.bigSepM_delete HgetW).mp $$ Hwm with ⟨Hl, Hwm'⟩
  have hcell_info : ∃ c : Cell,
      Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = false ∧
      c.val = v0 ∧ c.lock = .writing ∧ readCount rmap l = 0 ∧
      Iris.Std.get? expMap l = none := by
    have hc := hcons l
    cases hg : Iris.Std.get? σ₁.heap l with
    | none => rw [hg] at hc; rw [hc.2.2.2] at HgetW; cases HgetW
    | some c =>
      rw [hg] at hc
      obtain ⟨gv, _, hexpPart, hlkPart⟩ := hc
      cases hlk : c.lock with
      | idle => simp only [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
      | reading _ => simp only [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
      | writing =>
        simp only [hlk] at hlkPart
        rw [hlkPart.2] at HgetW; cases HgetW
        cases hexp : c.exposed with
        | true =>
          simp only [hexp, ↓reduceIte] at hexpPart
          obtain ⟨_, heq, _⟩ := hexpPart.1; cases heq
        | false =>
          simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
          cases hexpPart.1
          exact ⟨c, rfl, hexp, rfl, hlk, hlkPart.1, hexpPart.2⟩
  obtain ⟨c0, hget0, hexp0, hval0, hlk0, hrc0, hexpN0⟩ := hcell_info
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.writeFinish_step hget0 hlk0 (by intro h; rw [hexp0] at h; cases h)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : writeFinishE l v = lhs at Hstep
  cases Hstep with
  | writeFinish_step hget hlock _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    imod ghost_map_delete $$ HwA Hwrcpt with HwA'
    imod ghost_map_update (HeapSlot.unexposed v) $$ Hgh Hl with ⟨Hgh', Hl'⟩
    imodintro
    isplitr; · itrivial
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v, lock := .idle })
      (ghMap' := Iris.Std.insert ghMap l (.unexposed v)) (rmap' := rmap)
      (wmap' := Iris.Std.delete wmap l) (ghVal' := .unexposed v)
      hget0 rfl
      (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl)
      (fun l' hll => LawfulPartialMap.get?_delete_ne (Ne.symm hll))
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hexpN0⟩)
      ⟨hrc0, LawfulPartialMap.get?_delete_eq rfl⟩
    isplitl [Htr Hcb Htid Hgh' HrA HwA' HexpA Hrm Hwm' HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA' HexpA Hrm Hwm' HexpM
    · iapply twp_atomic_ret_post .unit Φ; unfold pointsTo; iapply HΦ $$ Hl'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

private theorem twp_writeFinish_exposed (l : Loc) (v0 v : Val) :
    writeReceipt l (.exposed v0) ∗ allExposed v.locs ∗
    (exAcc l (.own 1) v -∗ Φ .unit) ⊢
      WP (writeFinishE l v) @ s ; E [{ Φ }] := by
  iintro ⟨Hwrcpt, #HvExp, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (writeFinishE l v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HgetW : ⌜Iris.Std.get? wmap l = some (.exposed v0)⌝ $$ [HwA Hwrcpt]
  · icases ghost_map_lookup $$ HwA Hwrcpt with %hg; ipureintro; exact hg
  icases (BigSepM.bigSepM_delete HgetW).mp $$ Hwm with ⟨Hl, Hwm'⟩
  have hcell_info : ∃ c : Cell,
      Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.lock = .writing ∧ readCount rmap l = 0 ∧
      Iris.Std.get? expMap l = some c.shape ∧ ShapeRel.IsPreorder c.shape := by
    have hc := hcons l
    cases hg : Iris.Std.get? σ₁.heap l with
    | none => rw [hg] at hc; rw [hc.2.2.2] at HgetW; cases HgetW
    | some c =>
      rw [hg] at hc
      obtain ⟨gv, _, hexpPart, hlkPart⟩ := hc
      cases hlk : c.lock with
      | idle => simp only [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
      | reading _ => simp only [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
      | writing =>
        simp only [hlk] at hlkPart
        rw [hlkPart.2] at HgetW; cases HgetW
        cases hexp : c.exposed with
        | false =>
          simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
          cases hexpPart.1
        | true =>
          simp only [hexp, ↓reduceIte] at hexpPart
          exact ⟨c, rfl, hexp, hlk, hlkPart.1, hexpPart.2.1, hexpPart.2.2.1⟩
  obtain ⟨c0, hget0, hexp0, hlk0, hrc0, hexp_get0, hpre0⟩ := hcell_info
  ihave %HvExpPure : ⌜∀ l' ∈ v.locs, ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap v.locs $$ [$HexpA $HvExp]
  have hv_allLocs : v.allLocs (isExposed σ₁.heap) :=
    fun l' hl' => (hcons.isExposed_iff l').mpr (HvExpPure l' hl')
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.writeFinish_step hget0 hlk0 (fun _ => hv_allLocs)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : writeFinishE l v = lhs at Hstep
  cases Hstep with
  | writeFinish_step hget hlock hexpOk =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    have hlocs_c0 := hexpOk hexp0
    imod ghost_map_delete $$ HwA Hwrcpt with HwA'
    imod ghost_map_update (HeapSlot.exposed v) $$ Hgh Hl with ⟨Hgh', Hl'⟩
    imodintro
    isplitr; · itrivial
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v, lock := .idle })
      (ghMap' := Iris.Std.insert ghMap l (.exposed v)) (rmap' := rmap)
      (wmap' := Iris.Std.delete wmap l) (ghVal' := .exposed v)
      hget0 rfl
      (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl)
      (fun l' hll => LawfulPartialMap.get?_delete_ne (Ne.symm hll))
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, ↓reduceIte]; exact ⟨⟨v, rfl, hpre0.1 v⟩, hexp_get0, hpre0, hlocs_c0⟩)
      ⟨hrc0, LawfulPartialMap.get?_delete_eq rfl⟩
    isplitl [Htr Hcb Htid Hgh' HrA HwA' HexpA Hrm Hwm' HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA' HexpA Hrm Hwm' HexpM
    · iapply twp_atomic_ret_post .unit Φ; unfold exAcc; iapply HΦ $$ Hl'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

private theorem readE_eq_bind (l : Loc) :
    readE l = (readStartE l).bind (fun _ => readFinishE l) := by
  unfold readE readStartE readFinishE
  rw [itree_vis_bind]; congr 1; funext _; rw [itree_ret_bind]

private theorem writeE_eq_bind (l : Loc) (v : Val) :
    writeE l v = (writeStartE l).bind (fun _ => writeFinishE l v) := by
  unfold writeE writeStartE writeFinishE
  rw [itree_vis_bind]; congr 1; funext _; rw [itree_ret_bind]

/-- User-facing non-atomic read rule on unexposed cells (TWP). -/
theorem twp_read (l : Loc) (dq : DFrac) (v : Val) :
    (l ↦{dq} v) ∗ (l ↦{dq} v -∗ Φ v) ⊢ WP (readE l) @ s ; E [{ Φ }] := by
  rw [readE_eq_bind]; iintro ⟨Hl, HΦ⟩
  iapply twp_bind_expr
  iapply twp_readStart l dq (.unexposed v)
  isplitl [Hl]; · isimp only [pointsTo] at Hl; iexact Hl
  iintro %rid Hrcpt
  iapply twp_readFinish_unexposed rid l dq v $$ [$Hrcpt $HΦ]

/-- User-facing non-atomic read rule on unexposed cells (WP). -/
theorem wp_read (l : Loc) (dq : DFrac) (v : Val) :
    (▷ (l ↦{dq} v)) ∗ (▷ (l ↦{dq} v -∗ Φ v)) ⊢ WP (readE l) @ s ; E {{ Φ }} := by
  rw [readE_eq_bind]; iintro ⟨>Hl, HΦ⟩
  iapply wp_bind_expr
  iapply twp.wp_step _ (show toVal (readStartE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_readStart l dq (.unexposed v)
  isplitl [Hl]; · isimp only [pointsTo] at Hl; iexact Hl
  iintro %rid Hrcpt HΦ; imodintro; iapply twp.to_wp
  iapply twp_readFinish_unexposed rid l dq v $$ [$Hrcpt $HΦ]

/-- User-facing non-atomic write rule on unexposed cells (TWP). -/
theorem twp_write (l : Loc) (v0 v : Val) :
    (l ↦ v0) ∗ (l ↦ v -∗ Φ .unit) ⊢ WP (writeE l v) @ s ; E [{ Φ }] := by
  rw [writeE_eq_bind]; iintro ⟨Hl, HΦ⟩
  iapply twp_bind_expr
  iapply twp_writeStart l (.unexposed v0)
  isplitl [Hl]; · isimp only [pointsTo] at Hl; iexact Hl
  iintro Hwrcpt
  iapply twp_writeFinish_unexposed l v0 v $$ [$Hwrcpt $HΦ]

/-- User-facing non-atomic write rule on unexposed cells (WP). -/
theorem wp_write (l : Loc) (v0 v : Val) :
    (▷ (l ↦ v0)) ∗ (▷ (l ↦ v -∗ Φ .unit)) ⊢ WP (writeE l v) @ s ; E {{ Φ }} := by
  rw [writeE_eq_bind]; iintro ⟨>Hl, HΦ⟩
  iapply wp_bind_expr
  iapply twp.wp_step _ (show toVal (writeStartE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_writeStart l (.unexposed v0)
  isplitl [Hl]; · isimp only [pointsTo] at Hl; iexact Hl
  iintro Hwrcpt HΦ; imodintro; iapply twp.to_wp
  iapply twp_writeFinish_unexposed l v0 v $$ [$Hwrcpt $HΦ]

/-- Non-atomic read on an exposed cell: requires persistent `exposed l sh` AND
    fractional access permission `exAcc l dq v0`; yields `v` satisfying `sh v0 v`
    and `allExposed v.locs`, and returns `exAcc l dq v0`. -/
theorem twp_read_exposed (l : Loc) (dq : DFrac) (v0 : Val) (sh : ShapeRel) :
    exposed l sh ∗ exAcc l dq v0 ∗
    (∀ v : Val, ⌜sh v0 v⌝ -∗ allExposed v.locs -∗ exAcc l dq v0 -∗ Φ v) ⊢
      WP (readE l) @ s ; E [{ Φ }] := by
  rw [readE_eq_bind]; iintro ⟨#Hexp, Hacc, HΦ⟩
  iapply twp_bind_expr
  iapply twp_readStart l dq (.exposed v0)
  isplitl [Hacc]; · isimp only [exAcc] at Hacc; iexact Hacc
  iintro %rid Hrcpt
  iapply twp_readFinish_exposed rid l dq v0 sh; iframe Hexp Hrcpt HΦ

theorem wp_read_exposed (l : Loc) (dq : DFrac) (v0 : Val) (sh : ShapeRel) :
    exposed l sh ∗ (▷ exAcc l dq v0) ∗
    (▷ ∀ v : Val, ⌜sh v0 v⌝ -∗ allExposed v.locs -∗ exAcc l dq v0 -∗ Φ v) ⊢
      WP (readE l) @ s ; E {{ Φ }} := by
  rw [readE_eq_bind]; iintro ⟨#Hexp, >Hacc, HΦ⟩
  iapply wp_bind_expr
  iapply twp.wp_step _ (show toVal (readStartE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_readStart l dq (.exposed v0)
  isplitl [Hacc]; · isimp only [exAcc] at Hacc; iexact Hacc
  iintro %rid Hrcpt HΦ; imodintro; iapply twp.to_wp
  iapply twp_readFinish_exposed rid l dq v0 sh; iframe Hexp Hrcpt HΦ

/-- Non-atomic write on an exposed cell: requires exclusive `exAcc l (.own 1) v0`
    and `allExposed v.locs` (NO shape check — Pion can e.g. push to an exposed
    array), updating the baseline to `exAcc l (.own 1) v`. -/
theorem twp_write_exposed (l : Loc) (v0 v : Val) :
    exAcc l (.own 1) v0 ∗ allExposed v.locs ∗
    (exAcc l (.own 1) v -∗ Φ .unit) ⊢
      WP (writeE l v) @ s ; E [{ Φ }] := by
  rw [writeE_eq_bind]; iintro ⟨Hacc, #HvExp, HΦ⟩
  iapply twp_bind_expr
  iapply twp_writeStart l (.exposed v0)
  isplitl [Hacc]; · isimp only [exAcc] at Hacc; iexact Hacc
  iintro Hwrcpt
  iapply twp_writeFinish_exposed l v0 v
  iframe Hwrcpt HvExp HΦ

theorem wp_write_exposed (l : Loc) (v0 v : Val) :
    (▷ exAcc l (.own 1) v0) ∗ allExposed v.locs ∗
    (▷ (exAcc l (.own 1) v -∗ Φ .unit)) ⊢
      WP (writeE l v) @ s ; E {{ Φ }} := by
  rw [writeE_eq_bind]; iintro ⟨>Hacc, #HvExp, HΦ⟩
  iapply wp_bind_expr
  iapply twp.wp_step _ (show toVal (writeStartE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_writeStart l (.exposed v0)
  isplitl [Hacc]; · isimp only [exAcc] at Hacc; iexact Hacc
  iintro Hwrcpt HΦ; imodintro; iapply twp.to_wp
  iapply twp_writeFinish_exposed l v0 v
  iframe Hwrcpt HvExp HΦ

/-! #### Single-step atomic operations (`atomicRead`, `atomicWrite`, `cas`, `rmw`) -/

theorem twp_atomicRead (l : Loc) (v : Val) :
    (l ↦ v) ∗ (l ↦ v -∗ Φ v) ⊢ WP (atomicReadE l) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (atomicReadE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0, HeapSlot.unexposed v = .exposed v0 ∧ c.shape v0 c.val
       else HeapSlot.unexposed v = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, _, _⟩ := Hok
  have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v := by
    cases he : c0.exposed with
    | true => simp [he] at hov0
    | false => simp [he] at hov0; exact ⟨rfl, hov0.symm⟩
  isplitr
  · ipureintro
    cases s with | MaybeStuck => trivial | NotStuck => exact ⟨_, _, [], PionPrimStep.atomicRead_step hget0 hexp0 hlk0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : atomicReadE l = lhs at Hstep
  cases Hstep with
  | atomicRead_step hget _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget; subst hval0
    imodintro; isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post c0.val Φ; iapply HΦ $$ Hl
  | atomicRead_exposed_step hget hexp _ _ _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget; rw [hexp0] at hexp; cases hexp
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_atomicRead (l : Loc) (v : Val) :
    (▷ (l ↦ v)) ∗ (▷ (l ↦ v -∗ Φ v)) ⊢ WP (atomicReadE l) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (atomicReadE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_atomicRead l v $$ [$Hl]
  iintro Hl HΦ; imodintro; iapply HΦ $$ Hl

/-- Atomic read on an exposed cell: returns `v` satisfying `sh v0 v` and `allExposed v.locs`. -/
theorem twp_atomicRead_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) :
    exposed l sh ∗ exAcc l (.own 1) v0 ∗
    (∀ v : Val, ⌜sh v0 v⌝ -∗ allExposed v.locs -∗ exAcc l (.own 1) v0 -∗ Φ v) ⊢
      WP (atomicReadE l) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, Hacc, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (atomicReadE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0', HeapSlot.exposed v0 = .exposed v0' ∧ c.shape v0' c.val
       else HeapSlot.exposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hacc]
  · iapply heapElem_one_idle hcons; isimp only [exAcc] at Hacc; iframe Hgh Hrm Hwm Hacc
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  obtain ⟨c0, hget0, hov0, hlk0, _, _⟩ := Hok
  obtain ⟨c1, hget1, hexp1, hsh1, hpre1, hval_locs1⟩ := Hinfo
  rw [hget0] at hget1; cases hget1
  simp only [hexp1, ↓reduceIte] at hov0
  obtain ⟨v0', hv0eq, hsh_v0_c0⟩ := hov0; cases hv0eq
  rw [hsh1] at hsh_v0_c0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.atomicRead_exposed_step hget0 hexp1 hlk0
        (hsh1.symm ▸ hpre1.1 c0.val) hval_locs1⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : atomicReadE l = lhs at Hstep
  cases Hstep with
  | @atomicRead_exposed_step _ _ v _ _ hget _ _ hshv hlocsv =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    imodintro; isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post v Φ
      ihave #HvExp : allExposed v.locs $$ []
      · iapply allExposed_of_lookup expMap v.locs
          (fun l' hl' => (hcons.isExposed_iff l').mp (hlocsv l' hl')) $$ HexpM
      have hshv' : sh v0 v := hpre1.2 v0 c0.val v hsh_v0_c0 (hsh1 ▸ hshv)
      iapply HΦ $$ %v %hshv' HvExp Hacc
  | atomicRead_step hget hexp _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget; rw [hexp1] at hexp; cases hexp
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_atomicRead_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) :
    exposed l sh ∗ (▷ exAcc l (.own 1) v0) ∗
    (▷ ∀ v : Val, ⌜sh v0 v⌝ -∗ allExposed v.locs -∗ exAcc l (.own 1) v0 -∗ Φ v) ⊢
      WP (atomicReadE l) @ s ; E {{ Φ }} := by
  iintro ⟨#Hexp, >Hacc, HΦ⟩
  iapply twp.wp_step _ (show toVal (atomicReadE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_atomicRead_exposed l v0 sh; iframe Hexp Hacc
  iintro %v %hsh #HvExp Hacc HΦ; imodintro; iapply HΦ $$ %v %hsh HvExp Hacc

theorem twp_atomicWrite (l : Loc) (v0 v : Val) :
    (l ↦ v0) ∗ (l ↦ v -∗ Φ .unit) ⊢ WP (atomicWriteE l v) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (atomicWriteE l v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v', HeapSlot.unexposed v0 = .exposed v' ∧ c.shape v' c.val
       else HeapSlot.unexposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  have hexp0 : c0.exposed = false := by cases he : c0.exposed with | true => simp [he] at hov0 | false => rfl
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.atomicWrite_step hget0 hlk0 (by intro h; rw [hexp0] at h; cases h)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : atomicWriteE l v = lhs at Hstep
  cases Hstep with
  | atomicWrite_step hget _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    unfold pointsTo
    imod ghost_map_update (HeapSlot.unexposed v) $$ Hgh Hl with ⟨Hgh', Hl'⟩
    imodintro; isplitr; · itrivial
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v })
      (ghMap' := Iris.Std.insert ghMap l (.unexposed v)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .unexposed v)
      hget0 rfl (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hexpPart0.2⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hl'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_atomicWrite (l : Loc) (v0 v : Val) :
    (▷ (l ↦ v0)) ∗ (▷ (l ↦ v -∗ Φ .unit)) ⊢ WP (atomicWriteE l v) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (atomicWriteE l v) = none from toVal_vis _ _) $$ HΦ
  iapply twp_atomicWrite l v0 v $$ [$Hl]
  iintro Hl HΦ; imodintro; iapply HΦ $$ Hl

/-- Atomic write on an exposed cell: checks `allExposed v.locs` only (NO shape check),
    updating `exAcc l (.own 1) v0` to `exAcc l (.own 1) v`. -/
theorem twp_atomicWrite_exposed (l : Loc) (v0 v : Val) :
    exAcc l (.own 1) v0 ∗ allExposed v.locs ∗
    (exAcc l (.own 1) v -∗ Φ .unit) ⊢
      WP (atomicWriteE l v) @ s ; E [{ Φ }] := by
  iintro ⟨Hacc, #HvExp, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (atomicWriteE l v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0', HeapSlot.exposed v0 = .exposed v0' ∧ c.shape v0' c.val
       else HeapSlot.exposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hacc]
  · iapply heapElem_one_idle hcons; isimp only [exAcc] at Hacc; iframe Hgh Hrm Hwm Hacc
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  have hexp0 : c0.exposed = true := by
    cases he : c0.exposed with
    | true => rfl
    | false => simp [he] at hov0
  have hc0 := hcons l; rw [hget0] at hc0
  obtain ⟨_, _, hexpPart0, _⟩ := hc0
  simp only [hexp0, ↓reduceIte] at hexpPart0
  obtain ⟨_, hexp_get0, hpre0, _⟩ := hexpPart0
  ihave %HvExpPure : ⌜∀ l' ∈ v.locs, ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap v.locs $$ [$HexpA $HvExp]
  have hv_allLocs : v.allLocs (isExposed σ₁.heap) :=
    fun l' hl' => (hcons.isExposed_iff l').mpr (HvExpPure l' hl')
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.atomicWrite_step hget0 hlk0 (fun _ => hv_allLocs)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : atomicWriteE l v = lhs at Hstep
  cases Hstep with
  | atomicWrite_step hget _ hexpOk =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    have hlocs_c0 := hexpOk hexp0
    unfold exAcc
    imod ghost_map_update (HeapSlot.exposed v) $$ Hgh Hacc with ⟨Hgh', Hacc'⟩
    imodintro; isplitr; · itrivial
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v })
      (ghMap' := Iris.Std.insert ghMap l (.exposed v)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .exposed v)
      hget0 rfl (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, ↓reduceIte]; exact ⟨⟨v, rfl, hpre0.1 v⟩, hexp_get0, hpre0, hlocs_c0⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hacc'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_atomicWrite_exposed (l : Loc) (v0 v : Val) :
    (▷ exAcc l (.own 1) v0) ∗ allExposed v.locs ∗
    (▷ (exAcc l (.own 1) v -∗ Φ .unit)) ⊢
      WP (atomicWriteE l v) @ s ; E {{ Φ }} := by
  iintro ⟨>Hacc, #HvExp, HΦ⟩
  iapply twp.wp_step _ (show toVal (atomicWriteE l v) = none from toVal_vis _ _) $$ HΦ
  iapply twp_atomicWrite_exposed l v0 v
  iframe Hacc HvExp
  iintro Hacc' HΦ; imodintro; iapply HΦ $$ Hacc'

theorem twp_cas_suc (l : Loc) (v0 expected desired : Val) (heq_val : v0 = expected) :
    (l ↦ v0) ∗ (l ↦ desired -∗ Φ (.bool true)) ⊢
      WP (casE l expected desired) @ s ; E [{ Φ }] := by
  subst heq_val
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (casE l v0 desired) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v', HeapSlot.unexposed v0 = .exposed v' ∧ c.shape v' c.val
       else HeapSlot.unexposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
    cases he : c0.exposed with
    | true => simp [he] at hov0
    | false => simp [he] at hov0; exact ⟨rfl, hov0.symm⟩
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.cas_suc_step hget0 hlk0 (fun _ => hval0)
        (by intro h; rw [hexp0] at h; cases h) (by intro h; rw [hexp0] at h; cases h)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : casE l v0 desired = lhs at Hstep
  cases Hstep with
  | cas_suc_step hget _ _ _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    unfold pointsTo
    imod ghost_map_update (HeapSlot.unexposed desired) $$ Hgh Hl with ⟨Hgh', Hl'⟩
    imodintro; isplitr; · itrivial
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := desired })
      (ghMap' := Iris.Std.insert ghMap l (.unexposed desired)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .unexposed desired)
      hget0 rfl (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hexpPart0.2⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post (.bool true) Φ; iapply HΦ $$ Hl'
  | cas_fail_step hget _ hne _ _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget; exact (hne hexp0 hval0).elim
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_cas_suc (l : Loc) (v0 expected desired : Val) (heq_val : v0 = expected) :
    (▷ (l ↦ v0)) ∗ (▷ (l ↦ desired -∗ Φ (.bool true))) ⊢
      WP (casE l expected desired) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (casE l expected desired) = none from toVal_vis _ _) $$ HΦ
  iapply twp_cas_suc l v0 expected desired heq_val $$ [$Hl]
  iintro Hl HΦ; imodintro; iapply HΦ $$ Hl

theorem twp_cas_fail (l : Loc) (v0 expected desired : Val) (hne : v0 ≠ expected) :
    (l ↦ v0) ∗ (l ↦ v0 -∗ Φ (.bool false)) ⊢
      WP (casE l expected desired) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (casE l expected desired) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v', HeapSlot.unexposed v0 = .exposed v' ∧ c.shape v' c.val
       else HeapSlot.unexposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, _, _⟩ := Hok
  have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
    cases he : c0.exposed with
    | true => simp [he] at hov0
    | false => simp [he] at hov0; exact ⟨rfl, hov0.symm⟩
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.cas_fail_step hget0 hlk0
        (fun _ => hval0.symm ▸ hne) (fun h => by rw [hexp0] at h; cases h)
        (fun h => by rw [hexp0] at h; cases h)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : casE l expected desired = lhs at Hstep
  cases Hstep with
  | cas_fail_step hget _ _ _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imodintro; isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post (.bool false) Φ; iapply HΦ $$ Hl
  | cas_suc_step hget _ hv _ _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget; exact (hne (hval0.symm.trans (hv hexp0))).elim
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_cas_fail (l : Loc) (v0 expected desired : Val) (hne : v0 ≠ expected) :
    (▷ (l ↦ v0)) ∗ (▷ (l ↦ v0 -∗ Φ (.bool false))) ⊢
      WP (casE l expected desired) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (casE l expected desired) = none from toVal_vis _ _) $$ HΦ
  iapply twp_cas_fail l v0 expected desired hne $$ [$Hl]
  iintro Hl HΦ; imodintro; iapply HΦ $$ Hl

/-- CAS on an exposed cell: succeeds (updating baseline to `desired`, with `sh v0 expected`)
    or fails (keeping `exAcc l (.own 1) v0`, with `∃ v', sh v0 v' ∧ v' ≠ expected`).
    Checks `allExposed desired.locs` only (NO shape restriction on `desired`). -/
theorem twp_cas_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) (expected desired : Val) :
    exposed l sh ∗ exAcc l (.own 1) v0 ∗ allExposed desired.locs ∗
    ((⌜sh v0 expected⌝ -∗ exAcc l (.own 1) desired -∗ Φ (.bool true)) ∧
     (⌜∃ v', sh v0 v' ∧ v' ≠ expected⌝ -∗ exAcc l (.own 1) v0 -∗ Φ (.bool false))) ⊢
      WP (casE l expected desired) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, Hacc, #HdExp, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (casE l expected desired) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0', HeapSlot.exposed v0 = .exposed v0' ∧ c.shape v0' c.val
       else HeapSlot.exposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hacc]
  · iapply heapElem_one_idle hcons; isimp only [exAcc] at Hacc; iframe Hgh Hrm Hwm Hacc
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  ihave %HdExpPure : ⌜∀ l' ∈ desired.locs, ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap desired.locs $$ [$HexpA $HdExp]
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  obtain ⟨c1, hget1, hexp1, hsh1, hpre1, _⟩ := Hinfo
  rw [hget0] at hget1; cases hget1
  simp only [hexp1, ↓reduceIte] at hov0
  obtain ⟨v0', hv0eq, hsh_v0_c0⟩ := hov0; cases hv0eq
  rw [hsh1] at hsh_v0_c0
  have hdLocs : desired.allLocs (isExposed σ₁.heap) :=
    fun l' hl' => (hcons.isExposed_iff l').mpr (HdExpPure l' hl')
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      by_cases hveq : c0.val = expected
      · exact ⟨_, _, [], PionPrimStep.cas_suc_step hget0 hlk0
          (fun h => by rw [hexp1] at h; cases h)
          (fun _ => hveq ▸ (hsh1.symm ▸ hpre1.1 c0.val))
          (fun _ => hdLocs)⟩
      · exact ⟨_, _, [], PionPrimStep.cas_fail_step hget0 hlk0
          (fun h => by rw [hexp1] at h; cases h)
          (fun _ => ⟨c0.val, hsh1.symm ▸ hpre1.1 c0.val, hveq⟩)
          (fun _ => hdLocs)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : casE l expected desired = lhs at Hstep
  cases Hstep with
  | cas_suc_step hget _ _ hvalExp hexpOk =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    have hlocs_c0 := hexpOk hexp1
    have hsh_exp : sh v0 expected := hpre1.2 v0 c0.val expected hsh_v0_c0 (hsh1 ▸ hvalExp hexp1)
    isimp only [exAcc] at Hacc
    imod ghost_map_update (HeapSlot.exposed desired) $$ Hgh Hacc with ⟨Hgh', Hacc'⟩
    imodintro; isplitr; · itrivial
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp1, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := desired })
      (ghMap' := Iris.Std.insert ghMap l (.exposed desired)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .exposed desired)
      hget0 rfl (fun l' hll => LawfulPartialMap.get?_insert_ne (Ne.symm hll)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp1, ↓reduceIte]; exact ⟨⟨desired, rfl, hexpPart0.2.2.1.1 desired⟩, hexpPart0.2.1, hexpPart0.2.2.1, hlocs_c0⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post (.bool true) Φ
      ihave HΦt : (⌜sh v0 expected⌝ -∗ exAcc l (.own 1) desired -∗ Φ (.bool true)) $$ [HΦ]
      · iapply BI.and_elim_l; iexact HΦ
      iapply HΦt $$ %hsh_exp
      unfold exAcc; iexact Hacc'
  | cas_fail_step hget _ _ hneExp _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    obtain ⟨v', hv'sh, hv'ne⟩ := hneExp hexp1
    have hne_v0 : ∃ v', sh v0 v' ∧ v' ≠ expected :=
      ⟨v', hpre1.2 v0 c0.val v' hsh_v0_c0 (hsh1 ▸ hv'sh), hv'ne⟩
    imodintro; isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    · iapply twp_atomic_ret_post (.bool false) Φ
      ihave HΦf : (⌜∃ v', sh v0 v' ∧ v' ≠ expected⌝ -∗ exAcc l (.own 1) v0 -∗ Φ (.bool false)) $$ [HΦ]
      · iapply BI.and_elim_r; iexact HΦ
      iapply HΦf $$ %hne_v0 Hacc
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_cas_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) (expected desired : Val) :
    exposed l sh ∗ (▷ exAcc l (.own 1) v0) ∗ allExposed desired.locs ∗
    (▷ ((⌜sh v0 expected⌝ -∗ exAcc l (.own 1) desired -∗ Φ (.bool true)) ∧
        (⌜∃ v', sh v0 v' ∧ v' ≠ expected⌝ -∗ exAcc l (.own 1) v0 -∗ Φ (.bool false)))) ⊢
      WP (casE l expected desired) @ s ; E {{ Φ }} := by
  iintro ⟨#Hexp, >Hacc, #HdExp, HΦ⟩
  iapply twp.wp_step _ (show toVal (casE l expected desired) = none from toVal_vis _ _) $$ HΦ
  iapply twp_cas_exposed l v0 sh expected desired
  iframe Hexp Hacc HdExp
  isplit
  · iintro %hsh Hacc' HΦ; imodintro
    ihave HΦt : (⌜sh v0 expected⌝ -∗ exAcc l (.own 1) desired -∗ Φ (.bool true)) $$ [HΦ]
    · iapply BI.and_elim_l; iexact HΦ
    iapply HΦt $$ %hsh Hacc'
  · iintro %hne Hacc HΦ; imodintro
    ihave HΦf : (⌜∃ v', sh v0 v' ∧ v' ≠ expected⌝ -∗ exAcc l (.own 1) v0 -∗ Φ (.bool false)) $$ [HΦ]
    · iapply BI.and_elim_r; iexact HΦ
    iapply HΦf $$ %hne Hacc

/-! #### Single-step atomic read-modify-write (`rmw`) -/

/-- Mask-changing terminating `rmwE` rule (TWP): when `f v0 = some (v', r)`,
    updates `l ↦ v0` to `l ↦ v'` in one atomic step and returns `r`, even inside
    an Iris invariant (enabling 1-step terminating `fetch_add` under contention). -/
theorem twp_rmw_fupd (l : Loc) (f : Val → Option (Val × Val)) (E1 E2 : CoPset) :
    (|={E1, E2}=> ∃ (v0 v' r : Val), ⌜f v0 = some (v', r)⌝ ∗ (l ↦ v0) ∗
      (l ↦ v' ={E2, E1}=∗ Φ r)) ⊢
      WP (rmwE l f) @ s ; E1 [{ Φ }] := by
  iintro Hupd
  iapply twp.lift_step (show toVal (rmwE l f) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  imod Hupd with ⟨%v0, %v', %r, %hf, Hl, Hpost⟩
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v'', HeapSlot.unexposed v0 = .exposed v'' ∧ c.shape v'' c.val
       else HeapSlot.unexposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
    cases he : c0.exposed with
    | true => simp [he] at hov0
    | false => simp [he] at hov0; exact ⟨rfl, hov0.symm⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.rmw_suc_step hget0 hlk0 (fun _ => rfl)
        (fun h => by rw [hexp0] at h; cases h) (hval0.symm ▸ hf)
        (by intro h; rw [hexp0] at h; cases h)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : rmwE l f = lhs at Hstep
  cases Hstep with
  | rmw_suc_step hget _ hval' _ hf' _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    have hv_eq := hval' hexp0; subst hv_eq
    rw [hval0, hf] at hf'; cases hf'
    imod Hclose0 with _
    unfold pointsTo
    imod ghost_map_update (HeapSlot.unexposed v') $$ Hgh Hl with ⟨Hgh', Hl'⟩
    imod Hpost $$ Hl' with HΦ
    imodintro
    isplitr; · ipureintro; rfl
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v' })
      (ghMap' := Iris.Std.insert ghMap l (.unexposed v')) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .unexposed v')
      hget0 rfl
      (fun _ hne => LawfulPartialMap.get?_insert_ne (Ne.symm hne))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hexpPart0.2⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    isplitl [HΦ]
    · iapply twp.value (v := r) rfl; iexact HΦ
    · isimp; itrivial
  | rmw_busy_step hget hl _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget
    exact (hl hlk0).elim
  | rmw_wait_step hget _ hval' _ hf' =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget
    have hv_eq := hval' hexp0; subst hv_eq
    rw [hval0, hf] at hf'; cases hf'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Direct terminating `rmwE` rule (TWP) for an owned unexposed cell. -/
theorem twp_rmw (l : Loc) (f : Val → Option (Val × Val)) (v0 v' r : Val)
    (hf : f v0 = some (v', r)) :
    (l ↦ v0) ∗ (l ↦ v' -∗ Φ r) ⊢ WP (rmwE l f) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp_rmw_fupd l f E E
  imodintro
  iexists v0, v', r
  isplitr; · ipureintro; exact hf
  iframe Hl
  iintro Hl'; imodintro; iapply HΦ $$ Hl'

/-- Mask-changing partial-correctness `rmwE` rule (WP) supporting BOTH atomic
    commits (`f v0 = some (v', r)`) and in-place spin-waiting (`f v0 = none`)
    with linear resource `R` preserved across wait retries. -/
theorem wp_rmw_fupd (l : Loc) (f : Val → Option (Val × Val)) (E1 E2 : CoPset)
    (R : IProp GF) :
    R ∗
    (□ (R -∗ |={E1, E2}=> ∃ v0 : Val, (▷ (l ↦ v0)) ∗
      match f v0 with
      | some (v', r) => (l ↦ v' ={E2, E1}=∗ Φ r)
      | none => (l ↦ v0 ={E2, E1}=∗ R))) ⊢
      WP (rmwE l f) @ s ; E1 {{ Φ }} := by
  iintro ⟨HR, #Hstep_upd⟩
  irevert HR
  iloeb as IH
  iintro HR
  iapply wp_lift_step (show toVal (rmwE l f) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  imod Hstep_upd $$ HR with ⟨%v0, >Hl, Hbranch⟩
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v'', HeapSlot.unexposed v0 = .exposed v'' ∧ c.shape v'' c.val
       else HeapSlot.unexposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hl]
  · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hl; iframe Hgh Hrm Hwm Hl
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
    cases he : c0.exposed with
    | true => simp [he] at hov0
    | false => simp [he] at hov0; exact ⟨rfl, hov0.symm⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  cases hfv : f v0 with
  | some vr =>
    rcases vr with ⟨v', r⟩
    isimp only [hfv] at Hbranch
    isplitr
    · ipureintro
      cases s with
      | MaybeStuck => trivial
      | NotStuck =>
        exact ⟨[], _, _, [], PionPrimStep.rmw_suc_step hget0 hlk0 (fun _ => rfl)
          (fun h => by rw [hexp0] at h; cases h) (hval0.symm ▸ hfv)
          (by intro h; rw [hexp0] at h; cases h)⟩
    iintro %e₂ %σ₂ %eₜ %Hstep
    generalize heq : rmwE l f = lhs at Hstep
    cases Hstep with
    | rmw_suc_step hget _ hval' _ hf' _ =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      rw [hget0] at hget; cases hget
      have hv_eq := hval' hexp0; subst hv_eq
      rw [hval0, hfv] at hf'; cases hf'
      inext; iintro _
      imod Hclose0 with _
      unfold pointsTo
      imod ghost_map_update (HeapSlot.unexposed v') $$ Hgh Hl with ⟨Hgh', Hl'⟩
      imod Hbranch $$ Hl' with HΦ
      imodintro
      have hc0 := hcons l; rw [hget0] at hc0
      obtain ⟨_, _, hexpPart0, _⟩ := hc0
      simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
      have hcons' := hcons.update_same_exposed (c' := { c0 with val := v' })
        (ghMap' := Iris.Std.insert ghMap l (.unexposed v')) (rmap' := rmap) (wmap' := wmap)
        (ghVal' := .unexposed v')
        hget0 rfl
        (fun _ hne => LawfulPartialMap.get?_insert_ne (Ne.symm hne))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (LawfulPartialMap.get?_insert_eq rfl)
        (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hexpPart0.2⟩)
        (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
      isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
      · iapply stateInterp_intro hct hcons'
        iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
      isplitl [HΦ]
      · iapply wp_value'; iexact HΦ
      · isimp; itrivial
    | rmw_busy_step hget hl _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget
      exact (hl hlk0).elim
    | rmw_wait_step hget _ hval' _ hf' =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget
      have hv_eq := hval' hexp0; subst hv_eq
      rw [hval0, hfv] at hf'; cases hf'
    | div_step => exact (ITree.vis_ne_div heq).elim
    | _ => cases (ITree.vis_inj heq).1
  | none =>
    isimp only [hfv] at Hbranch
    isplitr
    · ipureintro
      cases s with
      | MaybeStuck => trivial
      | NotStuck =>
        exact ⟨[], _, _, [], PionPrimStep.rmw_wait_step hget0 hlk0 (fun _ => rfl)
          (fun h => by rw [hexp0] at h; cases h) (hval0.symm ▸ hfv)⟩
    iintro %e₂ %σ₂ %eₜ %Hstep
    generalize heq : rmwE l f = lhs at Hstep
    cases Hstep with
    | rmw_suc_step hget _ hval' _ hf' _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget
      have hv_eq := hval' hexp0; subst hv_eq
      rw [hval0, hfv] at hf'; cases hf'
    | rmw_busy_step hget hl _ =>
      obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
      rw [hget0] at hget; cases hget
      exact (hl hlk0).elim
    | rmw_wait_step hget _ _ _ _ =>
      obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
      inext; iintro _
      imod Hclose0 with _
      imod Hbranch $$ Hl with HR'
      imodintro
      isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
      · iapply stateInterp_intro hct hcons
        iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
      isplitl [IH HR']
      · iapply IH $$ HR'
      · isimp; itrivial
    | div_step => exact (ITree.vis_ne_div heq).elim
    | _ => cases (ITree.vis_inj heq).1

/-- Direct partial-correctness `rmwE` rule when `f v0 = some (v', r)`. -/
theorem wp_rmw (l : Loc) (f : Val → Option (Val × Val)) (v0 v' r : Val)
    (hf : f v0 = some (v', r)) :
    (▷ (l ↦ v0)) ∗ (▷ (l ↦ v' -∗ Φ r)) ⊢ WP (rmwE l f) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (rmwE l f) = none from toVal_vis _ _) $$ HΦ
  iapply twp_rmw l f v0 v' r hf $$ [$Hl]
  iintro Hl' HΦ; imodintro; iapply HΦ $$ Hl'

/-- Terminating `rmwE` on an exposed cell: requires `f` to succeed on every `v`
    reachable from `v0` by `sh` and produce `v'` whose locations are exposed
    (NO shape restriction on `v'`). Updates `exAcc l (.own 1) v0` to `exAcc l (.own 1) v'`. -/
theorem twp_rmw_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) (f : Val → Option (Val × Val))
    (extra : List Loc := [])
    (hf : ∀ v, sh v0 v → ∃ v' r, f v = some (v', r) ∧
      ∀ l' ∈ v'.locs, l' ∈ v.locs ∨ l' ∈ extra) :
    exposed l sh ∗ exAcc l (.own 1) v0 ∗ allExposed extra ∗
    (∀ (v : Val) (v' : Val) (r : Val),
      ⌜sh v0 v⌝ -∗ ⌜f v = some (v', r)⌝ -∗ exAcc l (.own 1) v' -∗ Φ r) ⊢
      WP (rmwE l f) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, Hacc, #Hextra, HΦ⟩
  iapply twp.lift_step (show toVal (rmwE l f) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0', HeapSlot.exposed v0 = .exposed v0' ∧ c.shape v0' c.val
       else HeapSlot.exposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hacc]
  · iapply heapElem_one_idle hcons; isimp only [exAcc] at Hacc; iframe Hgh Hrm Hwm Hacc
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  ihave %HextraPure : ⌜∀ l' ∈ extra, ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap extra $$ [$HexpA $Hextra]
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  obtain ⟨c1, hget1, hexp1, hsh1, hpre1, hlocsv0⟩ := Hinfo
  rw [hget0] at hget1; cases hget1
  simp only [hexp1, ↓reduceIte] at hov0
  obtain ⟨v0', hv0eq, hsh_v0_c0⟩ := hov0; cases hv0eq
  rw [hsh1] at hsh_v0_c0
  obtain ⟨v'0, r0, hfv0, hlocsv'0⟩ := hf c0.val hsh_v0_c0
  have hv'Locs : v'0.allLocs (isExposed σ₁.heap) := by
    intro l' hl'
    rcases hlocsv'0 l' hl' with hm | hm
    · exact hlocsv0 l' hm
    · exact (hcons.isExposed_iff l').mpr (HextraPure l' hm)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      exact ⟨_, _, [], PionPrimStep.rmw_suc_step (v := c0.val) hget0 hlk0
        (fun _ => rfl)
        (fun _ => ⟨hsh1.symm ▸ hpre1.1 c0.val, hlocsv0⟩) hfv0
        (fun _ => hv'Locs)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : rmwE l f = lhs at Hstep
  cases Hstep with
  | @rmw_suc_step _ _ _ v_in v_out r_out _ _ hget _ _ hexpIn' hf' hexpOk =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    obtain ⟨hsh_in, _⟩ := hexpIn' hexp1
    have hsh_v0_in : sh v0 v_in := hpre1.2 v0 c0.val v_in hsh_v0_c0 (hsh1 ▸ hsh_in)
    have hlocs_c0 := hexpOk hexp1
    imod Hclose0 with _
    unfold exAcc
    imod ghost_map_update (HeapSlot.exposed v_out) $$ Hgh Hacc with ⟨Hgh', Hacc'⟩
    imodintro
    isplitr; · ipureintro; rfl
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp1, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v_out })
      (ghMap' := Iris.Std.insert ghMap l (.exposed v_out)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .exposed v_out)
      hget0 rfl (fun _ hne => LawfulPartialMap.get?_insert_ne (Ne.symm hne)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp1, ↓reduceIte]; exact ⟨⟨v_out, rfl, hexpPart0.2.2.1.1 v_out⟩, hexpPart0.2.1, hexpPart0.2.2.1, hlocs_c0⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    isplitl [HΦ Hacc']
    · iapply twp.value (v := r_out) rfl
      iapply HΦ $$ %v_in %v_out %r_out %hsh_v0_in %hf' Hacc'
    · isimp; itrivial
  | rmw_busy_step hget hl _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget
    exact (hl hlk0).elim
  | @rmw_wait_step _ _ _ v_in _ _ hget _ _ hexpIn' hf' =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget
    obtain ⟨hsh_in, _⟩ := hexpIn' hexp1
    have hsh_v0_in : sh v0 v_in := hpre1.2 v0 c0.val v_in hsh_v0_c0 (hsh1 ▸ hsh_in)
    obtain ⟨_, _, hfsome, _⟩ := hf v_in hsh_v0_in
    rw [hfsome] at hf'; cases hf'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Partial-correctness `rmwE` on an exposed cell (allows `f v = none` spin-waiting;
    commits update `exAcc l (.own 1) v0` to `exAcc l (.own 1) v'` with NO shape check). -/
theorem wp_rmw_exposed (l : Loc) (v0 : Val) (sh : ShapeRel) (f : Val → Option (Val × Val))
    (extra : List Loc := [])
    (hf : ∀ v v' r, sh v0 v → f v = some (v', r) →
      ∀ l' ∈ v'.locs, l' ∈ v.locs ∨ l' ∈ extra) :
    exposed l sh ∗ (▷ exAcc l (.own 1) v0) ∗ allExposed extra ∗
    (∀ (v : Val) (v' : Val) (r : Val),
      ⌜sh v0 v⌝ -∗ ⌜f v = some (v', r)⌝ -∗ exAcc l (.own 1) v' -∗ Φ r) ⊢
      WP (rmwE l f) @ s ; E {{ Φ }} := by
  iintro ⟨#Hexp, Hacc, #Hextra, HΦ⟩
  irevert Hacc HΦ
  iloeb as IH
  iintro Hacc HΦ
  iapply wp_lift_step (show toVal (rmwE l f) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  icases Hacc with >Hacc
  ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
      (if c.exposed then ∃ v0', HeapSlot.exposed v0 = .exposed v0' ∧ c.shape v0' c.val
       else HeapSlot.exposed v0 = .unexposed c.val) ∧
      c.lock = .idle ∧ readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none⌝ $$ [Hgh Hrm Hwm Hacc]
  · iapply heapElem_one_idle hcons; isimp only [exAcc] at Hacc; iframe Hgh Hrm Hwm Hacc
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  ihave %HextraPure : ⌜∀ l' ∈ extra, ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap extra $$ [$HexpA $Hextra]
  obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
  obtain ⟨c1, hget1, hexp1, hsh1, hpre1, hlocsv0⟩ := Hinfo
  rw [hget0] at hget1; cases hget1
  simp only [hexp1, ↓reduceIte] at hov0
  obtain ⟨v0', hv0eq, hsh_v0_c0⟩ := hov0; cases hv0eq
  rw [hsh1] at hsh_v0_c0
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      cases hfv : f c0.val with
      | none =>
        exact ⟨[], _, _, [], PionPrimStep.rmw_wait_step (v := c0.val) hget0 hlk0
          (fun _ => rfl) (fun _ => ⟨hsh1.symm ▸ hpre1.1 c0.val, hlocsv0⟩) hfv⟩
      | some vr =>
        rcases vr with ⟨v'0, r0⟩
        have hlocsv'0 := hf c0.val v'0 r0 hsh_v0_c0 hfv
        have hv'Locs : v'0.allLocs (isExposed σ₁.heap) := by
          intro l' hl'
          rcases hlocsv'0 l' hl' with hm | hm
          · exact hlocsv0 l' hm
          · exact (hcons.isExposed_iff l').mpr (HextraPure l' hm)
        exact ⟨[], _, _, [], PionPrimStep.rmw_suc_step (v := c0.val) hget0 hlk0
          (fun _ => rfl) (fun _ => ⟨hsh1.symm ▸ hpre1.1 c0.val, hlocsv0⟩) hfv
          (fun _ => hv'Locs)⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : rmwE l f = lhs at Hstep
  cases Hstep with
  | @rmw_suc_step _ _ _ v_in v_out r_out _ _ hget _ _ hexpIn' hf' hexpOk =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget
    obtain ⟨hsh_in, _⟩ := hexpIn' hexp1
    have hsh_v0_in : sh v0 v_in := hpre1.2 v0 c0.val v_in hsh_v0_c0 (hsh1 ▸ hsh_in)
    have hlocs_c0 := hexpOk hexp1
    inext; iintro _
    imod Hclose0 with _
    unfold exAcc
    imod ghost_map_update (HeapSlot.exposed v_out) $$ Hgh Hacc with ⟨Hgh', Hacc'⟩
    imodintro
    have hc0 := hcons l; rw [hget0] at hc0
    obtain ⟨_, _, hexpPart0, _⟩ := hc0
    simp only [hexp1, ↓reduceIte] at hexpPart0
    have hcons' := hcons.update_same_exposed (c' := { c0 with val := v_out })
      (ghMap' := Iris.Std.insert ghMap l (.exposed v_out)) (rmap' := rmap) (wmap' := wmap)
      (ghVal' := .exposed v_out)
      hget0 rfl (fun _ hne => LawfulPartialMap.get?_insert_ne (Ne.symm hne)) (fun _ _ => rfl) (fun _ _ => rfl)
      (LawfulPartialMap.get?_insert_eq rfl)
      (by simp only [hexp1, ↓reduceIte]; exact ⟨⟨v_out, rfl, hexpPart0.2.2.1.1 v_out⟩, hexpPart0.2.1, hexpPart0.2.2.1, hlocs_c0⟩)
      (by simp only [hlk0]; exact ⟨hrc0, hw0⟩)
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA Hrm Hwm HexpM
    isplitl [HΦ Hacc']
    · iapply wp_value'
      iapply HΦ $$ %v_in %v_out %r_out %hsh_v0_in %hf' Hacc'
    · isimp; itrivial
  | rmw_busy_step hget hl _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    rw [hget0] at hget; cases hget
    exact (hl hlk0).elim
  | rmw_wait_step _ _ _ _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext; iintro _
    imod Hclose0 with _
    imodintro
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    isplitl [IH Hacc HΦ]
    · iapply IH $$ [Hacc] HΦ
      inext; iexact Hacc
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1


/-! #### Reachability-closed batch `exposeMany`, single-cell `expose`, and idempotent re-expose -/

private theorem ghost_map_update_exposed_many
    (ghMap : PionMapF HeapSlot) (entries : List (Loc × Val × ShapeRel)) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    ([∗list] e ∈ entries, e.1 ↦ e.2.1) ⊢
      |==> ((PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP
              insertMany ghMap (entries.map fun e => (e.1, HeapSlot.exposed e.2.1))) ∗
            ([∗list] e ∈ entries, exAcc e.1 (.own 1) e.2.1)) := by
  induction entries generalizing ghMap with
  | nil =>
    have heq : insertMany ghMap (([] : List (Loc × Val × ShapeRel)).map fun e => (e.1, HeapSlot.exposed e.2.1)) = ghMap := rfl
    rw [heq]
    iintro ⟨Hgh, _⟩
    imodintro
    iframe Hgh
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons hd tl ih =>
    have heq : insertMany ghMap ((hd :: tl).map fun e => (e.1, HeapSlot.exposed e.2.1)) =
        insertMany (Iris.Std.insert ghMap hd.1 (.exposed hd.2.1))
          (tl.map fun e => (e.1, HeapSlot.exposed e.2.1)) := rfl
    rw [heq]
    iintro ⟨Hgh, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
    ihave Hhd' : (PionGS.heapName (hlc := hlc) (GF := GF) ↪◯MAP[hd.1] (HeapSlot.unexposed hd.2.1)) $$ [Hhd]
    · unfold pointsTo; iexact Hhd
    imod ghost_map_update (HeapSlot.exposed hd.2.1) $$ Hgh Hhd' with ⟨Hgh', Hhd_acc⟩
    imod ih (Iris.Std.insert ghMap hd.1 (.exposed hd.2.1)) $$ [$Hgh' $Htl] with ⟨Hgh'', Htl_acc⟩
    imodintro
    iframe Hgh''
    iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hhd_acc]
    · unfold exAcc; iexact Hhd_acc
    · iexact Htl_acc

private theorem ghost_map_insert_exposed_many
    (expMap : PionMapF ShapeRel) (entries : List (Loc × ShapeRel))
    (hnd : (entries.map Prod.fst).Nodup)
    (hfresh : ∀ l sh, (l, sh) ∈ entries → Iris.Std.get? expMap l = none) :
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] l ↦ sh ∈ expMap, exposed l sh) ⊢
      |==> ((PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP insertMany expMap entries) ∗
            ([∗map] l ↦ sh ∈ insertMany expMap entries, exposed l sh) ∗
            ([∗list] e ∈ entries, exposed e.1 e.2)) := by
  induction entries generalizing expMap with
  | nil =>
    have heq : insertMany expMap [] = expMap := rfl
    rw [heq]
    iintro ⟨HexpA, HexpM⟩
    imodintro
    iframe HexpA HexpM
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons hd tl ih =>
    have heq : insertMany expMap (hd :: tl) = insertMany (Iris.Std.insert expMap hd.1 hd.2) tl := rfl
    rw [heq]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hhd_fresh : Iris.Std.get? expMap hd.1 = none := hfresh hd.1 hd.2 (List.mem_cons_self ..)
    iintro ⟨HexpA, HexpM⟩
    imod ghost_map_insert hd.1 hd.2 hhd_fresh $$ HexpA with ⟨HexpA', Hhd_raw⟩
    imod ghost_map_elem_persist $$ Hhd_raw with #Hhd_exp
    have htl_fresh : ∀ l sh, (l, sh) ∈ tl → Iris.Std.get? (Iris.Std.insert expMap hd.1 hd.2) l = none := by
      intro l sh hmem
      have hne : hd.1 ≠ l := fun heq => hnd.1 (List.mem_map.mpr ⟨(l, sh), hmem, heq.symm⟩)
      rw [LawfulPartialMap.get?_insert_ne hne]
      exact hfresh l sh (List.mem_cons_of_mem hd hmem)
    ihave Hmap' : [∗map] l ↦ sh ∈ Iris.Std.insert expMap hd.1 hd.2, exposed l sh $$ [HexpM]
    · iapply (BigSepM.bigSepM_insert hhd_fresh).mpr
      iframe HexpM
      unfold exposed; iexact Hhd_exp
    imod ih (Iris.Std.insert expMap hd.1 hd.2) hnd.2 htl_fresh $$ [$HexpA' $Hmap']
      with ⟨HexpA'', HexpM'', Htl_exp⟩
    imodintro
    iframe HexpA'' HexpM''
    iapply BigSepL.bigSepL_cons.mpr
    iframe Htl_exp
    unfold exposed; iexact Hhd_exp

private theorem pointsTo_list_info {h : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent h ghMap rmap wmap expMap)
    (batch : List Loc)
    (entries : List (Loc × Val × ShapeRel)) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    ([∗list] e ∈ entries, e.1 ↦ e.2.1 ∗ ⌜ShapeRel.IsPreorder e.2.2⌝ ∗
      allExposed (e.2.1.locs.filter (fun l' => !(l' ∈ batch)))) ⊢
      ⌜∀ l v sh, (l, v, sh) ∈ entries →
        ∃ c : Cell, Iris.Std.get? h l = some c ∧ c.exposed = false ∧
          c.val = v ∧ c.lock = .idle ∧ ShapeRel.IsPreorder sh ∧
          readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none ∧
          Iris.Std.get? expMap l = none ∧
          c.val.allLocs (fun l' => isExposed h l' ∨ l' ∈ batch)⌝ := by
  induction entries with
  | nil =>
    iintro _
    ipureintro; intro _ _ _ hm; cases hm
  | cons hd tl ih =>
    iintro ⟨Hgh, HexpA, Hrm, Hwm, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨Hhd, %hpre, #Hlocs⟩, Htl⟩
    ihave %Hhd_ok : ⌜∃ c : Cell, Iris.Std.get? h hd.1 = some c ∧
        (if c.exposed then ∃ v0, HeapSlot.unexposed hd.2.1 = .exposed v0 ∧ c.shape v0 c.val
         else HeapSlot.unexposed hd.2.1 = .unexposed c.val) ∧
        c.lock = .idle ∧ readCount rmap hd.1 = 0 ∧ Iris.Std.get? wmap hd.1 = none⌝ $$ [Hgh Hrm Hwm Hhd]
    · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hhd; iframe Hgh Hrm Hwm Hhd
    ihave %Hhd_locs : ⌜∀ l' ∈ hd.2.1.locs.filter (fun l' => !(l' ∈ batch)),
        ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
    · iapply allExposed_to_pure expMap _ $$ [$HexpA $Hlocs]
    ihave %Htl_ok : ⌜∀ l v sh, (l, v, sh) ∈ tl →
        ∃ c : Cell, Iris.Std.get? h l = some c ∧ c.exposed = false ∧
          c.val = v ∧ c.lock = .idle ∧ ShapeRel.IsPreorder sh ∧
          readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none ∧
          Iris.Std.get? expMap l = none ∧
          c.val.allLocs (fun l' => isExposed h l' ∨ l' ∈ batch)⌝ $$ [Hgh HexpA Hrm Hwm Htl]
    · iapply ih $$ [$Hgh $HexpA $Hrm $Hwm $Htl]
    ipureintro
    intro l v sh hmem
    rcases List.mem_cons.mp hmem with heq | hmem_tl
    · cases heq
      obtain ⟨c, hg, hov, hlk, hrc, hw⟩ := Hhd_ok
      have ⟨hexp, hval⟩ : c.exposed = false ∧ c.val = v := by
        cases he : c.exposed with
        | true => simp [he] at hov
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at hov
          exact ⟨rfl, (HeapSlot.unexposed.inj hov).symm⟩
      have hexpN : Iris.Std.get? expMap l = none := by
        have hc := hcons l; rw [hg] at hc
        obtain ⟨_, _, hexpPart, _⟩ := hc
        simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hexpPart
        exact hexpPart.2
      refine ⟨c, hg, hexp, hval, hlk, hpre, hrc, hw, hexpN, ?_⟩
      intro l' hl'
      rw [hval] at hl'
      by_cases hbin : l' ∈ batch
      · exact Or.inr hbin
      · left
        have hf : l' ∈ v.locs.filter (fun x => !(x ∈ batch)) :=
          List.mem_filter.mpr ⟨hl', by simp [hbin]⟩
        exact (hcons.isExposed_iff l').mpr (Hhd_locs l' hf)
    · exact Htl_ok l v sh hmem_tl

/-- Reachability-closed batch `exposeMany` rule (TWP) for unexposed cells: trades
    `[∗list] e, e.1 ↦ e.2.1` (with `ShapeRel.IsPreorder e.2.2`) for
    `[∗list] e, exposed e.1 e.2.2 ∗ exAcc e.1 (.own 1) e.2.1`. -/
theorem twp_exposeMany (entries : List (Loc × Val × ShapeRel))
    (hnd : (entries.map Prod.fst).Nodup) :
    ([∗list] e ∈ entries,
      e.1 ↦ e.2.1 ∗ ⌜ShapeRel.IsPreorder e.2.2⌝ ∗
      allExposed (e.2.1.locs.filter (fun l' => !(l' ∈ entries.map Prod.fst)))) ∗
    (([∗list] e ∈ entries, exposed e.1 e.2.2 ∗ exAcc e.1 (.own 1) e.2.1) -∗ Φ .unit) ⊢
      WP (exposeManyE (entries.map fun e => (e.1, e.2.2))) @ s ; E [{ Φ }] := by
  let raw := entries.map fun e => (e.1, e.2.2)
  have hfst_raw : raw.map Prod.fst = entries.map Prod.fst := by simp [raw]
  have hnd_raw : (raw.map Prod.fst).Nodup := hfst_raw ▸ hnd
  have hfst_gh : ((entries.map fun e => (e.1, HeapSlot.exposed e.2.1)).map Prod.fst) =
      entries.map Prod.fst := by simp [List.map_map]
  have hnd_gh : ((entries.map fun e => (e.1, HeapSlot.exposed e.2.1)).map Prod.fst).Nodup :=
    hfst_gh ▸ hnd
  iintro ⟨Hlist, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (exposeManyE raw) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hinfo : ⌜∀ l v sh, (l, v, sh) ∈ entries →
      ∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = false ∧
        c.val = v ∧ c.lock = .idle ∧ ShapeRel.IsPreorder sh ∧
        readCount rmap l = 0 ∧ Iris.Std.get? wmap l = none ∧
        Iris.Std.get? expMap l = none ∧
        c.val.allLocs (fun l' => isExposed σ₁.heap l' ∨ l' ∈ entries.map Prod.fst)⌝
      $$ [Hgh HexpA Hrm Hwm Hlist]
  · iapply pointsTo_list_info hcons (entries.map Prod.fst) entries
    iframe Hgh HexpA Hrm Hwm Hlist
  have hall_raw : ∀ l sh, (l, sh) ∈ raw →
      ∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧
        (c.exposed = true ∨
         (c.exposed = false ∧ c.lock = .idle ∧ ShapeRel.IsPreorder sh ∧
          c.val.allLocs (fun l' => isExposed σ₁.heap l' ∨ l' ∈ raw.map Prod.fst))) := by
    intro l sh hmem
    obtain ⟨⟨l', v', sh'⟩, hmem', heq⟩ := List.mem_map.mp hmem
    cases heq
    obtain ⟨c, hg, hexp, _, hlk, hpre, _, _, _, hlocs⟩ := Hinfo l' v' sh' hmem'
    exact ⟨c, hg, Or.inr ⟨hexp, hlk, hpre, hfst_raw ▸ hlocs⟩⟩
  have hfresh_exp : ∀ l sh, (l, sh) ∈ raw → Iris.Std.get? expMap l = none := by
    intro l sh hmem
    obtain ⟨⟨l', v', sh'⟩, hmem', heq⟩ := List.mem_map.mp hmem
    cases heq
    exact (Hinfo l' v' sh' hmem').choose_spec.2.2.2.2.2.2.2.1
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.expose_step hnd_raw hall_raw⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : exposeManyE raw = lhs at Hstep
  cases Hstep with
  | expose_step hnd' hall' =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    have Hstrip : ∀ (batch : List Loc) (es : List (Loc × Val × ShapeRel)),
        ([∗list] e ∈ es,
          e.1 ↦ e.2.1 ∗ ⌜ShapeRel.IsPreorder e.2.2⌝ ∗
          allExposed (e.2.1.locs.filter (fun l' => !(l' ∈ batch)))) ⊢
        ([∗list] e ∈ es, e.1 ↦ e.2.1) := by
      intro batch es
      induction es with
      | nil => iintro _; iapply BigSepL.bigSepL_nil.mpr; itrivial
      | cons hd tl ih =>
        iintro H
        icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨Hhd, _, _⟩, Htl⟩
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hhd]; · iexact Hhd
        iapply ih $$ Htl
    ihave Hpts : [∗list] e ∈ entries, e.1 ↦ e.2.1 $$ [Hlist]
    · iapply Hstrip (entries.map Prod.fst) entries $$ Hlist
    imod ghost_map_update_exposed_many ghMap entries $$ [$Hgh $Hpts] with ⟨Hgh', HaccList⟩
    imod ghost_map_insert_exposed_many expMap raw hnd_raw hfresh_exp $$ [$HexpA $HexpM]
      with ⟨HexpA', HexpM', #HexpList⟩
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh' HrA HwA HexpA' Hrm Hwm HexpM']
    · have hcons' : HeapConsistent (applyExpose σ₁.heap raw)
          (insertMany ghMap (entries.map fun e => (e.1, HeapSlot.exposed e.2.1)))
          rmap wmap (insertMany expMap raw) := by
        intro l'
        have hall_ex : ∀ l sh, (l, sh) ∈ raw → ∃ c, Iris.Std.get? σ₁.heap l = some c :=
          fun l sh hm => let ⟨c, hc, _⟩ := hall_raw l sh hm; ⟨c, hc⟩
        by_cases hmem : l' ∈ raw.map Prod.fst
        · obtain ⟨⟨l0, sh0⟩, hmem_raw, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨⟨l1, v1, sh1⟩, hmem_e, heq_e⟩ := List.mem_map.mp hmem_raw
          cases heq_e
          obtain ⟨c, hg, hexp0, hval0, hlk, hpre, hrc, hw, _, hlocs⟩ := Hinfo l1 v1 sh1 hmem_e
          have hmem_gh : (l1, HeapSlot.exposed v1) ∈ entries.map fun e => (e.1, HeapSlot.exposed e.2.1) :=
            List.mem_map.mpr ⟨(l1, v1, sh1), hmem_e, rfl⟩
          rw [get?_applyExpose_mem_unexposed σ₁.heap raw hnd_raw hmem_raw hg hexp0,
              get?_insertMany_mem ghMap _ hnd_gh hmem_gh,
              get?_insertMany_mem expMap raw hnd_raw hmem_raw]
          refine ⟨.exposed v1, rfl, ?_, ?_⟩
          · simp only [↓reduceIte]
            refine ⟨⟨v1, rfl, hval0 ▸ hpre.1 v1⟩, trivial, hpre, ?_⟩
            exact Val.allLocs_mono (fun x hx =>
              (isExposed_applyExpose_iff hnd_raw hall_ex x).mpr (hfst_raw ▸ hx)) hlocs
          · simp only [hlk]; exact ⟨hrc, hw⟩
        · have hnot_gh : l' ∉ (entries.map fun e => (e.1, HeapSlot.exposed e.2.1)).map Prod.fst :=
            hfst_gh ▸ (hfst_raw ▸ hmem)
          rw [get?_applyExpose_not_mem σ₁.heap raw l' hmem,
              get?_insertMany_not_mem ghMap _ l' hnot_gh,
              get?_insertMany_not_mem expMap raw l' hmem]
          have hc := hcons l'
          cases hg : Iris.Std.get? σ₁.heap l' with
          | none => rw [hg] at hc; exact hc
          | some c' =>
            rw [hg] at hc
            obtain ⟨gv', hgv', hexpPart, hlkPart⟩ := hc
            refine ⟨gv', hgv', ?_, hlkPart⟩
            cases he' : c'.exposed with
            | false => simp only [he', Bool.false_eq_true, ↓reduceIte] at hexpPart ⊢; exact hexpPart
            | true =>
              simp only [he', ↓reduceIte] at hexpPart ⊢
              exact ⟨hexpPart.1, hexpPart.2.1, hexpPart.2.2.1,
                Val.allLocs_mono (fun x hx => isExposed_applyExpose_of_old hx) hexpPart.2.2.2⟩
      iapply stateInterp_intro hct hcons'
      iframe Htr Hcb Htid Hgh' HrA HwA HexpA' Hrm Hwm HexpM'
    iapply twp_atomic_ret_post .unit Φ
    have Hzip : ∀ es : List (Loc × Val × ShapeRel),
        ([∗list] e ∈ es.map (fun e => (e.1, e.2.2)), exposed e.1 e.2) ∗
        ([∗list] e ∈ es, exAcc e.1 (.own 1) e.2.1) ⊢
        ([∗list] e ∈ es, exposed e.1 e.2.2 ∗ exAcc e.1 (.own 1) e.2.1) := by
      intro es
      induction es with
      | nil => iintro _; iapply BigSepL.bigSepL_nil.mpr; itrivial
      | cons hd tl ih =>
        iintro ⟨H1, H2⟩
        isimp only [List.map_cons] at H1
        icases BigSepL.bigSepL_cons.mp $$ H1 with ⟨#H1hd, #H1tl⟩
        icases BigSepL.bigSepL_cons.mp $$ H2 with ⟨H2hd, H2tl⟩
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [H2hd]; · iframe H1hd H2hd
        iapply ih $$ [$H1tl $H2tl]
    ihave Hout : [∗list] e ∈ entries, exposed e.1 e.2.2 ∗ exAcc e.1 (.own 1) e.2.1 $$ [HaccList]
    · iapply Hzip entries $$ [$HexpList $HaccList]
    iapply HΦ $$ Hout
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_exposeMany (entries : List (Loc × Val × ShapeRel))
    (hnd : (entries.map Prod.fst).Nodup) :
    ([∗list] e ∈ entries,
      e.1 ↦ e.2.1 ∗ ⌜ShapeRel.IsPreorder e.2.2⌝ ∗
      allExposed (e.2.1.locs.filter (fun l' => !(l' ∈ entries.map Prod.fst)))) ∗
    (▷ (([∗list] e ∈ entries, exposed e.1 e.2.2 ∗ exAcc e.1 (.own 1) e.2.1) -∗ Φ .unit)) ⊢
      WP (exposeManyE (entries.map fun e => (e.1, e.2.2))) @ s ; E {{ Φ }} := by
  iintro ⟨Hlist, HΦ⟩
  iapply twp.wp_step _ (show toVal (exposeManyE _) = none from toVal_vis _ _) $$ HΦ
  iapply twp_exposeMany entries hnd $$ [$Hlist]
  iintro Hexp HΦ
  imodintro
  iapply HΦ $$ Hexp

/-- Single-cell convenience `expose` rule (TWP) for an unexposed cell: trades `l ↦ v`
    (with preorder shape `sh`) for persistent `exposed l sh` AND exclusive `exAcc l (.own 1) v`. -/
theorem twp_expose (l : Loc) (v : Val) (sh : ShapeRel) :
    (l ↦ v) ∗ ⌜ShapeRel.IsPreorder sh⌝ ∗ allExposed (v.locs.filter (fun l' => !(l' == l))) ∗
    (exposed l sh -∗ exAcc l (.own 1) v -∗ Φ .unit) ⊢
      WP (exposeE l sh) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, %hpre, #Hlocs, HΦ⟩
  unfold exposeE
  have htwp := twp_exposeMany (hlc := hlc) (GF := GF) (s := s) (E := E) (Φ := Φ) [(l, v, sh)] (by simp)
  simp only [List.map_cons, List.map_nil] at htwp
  iapply htwp
  isplitl [Hl]
  · iapply BigSepL.bigSepL_cons.mpr
    isplitl [Hl]
    · iframe Hl
      isplitr; · ipureintro; exact hpre
      have hfilt : (v.locs.filter fun l' => !decide (l' ∈ [l])) =
          v.locs.filter (fun l' => !(l' == l)) := by
        congr 1; funext x; by_cases hx : x = l <;> simp [hx]
      rw [hfilt]; iexact Hlocs
    · iapply BigSepL.bigSepL_nil.mpr; itrivial
  · iintro Hexp
    icases BigSepL.bigSepL_cons.mp $$ Hexp with ⟨⟨#H1, Hacc⟩, _⟩
    iapply HΦ $$ H1 Hacc

theorem wp_expose (l : Loc) (v : Val) (sh : ShapeRel) :
    (▷ (l ↦ v)) ∗ ⌜ShapeRel.IsPreorder sh⌝ ∗ allExposed (v.locs.filter (fun l' => !(l' == l))) ∗
    (▷ (exposed l sh -∗ exAcc l (.own 1) v -∗ Φ .unit)) ⊢
      WP (exposeE l sh) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, %hpre, #Hlocs, HΦ⟩
  iapply twp.wp_step _ (show toVal (exposeE l sh) = none from toVal_vis _ _) $$ HΦ
  iapply twp_expose l v sh
  isplitl [Hl]; · iexact Hl
  isplitr; · ipureintro; exact hpre
  isplitr; · iexact Hlocs
  iintro #Hexp Hacc HΦ
  imodintro
  iapply HΦ $$ Hexp Hacc

/-- Re-exposing an already-exposed cell (`exposed l sh0`) with any `sh` is a no-op:
    it does not get stuck, leaves `exposed l sh0` intact (does NOT overwrite `sh0`),
    and consumes no `exAcc`. -/
theorem twp_expose_already (l : Loc) (sh0 sh : ShapeRel) :
    exposed l sh0 ∗ Φ .unit ⊢ WP (exposeE l sh) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, HΦ⟩
  unfold exposeE
  iapply twp.lift_atomic_step (show toVal (exposeManyE [(l, sh)]) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh0 ∧ ShapeRel.IsPreorder sh0 ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  obtain ⟨c0, hget0, hexp0, _, _, _⟩ := Hinfo
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      refine ⟨_, _, [], PionPrimStep.expose_step (by simp) (fun l' sh' hm => ?_)⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨c0, hget0, Or.inl hexp0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : exposeManyE [(l, sh)] = lhs at Hstep
  cases Hstep with
  | expose_step _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    have hheap_eq : applyExpose σ₁.heap [(l, sh)] = σ₁.heap := by
      simp [applyExpose, hget0, hexp0]
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · rw [hheap_eq]
      iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post .unit Φ; iexact HΦ
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_expose_already (l : Loc) (sh0 sh : ShapeRel) :
    exposed l sh0 ∗ ▷ Φ .unit ⊢ WP (exposeE l sh) @ s ; E {{ Φ }} := by
  iintro ⟨#Hexp, HΦ⟩
  iapply twp.wp_step _ (show toVal (exposeE l sh) = none from toVal_vis _ _) $$ HΦ
  iapply twp_expose_already l sh0 sh
  iframe Hexp
  iintro HΦ; imodintro; iexact HΦ

/-! #### Whether a cell is exposed (`isExposed`) -/

theorem twp_isExposed_unexposed (l : Loc) (dq : DFrac) (v : Val) :
    (l ↦{dq} v) ∗ ((l ↦{dq} v) -∗ Φ (.bool false)) ⊢ WP (isExposedE l) @ s ; E [{ Φ }] := by
  iintro ⟨Hl, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (isExposedE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HgetGh : ⌜Iris.Std.get? ghMap l = some (.unexposed v)⌝ $$ [Hgh Hl]
  · isimp only [pointsTo] at Hl; icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
  have ⟨c0, hget0, hexp0⟩ : ∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = false := by
    have hc := hcons l
    cases hg : Iris.Std.get? σ₁.heap l with
    | none => rw [hg] at hc; simp_all
    | some c =>
      refine ⟨c, rfl, ?_⟩
      rw [hg] at hc
      obtain ⟨gv, hgv, hexpPart, _⟩ := hc
      rw [hgv] at HgetGh; cases HgetGh
      cases he : c.exposed with
      | false => rfl
      | true =>
        simp only [he, ↓reduceIte] at hexpPart
        obtain ⟨_, h, _⟩ := hexpPart.1; cases h
  isplitr
  · ipureintro
    cases s with | MaybeStuck => trivial | NotStuck => exact ⟨_, _, [], PionPrimStep.isExposed_step hget0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : isExposedE l = lhs at Hstep
  cases Hstep with
  | isExposed_step hget =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget; rw [hexp0]
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post (.bool false) Φ; iapply HΦ $$ Hl
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_isExposed_unexposed (l : Loc) (dq : DFrac) (v : Val) :
    (▷ (l ↦{dq} v)) ∗ (▷ ((l ↦{dq} v) -∗ Φ (.bool false))) ⊢ WP (isExposedE l) @ s ; E {{ Φ }} := by
  iintro ⟨>Hl, HΦ⟩
  iapply twp.wp_step _ (show toVal (isExposedE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_isExposed_unexposed l dq v
  iframe Hl
  iintro Hl HΦ; imodintro; iapply HΦ $$ Hl

theorem twp_isExposed_exposed (l : Loc) (sh : ShapeRel) :
    exposed l sh ∗ Φ (.bool true) ⊢ WP (isExposedE l) @ s ; E [{ Φ }] := by
  iintro ⟨#Hexp, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (isExposedE l) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? σ₁.heap l = some c ∧ c.exposed = true ∧
      c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed σ₁.heap)⌝ $$ [HexpA]
  · iapply exposed_cell_info hcons; iframe HexpA Hexp
  obtain ⟨c0, hget0, hexp0, _, _, _⟩ := Hinfo
  isplitr
  · ipureintro
    cases s with | MaybeStuck => trivial | NotStuck => exact ⟨_, _, [], PionPrimStep.isExposed_step hget0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : isExposedE l = lhs at Hstep
  cases Hstep with
  | isExposed_step hget =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hget0] at hget; cases hget; rw [hexp0]
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post (.bool true) Φ; iexact HΦ
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_isExposed_exposed (l : Loc) (sh : ShapeRel) :
    exposed l sh ∗ ▷ Φ (.bool true) ⊢ WP (isExposedE l) @ s ; E {{ Φ }} := by
  iintro ⟨#Hexp, HΦ⟩
  iapply twp.wp_step _ (show toVal (isExposedE l) = none from toVal_vis _ _) $$ HΦ
  iapply twp_isExposed_exposed l sh
  iframe Hexp
  iintro HΦ; imodintro; iexact HΦ

/-! #### Callback return check (`checkRet`) -/

theorem twp_checkRet (retShape : ExpRel → Val → Prop) (v : Val) :
    cbRetPost retShape v ∗ Φ .unit ⊢
      WP (checkRetE retShape v) @ s ; E [{ Φ }] := by
  unfold cbRetPost
  iintro ⟨⟨#HvExp, %witnesses, Hwits, %hret⟩, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (checkRetE retShape v) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, Hcb, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HvPure : ⌜∀ l ∈ v.locs, ∃ sh, Iris.Std.get? expMap l = some sh⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap v.locs $$ [$HexpA $HvExp]
  ihave %HwitsPure : ⌜∀ l dq v0 sh', (l, dq, v0, sh') ∈ witnesses →
      Iris.Std.get? expMap l = some sh' ∧ Iris.Std.get? ghMap l = some (.exposed v0)⌝
      $$ [Hgh HexpA Hwits]
  · iapply exposedWitnesses_to_pure ghMap expMap witnesses $$ [$Hgh $HexpA $Hwits]
  have hv_allLocs : v.allLocs (isExposed σ₁.heap) :=
    fun l hl => (hcons.isExposed_iff l).mpr (HvPure l hl)
  have hsh : retShape (isExposedSub σ₁.heap) v := by
    apply hret (isExposedSub σ₁.heap)
    intro l dq v0 sh' hmem P himp
    obtain ⟨hexp_g, hgh_g⟩ := HwitsPure l dq v0 sh' hmem
    have hc := hcons l
    cases hg : Iris.Std.get? σ₁.heap l with
    | none => rw [hg] at hc; rw [hc.1] at hgh_g; cases hgh_g
    | some c =>
      rw [hg] at hc
      obtain ⟨gv, hgv, hexpPart, _⟩ := hc
      rw [hgv] at hgh_g; cases hgh_g
      cases he : c.exposed with
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at hexpPart
        rw [hexpPart.2] at hexp_g; cases hexp_g
      | true =>
        simp only [he, ↓reduceIte] at hexpPart
        obtain ⟨⟨v0', hv0eq, hsh_v0⟩, hexp_c, hpre_c, _⟩ := hexpPart
        cases hv0eq
        rw [hexp_c] at hexp_g; cases hexp_g
        refine ⟨c, hg, he, hpre_c, fun u hu => himp u (hpre_c.2 v0 c.val u hsh_v0 hu)⟩
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.checkRet_step hsh hv_allLocs⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : checkRetE retShape v = lhs at Hstep
  cases Hstep with
  | checkRet_step _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe Htr Hcb Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post .unit Φ; iexact HΦ
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_checkRet (retShape : ExpRel → Val → Prop) (v : Val) :
    cbRetPost retShape v ∗ ▷ Φ .unit ⊢
      WP (checkRetE retShape v) @ s ; E {{ Φ }} := by
  iintro ⟨Hpost, HΦ⟩
  iapply twp.wp_step _ (show toVal (checkRetE retShape v) = none from toVal_vis _ _) $$ HΦ
  iapply twp_checkRet retShape v
  iframe Hpost
  iintro HΦ; imodintro; iexact HΦ

/-! #### Divergence (`ITree.div`) and intentional `panic` (records `.abort`, not stuck) -/

/-- `ITree.div` never gets stuck and satisfies `WP` for any postcondition `Φ`. -/
theorem wp_div :
    (True : IProp GF) ⊢ WP (ITree.div (E := PionE) (R := Val)) @ s ; E {{ Φ }} := by
  iintro -
  iloeb as IH
  iapply wp_lift_step (show toVal (ITree.div (E := PionE) (R := Val)) = none from toVal_div)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt Hinterp
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.div_step⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : (ITree.div (E := PionE) (R := Val)) = lhs at Hstep
  cases Hstep with
  | div_step =>
    inext
    iintro _
    imod Hclose with _
    imodintro
    iframe Hinterp
    isplitl [IH]
    · iexact IH
    · isimp; itrivial
  | _ => exact (ITree.vis_ne_div heq.symm).elim

/-- Mask-changing `wp_panic_fupd`: records `.abort msg` in `traceIs` (even inside an
    invariant) and then enters `ITree.div`, proving `NotStuck` for any postcondition `Φ`. -/
theorem wp_panic_fupd (msg : String) (E1 E2 : CoPset) :
    (|={E1, E2}=> ∃ t : Trace, ▷ traceIs t ∗ (traceIs (t ++ [.abort msg]) ={E2, E1}=∗ True)) ⊢
      WP (panicE msg) @ s ; E1 {{ Φ }} := by
  iintro Hupd
  iapply wp_lift_step (show toVal (panicE msg) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, HtrA, Hrest⟩
  imod Hupd with ⟨%t, >Htrace, Hclose⟩
  ihave %HtrEq : ⌜σ₁.trace = t⌝ $$ [HtrA Htrace]
  · unfold traceIs; iapply singleton_ghost_eq $$ [$HtrA $Htrace]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.panic_step⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : panicE msg = lhs at Hstep
  cases Hstep with
  | panic_step =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1
    inext
    iintro _
    imod Hclose0 with _
    unfold traceIs
    imod ghost_map_update (t ++ [.abort msg]) $$ HtrA Htrace with ⟨HtrA', Htrace'⟩
    imod Hclose $$ Htrace' with _
    imodintro
    isplitl [HtrA' Hrest]
    · isplitr; · ipureintro; exact hct
      isplitl [HtrA']
      · rw [singleton_map_insert_eq, HtrEq]; iexact HtrA'
      iexact Hrest
    isplitr
    · iapply wp_div; itrivial
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Direct `wp_panic`: any panic is `NotStuck` when the caller owns `traceIs t`. -/
theorem wp_panic (msg : String) (t : Trace) :
    (▷ traceIs t) ⊢ WP (panicE msg) @ s ; E {{ Φ }} := by
  iintro Htrace
  iapply wp_panic_fupd msg E E
  imodintro
  iexists t
  iframe Htrace
  iintro _; imodintro; itrivial

/-- Intentional `panicE msg` is NEVER stuck. -/
theorem panicE_not_stuck (msg : String) (σ : PionState) :
    PrimStep.NotStuck (panicE msg, σ) :=
  Or.inr ⟨[], ITree.div, { σ with trace := σ.trace ++ [.abort msg] }, [], PionPrimStep.panic_step⟩

/-- Undefined behavior `ubE k` has NO valid step and is ALWAYS stuck. -/
theorem ubE_no_step (k : UBKind) (σ : PionState) :
    ¬ ∃ obs e' σ' efs, PionPrimStep (ubE k, σ) obs (e', σ', efs) := by
  rintro ⟨obs, e', σ', efs, Hstep⟩
  generalize heq : ubE k = lhs at Hstep
  cases Hstep with
  | div_step => exact ITree.vis_ne_div heq
  | _ => cases (ITree.vis_inj heq).1

theorem ubE_stuck (k : UBKind) (σ : PionState) : ¬ PrimStep.NotStuck (ubE k, σ) := by
  intro hns
  rcases hns with hval | ⟨obs, e', σ', efs, hstep⟩
  · simp [ubE, failE] at hval
  · exact ubE_no_step k σ ⟨obs, e', σ', efs, hstep⟩

theorem wp_ub_exfalso (k : UBKind) :
    False ⊢ WP (ubE k) @ s ; E {{ Φ }} := by
  iintro ⟨⟩

theorem twp_ub_exfalso (k : UBKind) :
    False ⊢ WP (ubE k) @ s ; E [{ Φ }] := by
  iintro ⟨⟩

/-! #### C callback registration (`registerCb` sync & `#any_thread`) -/

private theorem twp_registerCb_sync_raw (cb : CallbackEntry) (hnotAny : cb.anyThread = false)
    (body : List Val → List Val → Expr)
    (hct_cb : PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body)
    (cbs : List CallbackEntry) :
    cbListIs cbs ∗ (cbListIs (cbs ++ [cb]) -∗ Φ .unit) ⊢
      WP (registerCbE cb.id cb.env cb.argShape cb.retShape false) @ s ; E [{ Φ }] := by
  iintro ⟨Hcb, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (registerCbE _ _ _ _ _) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, Htr, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HcbEq : ⌜σ₁.callbacks = cbs⌝ $$ [HcbA Hcb]
  · unfold cbListIs; iapply singleton_ghost_eq $$ [$HcbA $Hcb]
  have hct_σ : σ₁.ct cb.id = some body := hct.symm ▸ hct_cb
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.registerCb_sync_step rfl hct_σ⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : registerCbE cb.id cb.env cb.argShape cb.retShape false = lhs at Hstep
  cases Hstep with
  | registerCb_sync_step _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    have hcb_eq : (⟨cb.id, cb.env, cb.argShape, cb.retShape, false⟩ : CallbackEntry) = cb := by
      cases cb; dsimp at hnotAny; subst hnotAny; rfl
    unfold cbListIs
    imod ghost_map_update (cbs ++ [cb]) $$ HcbA Hcb with ⟨HcbA', Hcb'⟩
    imodintro
    isplitr; · itrivial
    isplitl [Htr HcbA' Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      isplitl [Htr]; · iexact Htr
      isplitl [HcbA']
      · simp only [HcbEq, hcb_eq, singleton_map_insert_eq]; iexact HcbA'
      iframe Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hcb'
  | registerCb_anyThread_step hany _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1; cases hany
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

private theorem wp_registerCb_sync_raw (cb : CallbackEntry) (hnotAny : cb.anyThread = false)
    (body : List Val → List Val → Expr)
    (hct_cb : PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body)
    (cbs : List CallbackEntry) :
    (▷ cbListIs cbs) ∗ (▷ (cbListIs (cbs ++ [cb]) -∗ Φ .unit)) ⊢
      WP (registerCbE cb.id cb.env cb.argShape cb.retShape false) @ s ; E {{ Φ }} := by
  iintro ⟨>Hcb, HΦ⟩
  iapply twp.wp_step _ (show toVal (registerCbE _ _ _ _ _) = none from toVal_vis _ _) $$ HΦ
  iapply twp_registerCb_sync_raw cb hnotAny body hct_cb cbs $$ [$Hcb]
  iintro Hcb' HΦ
  imodintro
  iapply HΦ $$ Hcb'

/-- Register a thread-ID-aware synchronous C callback (`anyThread = false`) into
    `cbRegistryTid N P`. -/
theorem wp_registerCbTid (N : Namespace) (P : Nat → IProp GF) (id : ClosId) (env : List Val)
    (argShape : ExpRel → List Val → Prop) (retShape : ExpRel → Val → Prop)
    (body : List Val → List Val → Expr)
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    cbRegistryTid N P ∗
    (□ ∀ (t : Nat) (cbArgs : List Val) (expRel : ExpRel),
      ⌜argShape expRel cbArgs⌝ -∗
      exposedSubOracle expRel -∗
      allExposed (Val.locsList cbArgs) -∗
      P t -∗
      WP (bindTid t (body env cbArgs)) @ Stuckness.NotStuck ; ⊤ {{ v,
        P t ∗ cbRetPost retShape v }}) ∗
    ▷ Φ .unit ⊢
      WP (registerCbE id env argShape retShape false) @ s ; ⊤ {{ Φ }} := by
  iintro ⟨#Hreg, #HbodySpec, HΦ⟩
  iinv Hreg with Hbody
  icases Hbody with ⟨%cbs, >Hcb, Hspecs⟩
  iapply wp_registerCb_sync_raw ⟨id, env, argShape, retShape, false⟩ rfl body hct cbs
  isplitl [Hcb]
  · inext; iexact Hcb
  iintro !> Hcb'
  imodintro
  isplitl [Hcb' Hspecs]
  · inext
    iexists (cbs ++ [⟨id, env, argShape, retShape, false⟩])
    iframe Hcb'
    iapply BigSepL.bigSepL_append.mpr
    iframe Hspecs
    iapply BigSepL.bigSepL_cons.mpr
    isplitr
    · unfold cbSpecTid
      iexists body
      isplitr; · ipureintro; exact hct
      iexact HbodySpec
    · iapply BigSepL.bigSepL_nil.mpr; itrivial
  · iexact HΦ

/-- Register a main-thread synchronous C callback (`anyThread = false`) into `cbRegistry N P`. -/
theorem wp_registerCb (N : Namespace) (P : IProp GF) (id : ClosId) (env : List Val)
    (argShape : ExpRel → List Val → Prop) (retShape : ExpRel → Val → Prop)
    (body : List Val → List Val → Expr)
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    cbRegistry N P ∗
    (□ ∀ (cbArgs : List Val) (expRel : ExpRel),
      ⌜argShape expRel cbArgs⌝ -∗
      exposedSubOracle expRel -∗
      allExposed (Val.locsList cbArgs) -∗
      P -∗
      WP (body env cbArgs) @ Stuckness.NotStuck ; ⊤ {{ v,
        P ∗ cbRetPost retShape v }}) ∗
    ▷ Φ .unit ⊢
      WP (registerCbE id env argShape retShape false) @ s ; ⊤ {{ Φ }} := by
  iintro ⟨#Hreg, #HbodySpec, HΦ⟩
  iapply wp_registerCbTid N (fun t => iprop(⌜t = 0⌝ ∗ P)) id env argShape retShape body hct
  iframe Hreg HΦ
  iintro !> %t %cbArgs %expRel %harg #Hor #Hexp ⟨%ht0, HP⟩
  subst ht0
  rw [bindTid_zero]
  iapply wp_wand $$ [HP]
  · iapply HbodySpec $$ %cbArgs %expRel %harg Hor Hexp HP
  iintro %v ⟨HP', Hret⟩
  isplitl [HP']
  · isplitr; · ipureintro; rfl
    iexact HP'
  · iexact Hret

/-- Verification of the external `#any_thread` driver thread `extDriverE cb` via Löb induction. -/
theorem wp_extDriver (cb : CallbackEntry) :
    anyThreadCbSpec cb ⊢ WP (extDriverE cb) @ Stuckness.NotStuck ; ⊤ {{ _v, True }} := by
  iintro #Hspec
  iloeb as IH
  iapply wp_lift_step (show toVal (extDriverE cb) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HexpM⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    exact ⟨[], _, _, [], PionPrimStep.extCbLoop_idle_step⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : extDriverE cb = lhs at Hstep
  cases Hstep with
  | extCbLoop_idle_step =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext
    iintro _
    imod Hclose0 with _
    imodintro
    isplitl [HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm]
    · iapply stateInterp_intro hct hcons
      iframe HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    isplitl [IH]
    · iexact IH
    · isimp; itrivial
  | @extCbLoop_call_step _ body cbArgs cTid _ _ h' hcOdd hcbCt hcbSh hcbExp hrel =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    have hcbCt' : PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body := hct ▸ hcbCt
    let newL := newExposedList σ₁.heap h'
    have hnd_new : (newL.map Prod.fst).Nodup := newExposedList_nodup σ₁.heap h'
    have hfresh_new : ∀ l v sh, (l, v, sh) ∈ newL →
        Iris.Std.get? ghMap l = none ∧ Iris.Std.get? expMap l = none := by
      intro l v sh hmem
      obtain ⟨hnone, _⟩ := (mem_newExposedList_iff σ₁.heap h' l v sh).mp hmem
      have hc := hcons l; rw [hnone] at hc
      exact ⟨hc.1, hc.2.1⟩
    have hcons' := hcons.ext_preserve hrel
    inext
    iintro _
    imod Hclose0 with _
    imod ghost_alloc_new_exposed ghMap expMap newL hnd_new hfresh_new
      $$ [$Hgh $HexpA $HexpM] with ⟨Hgh', HexpA', #HexpM', _HnewAcc⟩
    imodintro
    isplitl [HtrA HcbA Htid Hgh' HrA HwA HexpA' Hrm Hwm]
    · iapply stateInterp_intro hct hcons'
      iframe HtrA HcbA Htid Hgh' HrA HwA HexpA' Hrm Hwm HexpM'
    isplitl [IH]
    · iexact IH
    · iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · ihave #HcbArgsExp : allExposed (Val.locsList cbArgs) $$ []
        · iapply allExposed_of_lookup (insertMany expMap (newL.map fun p => (p.1, p.2.2))) (Val.locsList cbArgs)
            (fun l hl => (hcons'.isExposed_iff l).mp (hcbExp l hl)) $$ HexpM'
        ihave #Horacle : exposedSubOracle (isExposedSub h') $$ []
        · iapply exposedMap_sub_oracle hcons'.isExposedWith_iff $$ HexpM'
        iapply wp_bind_expr
        iapply wp_wand $$ []
        · irevert Hspec; unfold anyThreadCbSpec; iintro #Hspec
          icases Hspec with ⟨%body', %hbody', #HbodySpec⟩
          rw [hcbCt'] at hbody'; cases hbody'
          iapply HbodySpec $$ %cTid %cbArgs %(isExposedSub h') %hcOdd %hcbSh Horacle HcbArgsExp
        iintro %ret HretPost
        iapply wp_checkRet cb.retShape ret
        iframe HretPost
        inext; dsimp [IrisGS_gen.forkPost]; itrivial
      · iapply BigSepL.bigSepL_nil.mpr; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Register an `#any_thread` C callback (`anyThread = true`): requires `id` to be
    linked to `body` in `PionGS.ct GF`, forks an external driver thread immediately,
    requires no `cbRegistry`, and passes an arbitrary odd C-thread ID `cTid % 2 = 1`
    (allowing C-thread reuse across entries, disjoint from main `0` and spawned Pion threads). -/
theorem wp_registerCb_anyThread (id : ClosId) (env : List Val)
    (argShape : ExpRel → List Val → Prop) (retShape : ExpRel → Val → Prop)
    (body : List Val → List Val → Expr)
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    (□ ∀ (cTid : Nat) (cbArgs : List Val) (expRel : ExpRel),
      ⌜cTid % 2 = 1⌝ -∗
      ⌜argShape expRel cbArgs⌝ -∗
      exposedSubOracle expRel -∗
      allExposed (Val.locsList cbArgs) -∗
      WP (bindTid cTid (body env cbArgs)) @ Stuckness.NotStuck ; ⊤ {{ v,
        cbRetPost retShape v }}) ∗
    ▷ Φ .unit ⊢
      WP (registerCbE id env argShape retShape true) @ s ; E {{ Φ }} := by
  iintro ⟨#HbodySpec, HΦ⟩
  iapply wp_lift_step (show toVal (registerCbE _ _ _ _ _) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct_eq, Hrest⟩
  have hct_σ : σ₁.ct id = some body := hct_eq.symm ▸ hct
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, _, PionPrimStep.registerCb_anyThread_step rfl hct_σ⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : registerCbE id env argShape retShape true = lhs at Hstep
  cases Hstep with
  | registerCb_anyThread_step _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext
    iintro _
    imod Hclose with _
    imodintro
    isplitl [Hrest]
    · isplitr; · ipureintro; exact hct_eq
      iexact Hrest
    isplitl [HΦ]
    · iapply wp_value'; iexact HΦ
    · iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · iapply wp_stuck_mono (s₁ := .NotStuck) (s₂ := s) (by rintro ⟨h, _⟩; cases h)
        iapply wp_extDriver
        unfold anyThreadCbSpec
        iexists body
        isplitr; · ipureintro; exact hct
        iexact HbodySpec
      · iapply BigSepL.bigSepL_nil.mpr; itrivial
  | registerCb_sync_step hnotAny _ =>
    obtain ⟨heq1, _⟩ := ITree.vis_inj heq; cases heq1; cases hnotAny
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-! #### External calls: `extStart`, `extWait`, `extRet`, `lend`, and composed rules -/

/-- Pure satisfiability condition guaranteeing `extRet` is `NotStuck`.
    `unexp l` records which lent locations are guaranteed unexposed (default `False`,
    so `extRetSatisfiable_const` and `extRetSatisfiable_ref` work for any mix of
    exposed and unexposed lends; `extRetSatisfiable_lent_loc` uses `unexp s.loc`). -/
def ExtRetSatisfiable (lend : List LendSpec) (retOk : ExpRel → Val → Prop)
    (unexp : Loc → Prop := fun _ => False) : Prop :=
  ∀ (h : PionMapF Cell),
    (∀ l c, Iris.Std.get? h l = some c → c.exposed = true →
      ShapeRel.IsPreorder c.shape ∧ c.val.allLocs (isExposed h)) →
    (∀ s ∈ lend, ∃ c, Iris.Std.get? h s.loc = some c ∧
      ((c.exposed = true ∧ ¬ unexp s.loc) ∨
       (c.exposed = false ∧
         match s.mode with
         | .readOnly => ∃ n, c.lock = .reading n
         | .readWrite => c.lock = .writing))) →
    ∃ (h' : PionMapF Cell) (v : Val),
      ExtRetHeapRel lend h h' ∧
      retOk (extRetExpRel lend h') v ∧
      v.allLocs (fun l => isExposed h' l ∨ l ∈ lend.map LendSpec.loc)

/-- Helper map update releasing unexposed lent cells with concrete witness values for
    `.readWrite` entries; already-exposed cells are left unchanged. -/
private def releaseLendMap (h : PionMapF Cell) (lend : List LendSpec) (vals : Loc → Val) :
    PionMapF Cell :=
  lend.foldl (fun acc s =>
    match Iris.Std.get? acc s.loc with
    | some c =>
      if c.exposed then acc
      else
        match s.mode with
        | .readOnly =>
          let lk' := match c.lock with
            | .reading 0 => .idle
            | .reading (n + 1) => .reading n
            | other => other
          Iris.Std.insert acc s.loc { c with lock := lk' }
        | .readWrite =>
          Iris.Std.insert acc s.loc { c with val := vals s.loc, lock := .idle }
    | none => acc) h

private theorem get?_releaseLendMap_not_mem (h : PionMapF Cell) (lend : List LendSpec)
    (vals : Loc → Val) (l : Loc) (hnot : l ∉ lend.map LendSpec.loc) :
    Iris.Std.get? (releaseLendMap h lend vals) l = Iris.Std.get? h l := by
  unfold releaseLendMap
  induction lend generalizing h with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.foldl_cons]
    rw [ih _ hnot.2]
    cases Iris.Std.get? h hd.loc with
    | none => rfl
    | some c =>
      dsimp only
      split
      · rfl
      · cases hd.mode <;> dsimp only <;> rw [LawfulPartialMap.get?_insert_ne (Ne.symm hnot.1)]

private theorem get?_releaseLendMap_already_exposed (h : PionMapF Cell) (lend : List LendSpec)
    (vals : Loc → Val) {l : Loc} {c : Cell} (hget : Iris.Std.get? h l = some c)
    (hexp : c.exposed = true) :
    Iris.Std.get? (releaseLendMap h lend vals) l = some c := by
  unfold releaseLendMap
  induction lend generalizing h with
  | nil => exact hget
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    cases hhd : Iris.Std.get? h hd.loc with
    | none => exact ih h hget
    | some c0 =>
      dsimp only
      cases he : c0.exposed with
      | true => simp only [↓reduceIte]; exact ih h hget
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : hd.loc ≠ l := by
          intro heq; subst heq; rw [hget] at hhd; cases hhd; rw [hexp] at he; cases he
        cases hd.mode <;> dsimp only <;>
          exact ih _ (by rw [LawfulPartialMap.get?_insert_ne hne, hget])

private theorem get?_releaseLendMap_mem_unexposed (h : PionMapF Cell) (lend : List LendSpec)
    (vals : Loc → Val) (hnd : (lend.map LendSpec.loc).Nodup)
    {s : LendSpec} (hmem : s ∈ lend) {c : Cell} (hget : Iris.Std.get? h s.loc = some c)
    (hunexp : c.exposed = false) :
    Iris.Std.get? (releaseLendMap h lend vals) s.loc = some (match s.mode with
      | .readOnly =>
        { c with lock := match c.lock with
          | .reading 0 => .idle
          | .reading (n + 1) => .reading n
          | other => other }
      | .readWrite => { c with val := vals s.loc, lock := .idle }) := by
  unfold releaseLendMap
  induction lend generalizing h with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hget]
      simp only [hunexp, Bool.false_eq_true, ↓reduceIte]
      cases s.mode <;> dsimp only <;>
        exact (get?_releaseLendMap_not_mem _ tl vals s.loc hnd.1).trans
          (LawfulPartialMap.get?_insert_eq rfl)
    · have hne : hd.loc ≠ s.loc := fun heq => hnd.1 (List.mem_map.mpr ⟨s, htl, heq.symm⟩)
      cases Iris.Std.get? h hd.loc with
      | none => exact ih h hnd.2 htl hget
      | some c0 =>
        dsimp only
        split
        · exact ih h hnd.2 htl hget
        · cases hd.mode <;> dsimp only <;>
            exact ih _ hnd.2 htl (by rw [LawfulPartialMap.get?_insert_ne hne, hget])

private theorem isExposed_releaseLendMap_iff {h : PionMapF Cell} {lend : List LendSpec}
    {vals : Loc → Val} (hnd : (lend.map LendSpec.loc).Nodup)
    (hall : ∀ s ∈ lend, ∃ c, Iris.Std.get? h s.loc = some c) (l : Loc) :
    isExposed (releaseLendMap h lend vals) l ↔ isExposed h l := by
  by_cases hmem : l ∈ lend.map LendSpec.loc
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨c, hc⟩ := hall s hs
    cases he : c.exposed with
    | true =>
      have hg := get?_releaseLendMap_already_exposed h lend vals hc he
      constructor
      · intro _; exact ⟨c, hc, he⟩
      · intro _; exact ⟨c, hg, he⟩
    | false =>
      have hg := get?_releaseLendMap_mem_unexposed h lend vals hnd hs hc he
      constructor
      · rintro ⟨c', hc', he'⟩
        rw [hg] at hc'; cases hc'
        cases hm : s.mode <;> simp only [hm] at he' <;> rw [he] at he' <;> cases he'
      · rintro ⟨c', hc', he'⟩; rw [hc] at hc'; cases hc'; rw [he] at he'; cases he'
  · have hg := get?_releaseLendMap_not_mem h lend vals l hmem
    constructor
    · rintro ⟨c, hc, he⟩; rw [hg] at hc; exact ⟨c, hc, he⟩
    · rintro ⟨c, hc, he⟩; exact ⟨c, by rw [hg, hc], he⟩

/-- Constructive `ExtRetSatisfiable` whenever each writable `lend` shape has a
    loc-free witness and `retOk` accepts a loc-free value regardless of `expRel`.
    Works for any mix of exposed and unexposed lent cells and any `unexp`. -/
theorem extRetSatisfiable_const {lend : List LendSpec}
    {retOk : ExpRel → Val → Prop} {unexp : Loc → Prop}
    (hnd : (lend.map LendSpec.loc).Nodup)
    (hlendW : ∀ s ∈ lend, s.mode = .readWrite → ∃ v : Val, s.shape v ∧ v.locs = [])
    (hret : ∃ v : Val, (∀ expRel, retOk expRel v) ∧ v.locs = []) :
    ExtRetSatisfiable lend retOk unexp := by
  classical
  intro h hw hlock
  let vals : Loc → Val := fun l =>
    if hmem : ∃ s ∈ lend, s.loc = l ∧ s.mode = .readWrite then
      (hlendW hmem.choose hmem.choose_spec.1 hmem.choose_spec.2.2).choose
    else .unit
  let h' := releaseLendMap h lend vals
  have hall_ex : ∀ s ∈ lend, ∃ c, Iris.Std.get? h s.loc = some c :=
    fun s hs => let ⟨c, hc, _⟩ := hlock s hs; ⟨c, hc⟩
  have hisExp : ∀ l, isExposed h' l ↔ isExposed h l :=
    isExposed_releaseLendMap_iff hnd hall_ex
  obtain ⟨v0, hv0, hv0_locs⟩ := hret
  refine ⟨h', v0, ?_, hv0 (extRetExpRel lend h'), Val.allLocs_of_locs_nil hv0_locs⟩
  intro l
  cases hg : Iris.Std.get? h l with
  | none =>
    have hnot : l ∉ lend.map LendSpec.loc := by
      intro hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      obtain ⟨c, hc, _⟩ := hlock s hs
      rw [hg] at hc; cases hc
    exact ⟨hnot, Or.inl ((get?_releaseLendMap_not_mem h lend vals l hnot).trans hg)⟩
  | some c1 =>
    cases hexp : c1.exposed with
    | true =>
      simp only [hexp, ↓reduceIte]
      obtain ⟨hpre1, hlocs1⟩ := hw l c1 hg hexp
      refine ⟨c1.val, hpre1.1 c1.val, Val.allLocs_mono (fun x hx => (hisExp x).mpr hx) hlocs1, ?_⟩
      have h'eq := get?_releaseLendMap_already_exposed h lend vals hg hexp
      cases c1; dsimp only at hexp h'eq ⊢; subst hexp; exact h'eq
    | false =>
      simp only [hexp, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro s hs hloc
        subst hloc
        obtain ⟨c0, hc0, hcase⟩ := hlock s hs
        rw [hg] at hc0; cases hc0
        rcases hcase with ⟨he1, _⟩ | ⟨_, hlk⟩
        · rw [hexp] at he1; cases he1
        · have hg' := get?_releaseLendMap_mem_unexposed h lend vals hnd hs hg hexp
          simp only [hexp] at hg'
          cases hm : s.mode with
          | readOnly =>
            rw [hm] at hlk hg'; dsimp only at hlk hg'
            obtain ⟨n, hn⟩ := hlk
            cases n with
            | zero => left; exact ⟨hn, by rw [hn] at hg'; exact hg'⟩
            | succ m => right; exact ⟨m, hn, by simp only [hn] at hg'; exact hg'⟩
          | readWrite =>
            rw [hm] at hlk hg'; dsimp only at hlk hg'
            refine ⟨hlk, vals s.loc, ?_, ?_, hg'⟩
            · have hmem : ∃ s' ∈ lend, s'.loc = s.loc ∧ s'.mode = .readWrite := ⟨s, hs, rfl, hm⟩
              have heq_s : hmem.choose = s := by
                have hnodup_eq : ∀ {α β : Type _} {f : α → β} {xs : List α},
                    (xs.map f).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → f a = f b → a = b := by
                  intro α β f xs hnd'
                  induction xs with
                  | nil => intro _ _ ha; cases ha
                  | cons x xs ih =>
                    simp only [List.map_cons, List.nodup_cons] at hnd'
                    intro a b ha hb hfab
                    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact (hnd'.1 (List.mem_map.mpr ⟨b, hb', hfab.symm⟩)).elim
                    · exact (hnd'.1 (List.mem_map.mpr ⟨a, ha', hfab⟩)).elim
                    · exact ih hnd'.2 ha' hb' hfab
                exact hnodup_eq hnd hmem.choose_spec.1 hs hmem.choose_spec.2.1
              have hsh_eq : hmem.choose.shape = s.shape := congrArg LendSpec.shape heq_s
              have hspec := (hlendW hmem.choose hmem.choose_spec.1 hmem.choose_spec.2.2).choose_spec
              change s.shape (if h : ∃ s' ∈ lend, s'.loc = s.loc ∧ s'.mode = .readWrite then
                (hlendW h.choose h.choose_spec.1 h.choose_spec.2.2).choose else .unit)
              simp only [hmem, ↓reduceDIte]
              exact hsh_eq ▸ hspec.1
            · have hmem : ∃ s' ∈ lend, s'.loc = s.loc ∧ s'.mode = .readWrite := ⟨s, hs, rfl, hm⟩
              have hspec := (hlendW hmem.choose hmem.choose_spec.1 hmem.choose_spec.2.2).choose_spec
              apply Val.allLocs_of_locs_nil
              change (if h : ∃ s' ∈ lend, s'.loc = s.loc ∧ s'.mode = .readWrite then
                (hlendW h.choose h.choose_spec.1 h.choose_spec.2.2).choose else .unit).locs = []
              simp only [hmem, ↓reduceDIte]
              exact hspec.2
      · intro hnot
        exact (get?_releaseLendMap_not_mem h lend vals l hnot).trans hg

/-- Constructive `ExtRetSatisfiable` for `extT (Ref α)`: allocates a fresh exposed
    cell holding `Codec.encode a0` with `predShape (Codec.Matches α)`. -/
theorem extRetSatisfiable_ref {α : Type 0} [Codec α] {lend : List LendSpec}
    {unexp : Loc → Prop}
    (hnd : (lend.map LendSpec.loc).Nodup)
    (hlendW : ∀ s ∈ lend, s.mode = .readWrite → ∃ v : Val, s.shape v ∧ v.locs = [])
    (a0 : α) (ha0 : (Codec.encode a0).locs = []) :
    ExtRetSatisfiable lend (Codec.retOk (Ref α)) unexp := by
  classical
  intro h hw hlock
  obtain ⟨hmid, _, hrel_mid, _, _⟩ :=
    extRetSatisfiable_const (retOk := fun _ _ => True) (unexp := unexp) hnd hlendW
      ⟨.unit, fun _ => trivial, rfl⟩ h hw hlock
  obtain ⟨lfresh, hfresh_mid⟩ := exists_fresh_key hmid
  have hfresh_h : Iris.Std.get? h lfresh = none := by
    have hr := hrel_mid lfresh
    cases hg : Iris.Std.get? h lfresh with
    | none => rfl
    | some c1 =>
      rw [hg] at hr
      cases he : c1.exposed with
      | true =>
        simp only [he, ↓reduceIte] at hr
        obtain ⟨_, _, _, hg2⟩ := hr
        rw [hfresh_mid] at hg2; cases hg2
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at hr
        by_cases hmem : lfresh ∈ lend.map LendSpec.loc
        · obtain ⟨s, hs, hloc⟩ := List.mem_map.mp hmem
          have hs_rel := hr.1 s hs hloc
          cases hm : s.mode with
          | readOnly =>
            rw [hm] at hs_rel
            rcases hs_rel with ⟨_, hg2⟩ | ⟨_, _, hg2⟩ <;> (rw [hfresh_mid] at hg2; cases hg2)
          | readWrite =>
            rw [hm] at hs_rel
            obtain ⟨_, _, _, _, hg2⟩ := hs_rel
            rw [hfresh_mid] at hg2; cases hg2
        · have hg2 := hr.2 hmem
          rw [hfresh_mid] at hg2; cases hg2
  have hfresh_not_lend : lfresh ∉ lend.map LendSpec.loc := by
    have hr := hrel_mid lfresh; rw [hfresh_h] at hr; exact hr.1
  let cnew : Cell := Cell.mk (Codec.encode a0) .idle true (predShape (Codec.Matches α))
  let h' := Iris.Std.insert hmid lfresh cnew
  have hisExp_mono : ∀ x, isExposed hmid x → isExposed h' x := by
    rintro x ⟨cx, hcx, hex⟩
    have hne : x ≠ lfresh := fun heq => by subst heq; rw [hfresh_mid] at hcx; cases hcx
    exact ⟨cx, by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hne), hcx], hex⟩
  have hnew_sub : isExposedSub h' lfresh (Codec.Matches α) :=
    ⟨cnew, LawfulPartialMap.get?_insert_eq rfl, rfl, predShape_isPreorder _,
      fun v' hv' => predShape_apply (Codec.matches_encode a0) hv'⟩
  refine ⟨h', .loc lfresh, ?_, ⟨lfresh, rfl, Or.inl hnew_sub⟩, ?_⟩
  · intro l
    by_cases hll : l = lfresh
    · subst hll
      rw [hfresh_h]
      refine ⟨hfresh_not_lend, Or.inr ⟨cnew, LawfulPartialMap.get?_insert_eq rfl, rfl, rfl,
        predShape_isPreorder _, Val.allLocs_of_locs_nil ha0⟩⟩
    · have hr := hrel_mid l
      cases hg : Iris.Std.get? h l with
      | none =>
        rw [hg] at hr
        refine ⟨hr.1, ?_⟩
        rcases hr.2 with hg2 | ⟨c2, hg2, he2, hlk2, hpre2, hlocs2⟩
        · left; rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2]
        · right
          exact ⟨c2, by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2],
            he2, hlk2, hpre2, Val.allLocs_mono hisExp_mono hlocs2⟩
      | some c1 =>
        rw [hg] at hr
        cases he1 : c1.exposed with
        | true =>
          simp only [he1, ↓reduceIte] at hr ⊢
          obtain ⟨v2, hstep2, hlocs2, hg2⟩ := hr
          exact ⟨v2, hstep2, Val.allLocs_mono hisExp_mono hlocs2,
            by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2]⟩
        | false =>
          simp only [he1, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          refine ⟨fun s hs hloc => ?_, fun hnot => by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hr.2 hnot]⟩
          have hres := hr.1 s hs hloc
          cases hm : s.mode with
          | readOnly =>
            rw [hm] at hres; dsimp only at hres ⊢
            rcases hres with ⟨hlk, hg2⟩ | ⟨n, hlk, hg2⟩
            · left; exact ⟨hlk, by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2]⟩
            · right; exact ⟨n, hlk, by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2]⟩
          | readWrite =>
            rw [hm] at hres; dsimp only at hres ⊢
            obtain ⟨hlk, v2, hsh2, hlocs2, hg2⟩ := hres
            exact ⟨hlk, v2, hsh2, Val.allLocs_mono hisExp_mono hlocs2,
              by rw [LawfulPartialMap.get?_insert_ne (Ne.symm hll), hg2]⟩
  · intro x hx
    simp only [Val.locs_loc, List.mem_singleton] at hx
    subst hx
    exact Or.inl (isExposed_of_isExposedSub hnew_sub)

/-- Constructive `ExtRetSatisfiable` when C returns an unexposed writable lent pointer
    `.loc s.loc` (e.g., `memcpy(dst, src, n)` returning `dst`). -/
theorem extRetSatisfiable_lent_loc {lend : List LendSpec} {s : LendSpec}
    {retOk : ExpRel → Val → Prop} {unexp : Loc → Prop}
    (hnd : (lend.map LendSpec.loc).Nodup)
    (hs : s ∈ lend) (hmode : s.mode = .readWrite) (hunexp : unexp s.loc)
    (hlendW : ∀ s' ∈ lend, s'.mode = .readWrite → ∃ v : Val, s'.shape v ∧ v.locs = [])
    (hret : ∀ (expRel : ExpRel),
      (∀ sh, (∀ v, s.shape v → sh v) → expRel s.loc sh) →
      retOk expRel (.loc s.loc)) :
    ExtRetSatisfiable lend retOk unexp := by
  intro h hw hlock
  obtain ⟨h', _, hrel, _, _⟩ :=
    extRetSatisfiable_const (retOk := fun _ _ => True) (unexp := unexp) hnd hlendW
      ⟨.unit, fun _ => trivial, rfl⟩ h hw hlock
  have hmem_loc : s.loc ∈ lend.map LendSpec.loc := List.mem_map.mpr ⟨s, hs, rfl⟩
  obtain ⟨c1, hc1, hcase⟩ := hlock s hs
  rcases hcase with ⟨_, hnotu⟩ | ⟨hexp1, _⟩
  · exact (hnotu hunexp).elim
  · have hr := hrel s.loc
    rw [hc1] at hr
    simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hr
    have hres := hr.1 s hs rfl
    rw [hmode] at hres; dsimp only at hres
    obtain ⟨_, v2, hsh2, _, hg2⟩ := hres
    refine ⟨h', .loc s.loc, hrel, ?_, ?_⟩
    · apply hret (extRetExpRel lend h')
      intro sh himp
      exact Or.inr ⟨hmem_loc, { val := v2, lock := .idle, exposed := false, shape := c1.shape }, hg2, rfl, himp v2 hsh2⟩
    · intro x hx
      simp only [Val.locs_loc, List.mem_singleton] at hx
      subst hx
      exact Or.inr hmem_loc

private theorem lendVals_insert_not_mem (h : PionMapF Cell) (l : Loc) (c : Cell)
    (lend : List LendSpec) (hnot : l ∉ lend.map LendSpec.loc) :
    lendVals (Iris.Std.insert h l c) lend = lendVals h lend := by
  unfold lendVals
  induction lend with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.filterMap_cons]
    rw [LawfulPartialMap.get?_insert_ne hnot.1, ih hnot.2]

/-- Helper: acquire ghost read/write receipts for a list of `LendPre` entries
    (both `.unexposed` and `.exposed`). -/
private theorem acquireLend_ghost
    (h : PionMapF Cell) (ghMap : PionMapF HeapSlot)
    (rmap : PionMapF (Loc × DFrac × HeapSlot)) (wmap : PionMapF HeapSlot)
    (expMap : PionMapF ShapeRel)
    (lends : List LendPre)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hcons : HeapConsistent h ghMap rmap wmap expMap)
    (batch : List Loc) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
    (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed batch lp) ⊢
      |==> ∃ (rmap' : PionMapF (Loc × DFrac × HeapSlot)) (wmap' : PionMapF HeapSlot)
          (lrcpts : List LendReceiptItem),
        ⌜HeapConsistent (acquireLend h (lends.map LendPre.toSpec)) ghMap rmap' wmap' expMap ∧
         LendReceiptsMatchPre lends lrcpts ∧
         lendVals h (lends.map LendPre.toSpec) = LendPre.unexposedVals lends ∧
         (∀ s ∈ lends.map LendPre.toSpec,
           ∃ c : Cell, Iris.Std.get? h s.loc = some c ∧
             (c.exposed = true ∨
              (c.exposed = false ∧
                match s.mode with
                | .readOnly =>
                    c.lock ≠ .writing ∧
                    c.val.allLocs (fun l' => isExposed h l' ∨ l' ∈ batch)
                | .readWrite =>
                    c.lock = .idle ∧
                    c.val.allLocs (isExposed h) ∧
                    s.shape c.val)))⌝ ∗
        (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
        (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap') ∗
        (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap') ∗
        (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
        ([∗map] _k ↦ entry ∈ rmap', heapElem entry.1 entry.2.1 entry.2.2) ∗
        ([∗map] l' ↦ ov' ∈ wmap', heapElem l' (.own 1) ov') ∗
        ([∗list] r ∈ lrcpts, lendReceiptRes r) := by
  induction lends generalizing h rmap wmap with
  | nil =>
    iintro ⟨Hgh, HrA, HwA, HexpA, Hrm, Hwm, _⟩
    imodintro
    iexists rmap, wmap, []
    isplitr
    · ipureintro
      exact ⟨hcons, List.Forall₂.nil, rfl, fun _ hm => by cases hm⟩
    iframe Hgh HrA HwA HexpA Hrm Hwm
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot_tl : hd.loc ∉ (tl.map LendPre.toSpec).map LendSpec.loc := by
      simpa [LendPre.toSpec, List.map_map] using hnd.1
    iintro ⟨Hgh, HrA, HwA, HexpA, Hrm, Hwm, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨Hhd, #Hhd_locs⟩, Htl⟩
    cases hd with
    | exposed l0 m0 sh0 cellSh =>
      isimp only [lendPreRes] at Hhd
      icases Hhd with #Hhd
      ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? h l0 = some c ∧ c.exposed = true ∧
          c.shape = cellSh ∧ ShapeRel.IsPreorder cellSh ∧ c.val.allLocs (isExposed h)⌝ $$ [HexpA]
      · iapply exposed_cell_info hcons; iframe HexpA Hhd
      obtain ⟨c0, hget0, hexp0, _, _, _⟩ := Hinfo
      have hh1 : acquireLend h ((LendPre.exposed l0 m0 sh0 cellSh :: tl).map LendPre.toSpec) =
          acquireLend h (tl.map LendPre.toSpec) := by
        unfold acquireLend
        simp only [List.map_cons, List.foldl_cons, LendPre.toSpec, LendPre.loc, hget0, hexp0, ↓reduceIte]
      imod ih h rmap wmap hnd.2 hcons $$ [$Hgh $HrA $HwA $HexpA $Hrm $Hwm $Htl]
        with ⟨%rmap', %wmap', %tl_rcpts, %⟨hcons', hmatch', hvals', hok'⟩,
              Hgh', HrA', HwA', HexpA', Hrm', Hwm', Htl_rcpts⟩
      imodintro
      iexists rmap', wmap', (LendReceiptItem.exposed l0 cellSh :: tl_rcpts)
      isplitr
      · ipureintro
        refine ⟨hh1 ▸ hcons', List.Forall₂.cons ⟨rfl, rfl⟩ hmatch', ?_, ?_⟩
        · simp only [List.map_cons, LendPre.unexposedVals, List.filterMap_cons]
          rw [lendVals_cons_exposed hget0 hexp0]
          exact hvals'
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | htl_s
          · exact ⟨c0, hget0, Or.inl hexp0⟩
          · exact hok' s htl_s
      iframe Hgh' HrA' HwA' HexpA' Hrm' Hwm'
      iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · unfold lendReceiptRes; iexact Hhd
      · iexact Htl_rcpts
    | unexposed l0 m0 sh0 dq0 v0 =>
      cases m0 with
      | readOnly =>
        isimp only [lendPreRes] at Hhd
        isimp only [lendPreLocsExposed] at Hhd_locs
        ihave %Hhd_locsP : ⌜∀ l' ∈ v0.locs.filter (fun l' => !(l' ∈ batch)),
            ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
        · iapply allExposed_to_pure expMap _ $$ [$HexpA $Hhd_locs]
        ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? h l0 = some c ∧
            (if c.exposed then ∃ v1, HeapSlot.unexposed v0 = .exposed v1 ∧ c.shape v1 c.val
             else HeapSlot.unexposed v0 = .unexposed c.val) ∧
            c.lock ≠ .writing ∧ Iris.Std.get? wmap l0 = none⌝ $$ [Hgh Hwm Hhd]
        · iapply heapElem_frac_not_writing hcons; isimp only [pointsTo] at Hhd; iframe Hgh Hwm Hhd
        obtain ⟨c0, hget0, hov0, hnw0, hw0⟩ := Hok
        have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
          cases he : c0.exposed with
          | true => simp [he] at hov0
          | false =>
            simp only [he, Bool.false_eq_true, ↓reduceIte] at hov0
            exact ⟨rfl, (HeapSlot.unexposed.inj hov0).symm⟩
        obtain ⟨rid, hrid⟩ := exists_fresh_key rmap
        imod ghost_map_insert rid (l0, dq0, HeapSlot.unexposed v0) hrid $$ HrA with ⟨HrA1, Hrcpt⟩
        let lk1 : LockState := match c0.lock with
          | .idle => .reading 0
          | .reading n => .reading (n + 1)
          | .writing => .writing
        let h1 := Iris.Std.insert h l0 { c0 with lock := lk1 }
        have hh1 : acquireLend h ((LendPre.unexposed l0 .readOnly sh0 dq0 v0 :: tl).map LendPre.toSpec) =
            acquireLend h1 (tl.map LendPre.toSpec) := by
          unfold acquireLend
          simp only [List.map_cons, List.foldl_cons, LendPre.toSpec, LendPre.loc, LendPre.mode,
            hget0, hexp0, Bool.false_eq_true, ↓reduceIte, h1, lk1]
          rfl
        have hisExp1 : ∀ l', isExposed h1 l' ↔ isExposed h l' :=
          isExposed_insert_same_exposed (c' := { c0 with lock := lk1 }) hget0 rfl
        have hcons1 : HeapConsistent h1 ghMap
            (Iris.Std.insert rmap rid (l0, dq0, .unexposed v0)) wmap expMap := by
          have hc := hcons l0; rw [hget0] at hc
          obtain ⟨gv0, hgv0, hexpPart0, hlkPart0⟩ := hc
          simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
          dsimp only [h1]
          apply hcons.update_same_exposed (c' := { c0 with lock := lk1 }) hget0 rfl (fun _ _ => rfl)
            (fun l' hne => readCount_insert_ne rmap rid hrid l0 l' (Ne.symm hne) dq0 (.unexposed v0))
            (fun _ _ => rfl) hgv0
            (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact hexpPart0)
          rw [readCount_insert_eq rmap rid hrid l0 dq0 (.unexposed v0)]
          cases hlk : c0.lock with
          | idle => rw [hlk] at hlkPart0; dsimp only [lk1]; rw [hlk]; exact ⟨by omega, hlkPart0.2⟩
          | reading n => rw [hlk] at hlkPart0; dsimp only [lk1]; rw [hlk]; exact ⟨by omega, hlkPart0.2⟩
          | writing => exact (hnw0 hlk).elim
        ihave Hrm1 : [∗map] _k ↦ entry ∈ Iris.Std.insert rmap rid (l0, dq0, HeapSlot.unexposed v0),
            heapElem entry.1 entry.2.1 entry.2.2 $$ [Hrm Hhd]
        · iapply (BigSepM.bigSepM_insert hrid).mpr
          isimp only [pointsTo] at Hhd; iframe Hhd Hrm
        imod ih h1 (Iris.Std.insert rmap rid (l0, dq0, .unexposed v0)) wmap hnd.2 hcons1
          $$ [$Hgh $HrA1 $HwA $HexpA $Hrm1 $Hwm $Htl]
          with ⟨%rmap', %wmap', %tl_rcpts, %⟨hcons', hmatch', hvals', hok'⟩,
                Hgh', HrA', HwA', HexpA', Hrm', Hwm', Htl_rcpts⟩
        imodintro
        iexists rmap', wmap', (LendReceiptItem.read rid l0 dq0 v0 :: tl_rcpts)
        isplitr
        · ipureintro
          refine ⟨hh1 ▸ hcons', List.Forall₂.cons ⟨rfl, rfl, rfl, rfl⟩ hmatch', ?_, ?_⟩
          · simp only [List.map_cons, LendPre.unexposedVals, List.filterMap_cons]
            rw [lendVals_cons_unexposed hget0 hexp0, hval0]
            congr 1
            exact (lendVals_insert_not_mem h l0 { c0 with lock := lk1 } _ hnot_tl).symm.trans hvals'
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | htl_s
            · refine ⟨c0, hget0, Or.inr ⟨hexp0, ?_⟩⟩
              simp only [LendPre.toSpec, LendPre.mode]
              refine ⟨hnw0, fun l' hl' => ?_⟩
              rw [hval0] at hl'
              by_cases hbin : l' ∈ batch
              · exact Or.inr hbin
              · left
                have hf : l' ∈ v0.locs.filter (fun x => !(x ∈ batch)) :=
                  List.mem_filter.mpr ⟨hl', by simp [hbin]⟩
                exact (hcons.isExposed_iff l').mpr (Hhd_locsP l' hf)
            · obtain ⟨c1, hc1, hcase1⟩ := hok' s htl_s
              have hne : s.loc ≠ l0 := by
                obtain ⟨lp, hlp, rfl⟩ := List.mem_map.mp htl_s
                intro heq; exact hnd.1 (List.mem_map.mpr ⟨lp, hlp, heq⟩)
              rw [LawfulPartialMap.get?_insert_ne (Ne.symm hne)] at hc1
              refine ⟨c1, hc1, ?_⟩
              rcases hcase1 with hexp1 | ⟨hunexp1, hrest1⟩
              · exact Or.inl hexp1
              · right; refine ⟨hunexp1, ?_⟩
                cases hsm : s.mode with
                | readOnly =>
                  simp only [hsm] at hrest1
                  exact ⟨hrest1.1, Val.allLocs_mono (fun x hx => hx.imp (fun hx1 => (hisExp1 x).mp hx1) id) hrest1.2⟩
                | readWrite =>
                  simp only [hsm] at hrest1
                  exact ⟨hrest1.1, Val.allLocs_mono (fun x hx => (hisExp1 x).mp hx) hrest1.2.1, hrest1.2.2⟩
        iframe Hgh' HrA' HwA' HexpA' Hrm' Hwm'
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hrcpt]
        · unfold lendReceiptRes; iexact Hrcpt
        · iexact Htl_rcpts
      | readWrite =>
        isimp only [lendPreRes] at Hhd
        isimp only [lendPreLocsExposed] at Hhd_locs
        icases Hhd_locs with ⟨%Hhd_shape, Hhd_locs⟩
        ihave %Hhd_locsP : ⌜∀ l' ∈ v0.locs,
            ∃ sh', Iris.Std.get? expMap l' = some sh'⌝ $$ [HexpA]
        · iapply allExposed_to_pure expMap _ $$ [$HexpA $Hhd_locs]
        ihave %Hok : ⌜∃ c : Cell, Iris.Std.get? h l0 = some c ∧
            (if c.exposed then ∃ v1, HeapSlot.unexposed v0 = .exposed v1 ∧ c.shape v1 c.val
             else HeapSlot.unexposed v0 = .unexposed c.val) ∧
            c.lock = .idle ∧ readCount rmap l0 = 0 ∧ Iris.Std.get? wmap l0 = none⌝
            $$ [Hgh Hrm Hwm Hhd]
        · iapply heapElem_one_idle hcons; isimp only [pointsTo] at Hhd; iframe Hgh Hrm Hwm Hhd
        obtain ⟨c0, hget0, hov0, hlk0, hrc0, hw0⟩ := Hok
        have ⟨hexp0, hval0⟩ : c0.exposed = false ∧ c0.val = v0 := by
          cases he : c0.exposed with
          | true => simp [he] at hov0
          | false =>
            simp only [he, Bool.false_eq_true, ↓reduceIte] at hov0
            exact ⟨rfl, (HeapSlot.unexposed.inj hov0).symm⟩
        imod ghost_map_insert l0 (HeapSlot.unexposed v0) hw0 $$ HwA with ⟨HwA1, Hwrcpt⟩
        let h1 := Iris.Std.insert h l0 { c0 with lock := .writing }
        have hh1 : acquireLend h ((LendPre.unexposed l0 .readWrite sh0 dq0 v0 :: tl).map LendPre.toSpec) =
            acquireLend h1 (tl.map LendPre.toSpec) := by
          unfold acquireLend
          simp only [List.map_cons, List.foldl_cons, LendPre.toSpec, LendPre.loc, LendPre.mode,
            hget0, hexp0, Bool.false_eq_true, ↓reduceIte, h1]
        have hisExp1 : ∀ l', isExposed h1 l' ↔ isExposed h l' :=
          isExposed_insert_same_exposed (c' := { c0 with lock := .writing }) hget0 rfl
        have hcons1 : HeapConsistent h1 ghMap rmap (Iris.Std.insert wmap l0 (.unexposed v0)) expMap := by
          have hc := hcons l0; rw [hget0] at hc
          obtain ⟨gv0, hgv0, hexpPart0, _⟩ := hc
          simp only [hexp0, Bool.false_eq_true, ↓reduceIte] at hexpPart0
          dsimp only [h1]
          apply hcons.update_same_exposed (c' := { c0 with lock := .writing }) hget0 rfl (fun _ _ => rfl) (fun _ _ => rfl)
            (fun l' hne => LawfulPartialMap.get?_insert_ne (Ne.symm hne)) hgv0
            (by simp only [hexp0, Bool.false_eq_true, ↓reduceIte]; exact hexpPart0)
          simp only [LawfulPartialMap.get?_insert_eq rfl]
          exact ⟨hrc0, by rw [hexpPart0.1, hval0]⟩
        ihave Hwm1 : [∗map] l' ↦ ov' ∈ Iris.Std.insert wmap l0 (HeapSlot.unexposed v0),
            heapElem l' (.own 1) ov' $$ [Hwm Hhd]
        · iapply (BigSepM.bigSepM_insert hw0).mpr
          isimp only [pointsTo] at Hhd; iframe Hhd Hwm
        imod ih h1 rmap (Iris.Std.insert wmap l0 (.unexposed v0)) hnd.2 hcons1
          $$ [$Hgh $HrA $HwA1 $HexpA $Hrm $Hwm1 $Htl]
          with ⟨%rmap', %wmap', %tl_rcpts, %⟨hcons', hmatch', hvals', hok'⟩,
                Hgh', HrA', HwA', HexpA', Hrm', Hwm', Htl_rcpts⟩
        imodintro
        iexists rmap', wmap', (LendReceiptItem.write l0 v0 sh0 :: tl_rcpts)
        isplitr
        · ipureintro
          refine ⟨hh1 ▸ hcons', List.Forall₂.cons ⟨rfl, rfl, rfl, rfl⟩ hmatch', ?_, ?_⟩
          · simp only [List.map_cons, LendPre.unexposedVals, List.filterMap_cons]
            rw [lendVals_cons_unexposed hget0 hexp0, hval0]
            congr 1
            exact (lendVals_insert_not_mem h l0 { c0 with lock := .writing } _ hnot_tl).symm.trans hvals'
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | htl_s
            · refine ⟨c0, hget0, Or.inr ⟨hexp0, ?_⟩⟩
              simp only [LendPre.toSpec, LendPre.mode, LendPre.shape]
              refine ⟨hlk0, fun l' hl' => ?_, hval0 ▸ Hhd_shape⟩
              rw [hval0] at hl'
              exact (hcons.isExposed_iff l').mpr (Hhd_locsP l' hl')
            · obtain ⟨c1, hc1, hcase1⟩ := hok' s htl_s
              have hne : s.loc ≠ l0 := by
                obtain ⟨lp, hlp, rfl⟩ := List.mem_map.mp htl_s
                intro heq; exact hnd.1 (List.mem_map.mpr ⟨lp, hlp, heq⟩)
              rw [LawfulPartialMap.get?_insert_ne (Ne.symm hne)] at hc1
              refine ⟨c1, hc1, ?_⟩
              rcases hcase1 with hexp1 | ⟨hunexp1, hrest1⟩
              · exact Or.inl hexp1
              · right; refine ⟨hunexp1, ?_⟩
                cases hsm : s.mode with
                | readOnly =>
                  simp only [hsm] at hrest1
                  exact ⟨hrest1.1, Val.allLocs_mono (fun x hx => hx.imp (fun hx1 => (hisExp1 x).mp hx1) id) hrest1.2⟩
                | readWrite =>
                  simp only [hsm] at hrest1
                  exact ⟨hrest1.1, Val.allLocs_mono (fun x hx => (hisExp1 x).mp hx) hrest1.2.1, hrest1.2.2⟩
        iframe Hgh' HrA' HwA' HexpA' Hrm' Hwm'
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hwrcpt]
        · unfold lendReceiptRes; iexact Hwrcpt
        · iexact Htl_rcpts

/-- Shared ghost-step preamble for `wp_extStart_fupd` and `twp_extStart`. -/
private theorem extStart_prepare (args : List Val) (lends : List LendPre)
    (hnd : (lends.map LendPre.loc).Nodup)
    (σ₁ : PionState) (ghMap : PionMapF HeapSlot)
    (rmap : PionMapF (Loc × DFrac × HeapSlot)) (wmap : PionMapF HeapSlot)
    (expMap : PionMapF ShapeRel) (hcons : HeapConsistent σ₁.heap ghMap rmap wmap expMap) :
    let specs := lends.map LendPre.toSpec
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
    (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ⊢
      |==> ∃ (rmap' : PionMapF (Loc × DFrac × HeapSlot)) (wmap' : PionMapF HeapSlot)
          (lrcpts : List LendReceiptItem),
        ⌜HeapConsistent (acquireLend σ₁.heap specs) ghMap rmap' wmap' expMap ∧
         LendReceiptsMatchPre lends lrcpts ∧
         lendVals σ₁.heap specs = LendPre.unexposedVals lends ∧
         (specs.map LendSpec.loc).Nodup ∧
         Val.allLocsList (fun l => isExposed σ₁.heap l ∨ l ∈ specs.map LendSpec.loc) args ∧
         (∀ s ∈ specs,
           ∃ c : Cell, Iris.Std.get? σ₁.heap s.loc = some c ∧
             (c.exposed = true ∨
              (c.exposed = false ∧
                match s.mode with
                | .readOnly =>
                    c.lock ≠ .writing ∧
                    c.val.allLocs (fun l' => isExposed σ₁.heap l' ∨ l' ∈ specs.map LendSpec.loc)
                | .readWrite =>
                    c.lock = .idle ∧
                    c.val.allLocs (isExposed σ₁.heap) ∧
                    s.shape c.val)))⌝ ∗
        (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
        (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap') ∗
        (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap') ∗
        (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
        ([∗map] _k ↦ entry ∈ rmap', heapElem entry.1 entry.2.1 entry.2.2) ∗
        ([∗map] l' ↦ ov' ∈ wmap', heapElem l' (.own 1) ov') ∗
        ([∗list] r ∈ lrcpts, lendReceiptRes r) := by
  let specs := lends.map LendPre.toSpec
  have hlocs_eq : specs.map LendSpec.loc = lends.map LendPre.loc := by
    simp [specs, LendPre.toSpec, List.map_map]
  iintro ⟨Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HargsExp, Hlends⟩
  ihave %HargsPure : ⌜∀ l ∈ (Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc)),
      ∃ sh, Iris.Std.get? expMap l = some sh⌝ $$ [HexpA]
  · iapply allExposed_to_pure expMap _ $$ [$HexpA $HargsExp]
  have hargs_ok : Val.allLocsList (fun l => isExposed σ₁.heap l ∨ l ∈ specs.map LendSpec.loc) args := by
    intro l hl
    by_cases hmem : l ∈ lends.map LendPre.loc
    · exact Or.inr (hlocs_eq ▸ hmem)
    · exact Or.inl ((hcons.isExposed_iff l).mpr
        (HargsPure l (List.mem_filter.mpr ⟨hl, by simp [hmem]⟩)))
  imod acquireLend_ghost σ₁.heap ghMap rmap wmap expMap lends hnd hcons (lends.map LendPre.loc)
    $$ [$Hgh $HrA $HwA $HexpA $Hrm $Hwm $Hlends]
    with ⟨%rmap', %wmap', %lrcpts, %⟨hcons', hmatch, hvals, hok⟩,
          Hgh', HrA', HwA', HexpA', Hrm', Hwm', Hlrcpts⟩
  imodintro
  iexists rmap', wmap', lrcpts
  isplitr
  · ipureintro
    refine ⟨hcons', hmatch, hvals, hlocs_eq ▸ hnd, hargs_ok, fun s hs => ?_⟩
    obtain ⟨c, hc, hcase⟩ := hok s hs
    refine ⟨c, hc, ?_⟩
    rcases hcase with hexp | ⟨hunexp, hrest⟩
    · exact Or.inl hexp
    · right; refine ⟨hunexp, ?_⟩
      cases hsm : s.mode with
      | readOnly => simp only [hsm] at hrest; exact ⟨hrest.1, hlocs_eq ▸ hrest.2⟩
      | readWrite => simp only [hsm] at hrest; exact hrest
  iframe Hgh' HrA' HwA' HexpA' Hrm' Hwm' Hlrcpts

/-- Atomic `extStart` rule with mask-changing fupd. Records `LendPre.unexposedVals lends`
    in `.call`. -/
theorem wp_extStart_fupd (fnName : String) (args : List Val) (lends : List LendPre)
    (k : CallId → Expr) (E1 E2 : CoPset)
    (hnd : (lends.map LendPre.loc).Nodup) :
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={E1, E2}=> ∃ t : Trace, ▷ traceIs t ∗
      (▷ ∀ lrcpts : List LendReceiptItem,
        ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
        traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) -∗
        ([∗list] r ∈ lrcpts, lendReceiptRes r) ={E2, E1}=∗
        WP (k (nextCallId t)) @ s ; E1 {{ Φ }})) ⊢
      WP (ITree.vis (E := PionE) (.extStart fnName args (lends.map LendPre.toSpec)) k) @ s ; E1 {{ Φ }} := by
  let specs := lends.map LendPre.toSpec
  iintro ⟨#HargsExp, Hlends, Hupd⟩
  iapply wp_lift_step (show toVal (ITree.vis (E := PionE) (.extStart fnName args specs) k) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  imod Hupd with ⟨%t, >Htrace, Hpost⟩
  ihave %HtrEq : ⌜σ₁.trace = t⌝ $$ [HtrA Htrace]
  · unfold traceIs; iapply singleton_ghost_eq $$ [$HtrA $Htrace]
  imod extStart_prepare args lends hnd σ₁ ghMap rmap wmap expMap hcons
    $$ [$Hgh $HrA $HwA $HexpA $Hrm $Hwm $HargsExp $Hlends]
    with ⟨%rmap', %wmap', %lrcpts, %⟨hcons', hmatch, hvals, hnd_specs, hargs_ok, hok_specs⟩,
          Hgh', HrA', HwA', HexpA', Hrm', Hwm', Hlrcpts⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.extStart_step hnd_specs hargs_ok hok_specs⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : ITree.vis (E := PionE) (.extStart fnName args specs) k = lhs at Hstep
  cases Hstep with
  | extStart_step _ _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext; iintro _
    imod Hclose0 with _
    unfold traceIs
    imod ghost_map_update (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) $$ HtrA Htrace
      with ⟨HtrA', Htrace'⟩
    imod Hpost $$ %lrcpts %hmatch Htrace' Hlrcpts with Hk
    imodintro
    isplitl [HtrA' HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm' HexpM]
    · iapply stateInterp_intro hct hcons'
      isplitl [HtrA']
      · simp only [HtrEq, specs, hvals, singleton_map_insert_eq]; iexact HtrA'
      iframe HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm' HexpM
    isplitl [Hk]
    · rw [HtrEq]; iexact Hk
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Atomic `extStart` rule in `TWP`. Records `LendPre.unexposedVals lends` in `.call`. -/
theorem twp_extStart (fnName : String) (args : List Val) (lends : List LendPre)
    (k : CallId → Expr) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup) :
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    traceIs t ∗
    (∀ lrcpts : List LendReceiptItem,
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) -∗
      ([∗list] r ∈ lrcpts, lendReceiptRes r) -∗
      WP (k (nextCallId t)) @ s ; E [{ Φ }]) ⊢
      WP (ITree.vis (E := PionE) (.extStart fnName args (lends.map LendPre.toSpec)) k) @ s ; E [{ Φ }] := by
  let specs := lends.map LendPre.toSpec
  iintro ⟨#HargsExp, Hlends, Htrace, Hpost⟩
  iapply twp.lift_step (show toVal (ITree.vis (E := PionE) (.extStart fnName args specs) k) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩
  ihave %HtrEq : ⌜σ₁.trace = t⌝ $$ [HtrA Htrace]
  · unfold traceIs; iapply singleton_ghost_eq $$ [$HtrA $Htrace]
  imod extStart_prepare args lends hnd σ₁ ghMap rmap wmap expMap hcons
    $$ [$Hgh $HrA $HwA $HexpA $Hrm $Hwm $HargsExp $Hlends]
    with ⟨%rmap', %wmap', %lrcpts, %⟨hcons', hmatch, hvals, hnd_specs, hargs_ok, hok_specs⟩,
          Hgh', HrA', HwA', HexpA', Hrm', Hwm', Hlrcpts⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.extStart_step hnd_specs hargs_ok hok_specs⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : ITree.vis (E := PionE) (.extStart fnName args specs) k = lhs at Hstep
  cases Hstep with
  | extStart_step _ _ _ =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imod Hclose0 with _
    unfold traceIs
    imod ghost_map_update (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) $$ HtrA Htrace
      with ⟨HtrA', Htrace'⟩
    imodintro
    isplitr; · ipureintro; rfl
    isplitl [HtrA' HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm' HexpM]
    · iapply stateInterp_intro hct hcons'
      isplitl [HtrA']
      · simp only [HtrEq, specs, hvals, singleton_map_insert_eq]; iexact HtrA'
      iframe HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm' HexpM
    isplitl [Hpost Htrace' Hlrcpts]
    · rw [HtrEq]; iapply Hpost $$ %lrcpts %hmatch Htrace' Hlrcpts
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Terminating `extWaitAtE t` rule when no synchronous callbacks are registered (`noCallbacks`). -/
theorem twp_extWaitAt_no_cb (t : Nat) :
    noCallbacks ∗ (noCallbacks -∗ Φ .unit) ⊢ WP (extWaitAtE t) @ s ; E [{ Φ }] := by
  iintro ⟨Hnocb, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (extWaitAtE t) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, HexpM⟩ !>
  ihave %HcbEq : ⌜σ₁.callbacks = []⌝ $$ [HcbA Hnocb]
  · unfold noCallbacks cbListIs; iapply singleton_ghost_eq $$ [$HcbA $Hnocb]
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.extWait_done_step⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : extWaitAtE t = lhs at Hstep
  cases Hstep with
  | extWait_done_step =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imodintro
    isplitr; · itrivial
    isplitl [HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm HexpM]
    · iapply stateInterp_intro hct hcons
      iframe HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    iapply twp_atomic_ret_post .unit Φ; iapply HΦ $$ Hnocb
  | extWait_cb_step hcbMem _ _ _ _ =>
    rw [HcbEq] at hcbMem; exact (List.not_mem_nil hcbMem).elim
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem twp_extWait_no_cb :
    noCallbacks ∗ (noCallbacks -∗ Φ .unit) ⊢ WP extWaitE @ s ; E [{ Φ }] :=
  twp_extWaitAt_no_cb 0

theorem wp_extWaitAt_no_cb (t : Nat) :
    (▷ noCallbacks) ∗ (▷ (noCallbacks -∗ Φ .unit)) ⊢ WP (extWaitAtE t) @ s ; E {{ Φ }} := by
  iintro ⟨>Hnocb, HΦ⟩
  iapply twp.wp_step _ (show toVal (extWaitAtE t) = none from toVal_vis _ _) $$ HΦ
  iapply twp_extWaitAt_no_cb t
  isplitl [Hnocb]; · iexact Hnocb
  iintro Hnocb HΦ; imodintro; iapply HΦ $$ Hnocb

theorem wp_extWait_no_cb :
    (▷ noCallbacks) ∗ (▷ (noCallbacks -∗ Φ .unit)) ⊢ WP extWaitE @ s ; E {{ Φ }} :=
  wp_extWaitAt_no_cb 0

private theorem bigSepL_extract_persistent {α : Type _} (P : α → IProp GF)
    [∀ x, Persistent (P x)] {xs : List α} {x : α} (hmem : x ∈ xs) :
    ([∗list] y ∈ xs, P y) ⊢ P x := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    iintro H
    icases BigSepL.bigSepL_cons.mp $$ H with ⟨#Hhd, #Htl⟩
    rcases List.mem_cons.mp hmem with rfl | htl
    · iexact Hhd
    · iapply ih htl $$ Htl

/-- Thread-ID-aware callback-enabled `extWaitAtE t` rule with caller resource `P t`
    in `cbRegistryTid N P`. Synchronous callbacks inherit thread ID `t`. -/
theorem wp_extWaitAt_cb (N : Namespace) (P : Nat → IProp GF) (t : Nat) :
    cbRegistryTid N P ∗ P t ∗
    (P t -∗ ∀ newLocs : List (Loc × Val × ShapeRel),
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗ Φ .unit) ⊢
      WP (extWaitAtE t) @ s ; ⊤ {{ Φ }} := by
  unfold cbRegistryTid
  iintro ⟨#Hreg, HP, HΦ⟩
  irevert HP HΦ
  iloeb as IH
  iintro HP HΦ
  iapply wp_lift_step (show toVal (extWaitAtE t) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HexpM⟩
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hreg with ⟨Hbody, HcloseReg⟩
  icases Hbody with ⟨%cbs, >HcbList, #Hspecs⟩
  ihave %HcbEq : ⌜σ₁.callbacks = cbs⌝ $$ [HcbA HcbList]
  · unfold cbListIs; iapply singleton_ghost_eq $$ [$HcbA $HcbList]
  imod HcloseReg $$ [HcbList] with _
  · iexists cbs
    isplitl [HcbList]
    · inext; iexact HcbList
    · iexact Hspecs
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose0
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.extWait_done_step⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : extWaitAtE t = lhs at Hstep
  cases Hstep with
  | extWait_done_step =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext; iintro _
    imod Hclose0 with _
    imodintro
    isplitl [HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm]
    · iapply stateInterp_intro hct hcons
      iframe HtrA HcbA Htid Hgh HrA HwA HexpA Hrm Hwm HexpM
    isplitl [HΦ HP]
    · iapply wp_value'
      iapply HΦ $$ HP %([] : List (Loc × Val × ShapeRel))
      iapply BigSepL.bigSepL_nil.mpr; itrivial
    · isimp; itrivial
  | @extWait_cb_step _ cb body cbArgs _ _ h' hcbMem hcbCt hcbSh hcbExp hrel =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    have hcbMem' : cb ∈ cbs := HcbEq ▸ hcbMem
    have hcbCt' : PionGS.ct (hlc := hlc) (GF := GF) cb.id = some body := hct ▸ hcbCt
    let newL := newExposedList σ₁.heap h'
    have hnd_new : (newL.map Prod.fst).Nodup := newExposedList_nodup σ₁.heap h'
    have hfresh_new : ∀ l v sh, (l, v, sh) ∈ newL →
        Iris.Std.get? ghMap l = none ∧ Iris.Std.get? expMap l = none := by
      intro l v sh hmem
      obtain ⟨hnone, _⟩ := (mem_newExposedList_iff σ₁.heap h' l v sh).mp hmem
      have hc := hcons l; rw [hnone] at hc
      exact ⟨hc.1, hc.2.1⟩
    have hcons' := hcons.ext_preserve hrel
    inext; iintro _
    imod Hclose0 with _
    imod ghost_alloc_new_exposed ghMap expMap newL hnd_new hfresh_new
      $$ [$Hgh $HexpA $HexpM] with ⟨Hgh', HexpA', #HexpM', Hnew1⟩
    imodintro
    isplitl [HtrA HcbA Htid Hgh' HrA HwA HexpA' Hrm Hwm]
    · iapply stateInterp_intro hct hcons'
      iframe HtrA HcbA Htid Hgh' HrA HwA HexpA' Hrm Hwm HexpM'
    isplitl [HP HΦ Hnew1 IH]
    · ihave #HcbSpec : cbSpecTid P cb $$ []
      · iapply bigSepL_extract_persistent (cbSpecTid P) hcbMem' $$ Hspecs
      ihave #HcbArgsExp : allExposed (Val.locsList cbArgs) $$ []
      · iapply allExposed_of_lookup (insertMany expMap (newL.map fun p => (p.1, p.2.2))) (Val.locsList cbArgs)
          (fun l hl => (hcons'.isExposed_iff l).mp (hcbExp l hl)) $$ HexpM'
      ihave #Horacle : exposedSubOracle (isExposedSub h') $$ []
      · iapply exposedMap_sub_oracle hcons'.isExposedWith_iff $$ HexpM'
      iapply wp_bind_expr
      iapply wp_wand $$ [HP]
      · iapply wp_stuck_mono (s₁ := .NotStuck) (s₂ := s) (by rintro ⟨h, _⟩; cases h)
        irevert HcbSpec; unfold cbSpecTid; iintro #HcbSpec
        icases HcbSpec with ⟨%body', %hbody', #HbodySpec⟩
        rw [hcbCt'] at hbody'; cases hbody'
        iapply HbodySpec $$ %t %cbArgs %(isExposedSub h') %hcbSh Horacle HcbArgsExp HP
      iintro %ret ⟨HP', HretPost⟩
      have hcr : ITree.vis (E := PionE) (.checkRet cb.retShape ret)
            (fun _ => ITree.vis (E := PionE) (.extWait t) (fun _ => ITree.ret Val.unit)) =
          (checkRetE cb.retShape ret).bind
            (fun _ => ITree.vis (E := PionE) (.extWait t) (fun _ => ITree.ret Val.unit)) := by
        unfold checkRetE; rw [itree_vis_bind]; congr 1; funext _; rw [itree_ret_bind]
      rw [hcr]
      iapply wp_bind_expr
      iapply wp_checkRet cb.retShape ret
      iframe HretPost
      inext
      iapply IH $$ HP'
      iintro HP'' %new2 Hnew2
      iapply HΦ $$ HP'' %(newL ++ new2)
      iapply BigSepL.bigSepL_append.mpr
      iframe Hnew1 Hnew2
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Main-thread convenience callback-aware `extWaitE` rule with `cbRegistry N P`. -/
theorem wp_extWait_cb (N : Namespace) (P : IProp GF) :
    cbRegistry N P ∗ P ∗
    (P -∗ ∀ newLocs : List (Loc × Val × ShapeRel),
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗ Φ .unit) ⊢
      WP extWaitE @ s ; ⊤ {{ Φ }} := by
  unfold extWaitE
  iintro ⟨#Hreg, HP, HΦ⟩
  iapply wp_extWaitAt_cb N (fun t => iprop(⌜t = 0⌝ ∗ P)) 0
  iframe Hreg
  isplitl [HP]
  · isplitr; · ipureintro; rfl
    iexact HP
  iintro ⟨_, HP'⟩ %newLocs Hnew
  iapply HΦ $$ HP' %newLocs Hnew

/-- Helper: extract pre-return locking/exposure facts from `LendReceiptItem`s so
    `ExtRetSatisfiable` can prove `NotStuck`. -/
private theorem lendReceipts_info
    {h : PionMapF Cell} {ghMap : PionMapF HeapSlot}
    {rmap : PionMapF (Loc × DFrac × HeapSlot)} {wmap : PionMapF HeapSlot}
    {expMap : PionMapF ShapeRel}
    (hcons : HeapConsistent h ghMap rmap wmap expMap)
    (specs : List LendSpec) (lrcpts : List LendReceiptItem)
    (hnd : (specs.map LendSpec.loc).Nodup)
    (hmatch : LendReceiptsMatch specs lrcpts) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
    (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
    (PionGS.exposedName (hlc := hlc) (GF := GF) ↪●MAP expMap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    ([∗list] r ∈ lrcpts, lendReceiptRes r) ⊢
      ⌜(∀ s ∈ specs, ∃ c : Cell, Iris.Std.get? h s.loc = some c ∧
        ((c.exposed = true ∧ s.loc ∉ (lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc) ∨
         (c.exposed = false ∧
           match s.mode with
           | .readOnly => ∃ n, c.lock = .reading n
           | .readWrite => c.lock = .writing))) ∧
       (∀ s r, (s, r) ∈ specs.zip lrcpts →
         match r with
         | .exposed _ _ => ∃ c : Cell, Iris.Std.get? h s.loc = some c ∧ c.exposed = true
         | _ => True)⌝ := by
  induction hmatch with
  | nil =>
    iintro _
    ipureintro; exact ⟨fun _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
  | @cons s r specs' rcpts' hsr hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrcpt_loc_eq : ∀ {ss rs}, LendReceiptsMatch ss rs →
        rs.map LendReceiptItem.loc = ss.map LendSpec.loc := by
      intro ss rs hm
      induction hm with
      | nil => rfl
      | @cons s0 r0 _ _ h0 _ ih0 =>
        simp only [List.map_cons]; congr 1
        cases r0 with
        | read _ _ _ _ => exact h0.1.symm
        | write _ _ _ => exact h0.1.symm
        | exposed _ _ => exact h0.symm
    iintro ⟨Hgh, HrA, HwA, HexpA, Hrm, Hwm, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
    ihave %Htl_ok : ⌜(∀ s' ∈ specs', ∃ c : Cell, Iris.Std.get? h s'.loc = some c ∧
        ((c.exposed = true ∧ s'.loc ∉ (rcpts'.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc) ∨
         (c.exposed = false ∧
           match s'.mode with
           | .readOnly => ∃ n, c.lock = .reading n
           | .readWrite => c.lock = .writing))) ∧
       (∀ s' r', (s', r') ∈ specs'.zip rcpts' →
         match r' with
         | .exposed _ _ => ∃ c : Cell, Iris.Std.get? h s'.loc = some c ∧ c.exposed = true
         | _ => True)⌝ $$ [Hgh HrA HwA HexpA Hrm Hwm Htl]
    · iapply ih hnd.2 $$ [$Hgh $HrA $HwA $HexpA $Hrm $Hwm $Htl]
    obtain ⟨Htl_lock, Htl_exp⟩ := Htl_ok
    cases r with
    | exposed l sh =>
      obtain rfl : s.loc = l := hsr
      isimp only [lendReceiptRes] at Hhd
      icases Hhd with #Hhd
      ihave %Hinfo : ⌜∃ c : Cell, Iris.Std.get? h s.loc = some c ∧ c.exposed = true ∧
          c.shape = sh ∧ ShapeRel.IsPreorder sh ∧ c.val.allLocs (isExposed h)⌝ $$ [HexpA]
      · iapply exposed_cell_info hcons; iframe HexpA Hhd
      obtain ⟨c0, hget0, hexp0, _, _, _⟩ := Hinfo
      ipureintro
      constructor
      · intro s' hs'
        simp only [List.filter_cons, LendReceiptItem.isUnexposed, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hs' with rfl | hmem_tl
        · refine ⟨c0, hget0, Or.inl ⟨hexp0, fun hm => ?_⟩⟩
          obtain ⟨r1, hr1, hloc1⟩ := List.mem_map.mp hm
          have hr1' : r1 ∈ rcpts' := (List.mem_filter.mp hr1).1
          have hmem_s : s'.loc ∈ specs'.map LendSpec.loc := by
            rw [← hrcpt_loc_eq hrest]
            exact List.mem_map.mpr ⟨r1, hr1', hloc1⟩
          exact hnd.1 hmem_s
        · exact Htl_lock s' hmem_tl
      · intro s' r' hmem
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | htl
        · exact ⟨c0, hget0, hexp0⟩
        · exact Htl_exp s' r' htl
    | read rid l dq v =>
      obtain ⟨rfl, hm⟩ := hsr
      isimp only [lendReceiptRes] at Hhd
      ihave %HgetR : ⌜Iris.Std.get? rmap rid = some (s.loc, dq, .unexposed v)⌝ $$ [HrA Hhd]
      · icases ghost_map_lookup $$ HrA Hhd with %hg; ipureintro; exact hg
      icases (BigSepM.bigSepM_delete HgetR).mp $$ Hrm with ⟨Hl, _⟩
      ihave %HgetGh : ⌜Iris.Std.get? ghMap s.loc = some (.unexposed v)⌝ $$ [Hgh Hl]
      · icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
      ipureintro
      constructor
      · intro s' hs'
        simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.map_cons,
          LendReceiptItem.loc, List.mem_cons, not_or]
        rcases List.mem_cons.mp hs' with rfl | hmem_tl
        · have hrc := readCount_delete_eq rmap rid s'.loc dq (.unexposed v) HgetR
          have hc := hcons s'.loc
          cases hg : Iris.Std.get? h s'.loc with
          | none => rw [hg] at hc; rw [hc.1] at HgetGh; cases HgetGh
          | some c =>
            rw [hg] at hc
            obtain ⟨gv, hgv, hexpPart, hlkPart⟩ := hc
            rw [hgv] at HgetGh; cases HgetGh
            cases he : c.exposed with
            | true => simp [he] at hexpPart
            | false =>
              rw [hm]; dsimp only
              cases hlk : c.lock with
              | idle => rw [hlk] at hlkPart; omega
              | writing => rw [hlk] at hlkPart; omega
              | reading n => exact ⟨c, rfl, Or.inr ⟨he, n, hlk⟩⟩
        · obtain ⟨c1, hc1, hcase1⟩ := Htl_lock s' hmem_tl
          refine ⟨c1, hc1, ?_⟩
          rcases hcase1 with ⟨he1, hnot1⟩ | h2
          · left
            have hne : s'.loc ≠ s.loc := fun heq => hnd.1 (List.mem_map.mpr ⟨s', hmem_tl, heq⟩)
            exact ⟨he1, hne, hnot1⟩
          · exact Or.inr h2
      · intro s' r' hmem
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | htl
        · trivial
        · exact Htl_exp s' r' htl
    | write l v0 sh =>
      obtain ⟨rfl, hm, _⟩ := hsr
      isimp only [lendReceiptRes] at Hhd
      ihave %HgetW : ⌜Iris.Std.get? wmap s.loc = some (.unexposed v0)⌝ $$ [HwA Hhd]
      · icases ghost_map_lookup $$ HwA Hhd with %hg; ipureintro; exact hg
      ipureintro
      constructor
      · intro s' hs'
        simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.map_cons,
          LendReceiptItem.loc, List.mem_cons, not_or]
        rcases List.mem_cons.mp hs' with rfl | hmem_tl
        · have hc := hcons s'.loc
          cases hg : Iris.Std.get? h s'.loc with
          | none => rw [hg] at hc; rw [hc.2.2.2] at HgetW; cases HgetW
          | some c =>
            rw [hg] at hc
            obtain ⟨gv, hgv, hexpPart, hlkPart⟩ := hc
            rw [hm]; dsimp only
            cases hlk : c.lock with
            | idle => rw [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
            | reading _ => rw [hlk] at hlkPart; rw [hlkPart.2] at HgetW; cases HgetW
            | writing =>
              rw [hlk] at hlkPart
              rw [hlkPart.2] at HgetW; cases HgetW
              cases he : c.exposed with
              | true => simp [he] at hexpPart
              | false => exact ⟨c, rfl, Or.inr ⟨he, hlk⟩⟩
        · obtain ⟨c1, hc1, hcase1⟩ := Htl_lock s' hmem_tl
          refine ⟨c1, hc1, ?_⟩
          rcases hcase1 with ⟨he1, hnot1⟩ | h2
          · left
            have hne : s'.loc ≠ s.loc := fun heq => hnd.1 (List.mem_map.mpr ⟨s', hmem_tl, heq⟩)
            exact ⟨he1, hne, hnot1⟩
          · exact Or.inr h2
      · intro s' r' hmem
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | htl
        · trivial
        · exact Htl_exp s' r' htl

/-- Helper: release all `LendReceiptItem`s against `h2` after `ExtRetHeapRel` and
    new-exposed allocation, returning updated `(ghMap', rmap', wmap')` and `lendPostResAt`
    for all unexposed receipts tied directly to `lendVals h2 specs`. -/
private theorem releaseLend_ghost
    (h1 h2 : PionMapF Cell) (expMap' : PionMapF ShapeRel)
    (hExpIff : ∀ l, isExposed h2 l ↔ ∃ sh, Iris.Std.get? expMap' l = some sh)
    (specs : List LendSpec) (lrcpts : List LendReceiptItem)
    (hnd : (specs.map LendSpec.loc).Nodup)
    (hmatch : LendReceiptsMatch specs lrcpts)
    (hrel_lend : ∀ s r, (s, r) ∈ specs.zip lrcpts →
      match r with
      | .exposed _ _ =>
        ∃ c1 c2 : Cell, Iris.Std.get? h1 s.loc = some c1 ∧ c1.exposed = true ∧
          Iris.Std.get? h2 s.loc = some c2 ∧ c2.exposed = true
      | _ =>
        ∃ c1 : Cell, Iris.Std.get? h1 s.loc = some c1 ∧ c1.exposed = false ∧
          match s.mode with
          | .readOnly =>
            (c1.lock = .reading 0 ∧ Iris.Std.get? h2 s.loc = some { c1 with lock := .idle }) ∨
            (∃ n, c1.lock = .reading (n + 1) ∧ Iris.Std.get? h2 s.loc = some { c1 with lock := .reading n })
          | .readWrite =>
            c1.lock = .writing ∧
            ∃ v2 : Val, s.shape v2 ∧ v2.allLocs (isExposed h2) ∧
              Iris.Std.get? h2 s.loc = some { c1 with val := v2, lock := .idle })
    (ghMap : PionMapF HeapSlot)
    (hgh_read : ∀ s ∈ specs, s.mode = .readOnly → ∀ c1,
      Iris.Std.get? h1 s.loc = some c1 → c1.exposed = false →
      Iris.Std.get? ghMap s.loc = some (.unexposed c1.val))
    (rmap : PionMapF (Loc × DFrac × HeapSlot)) (wmap : PionMapF HeapSlot) :
    (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap) ∗
    (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap) ∗
    (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap) ∗
    ([∗map] _k ↦ entry ∈ rmap, heapElem entry.1 entry.2.1 entry.2.2) ∗
    ([∗map] l' ↦ ov' ∈ wmap, heapElem l' (.own 1) ov') ∗
    ([∗map] l ↦ sh ∈ expMap', exposed l sh) ∗
    ([∗list] r ∈ lrcpts, lendReceiptRes r) ⊢
      |==> ∃ (ghMap' : PionMapF HeapSlot) (rmap' : PionMapF (Loc × DFrac × HeapSlot))
          (wmap' : PionMapF HeapSlot),
        ⌜(lendVals h2 specs).length = (lrcpts.filter LendReceiptItem.isUnexposed).length ∧
         (∀ (i : Nat) (l : Loc) (v' : Val),
            ((lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc)[i]? = some l →
            (lendVals h2 specs)[i]? = some v' →
            ∃ c2 : Cell, Iris.Std.get? h2 l = some c2 ∧ c2.exposed = false ∧ c2.val = v') ∧
         (∀ l, l ∉ specs.map LendSpec.loc →
            Iris.Std.get? ghMap' l = Iris.Std.get? ghMap l ∧
            readCount rmap' l = readCount rmap l ∧
            Iris.Std.get? wmap' l = Iris.Std.get? wmap l) ∧
         (∀ s ∈ specs, ∀ c1, Iris.Std.get? h1 s.loc = some c1 →
            if c1.exposed then
              Iris.Std.get? ghMap' s.loc = Iris.Std.get? ghMap s.loc ∧
              readCount rmap' s.loc = readCount rmap s.loc ∧
              Iris.Std.get? wmap' s.loc = Iris.Std.get? wmap s.loc
            else
              match s.mode with
              | .readOnly =>
                Iris.Std.get? ghMap' s.loc = Iris.Std.get? ghMap s.loc ∧
                readCount rmap s.loc = readCount rmap' s.loc + 1 ∧
                Iris.Std.get? wmap' s.loc = Iris.Std.get? wmap s.loc
              | .readWrite =>
                (∃ c2, Iris.Std.get? h2 s.loc = some c2 ∧ Iris.Std.get? ghMap' s.loc = some (.unexposed c2.val)) ∧
                readCount rmap' s.loc = readCount rmap s.loc ∧
                Iris.Std.get? wmap' s.loc = none)⌝ ∗
        (PionGS.heapName (hlc := hlc) (GF := GF) ↪●MAP ghMap') ∗
        (PionGS.readName (hlc := hlc) (GF := GF) ↪●MAP rmap') ∗
        (PionGS.writeName (hlc := hlc) (GF := GF) ↪●MAP wmap') ∗
        ([∗map] _k ↦ entry ∈ rmap', heapElem entry.1 entry.2.1 entry.2.2) ∗
        ([∗map] l' ↦ ov' ∈ wmap', heapElem l' (.own 1) ov') ∗
        ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip (lendVals h2 specs),
          lendPostResAt p.1 p.2) := by
  induction hmatch generalizing ghMap rmap wmap with
  | nil =>
    iintro ⟨Hgh, HrA, HwA, Hrm, Hwm, _, _⟩
    imodintro
    iexists ghMap, rmap, wmap
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ _ _ h => (by cases h), fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ hm => (by cases hm)⟩
    iframe Hgh HrA HwA Hrm Hwm
    simp only [lendVals, List.filterMap_nil, List.filter_nil, List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | @cons s r specs' rcpts' hsr hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrel_tl : ∀ s' r', (s', r') ∈ specs'.zip rcpts' →
        match r' with
        | .exposed _ _ =>
          ∃ c1 c2 : Cell, Iris.Std.get? h1 s'.loc = some c1 ∧ c1.exposed = true ∧
            Iris.Std.get? h2 s'.loc = some c2 ∧ c2.exposed = true
        | _ =>
          ∃ c1 : Cell, Iris.Std.get? h1 s'.loc = some c1 ∧ c1.exposed = false ∧
            match s'.mode with
            | .readOnly =>
              (c1.lock = .reading 0 ∧ Iris.Std.get? h2 s'.loc = some { c1 with lock := .idle }) ∨
              (∃ n, c1.lock = .reading (n + 1) ∧ Iris.Std.get? h2 s'.loc = some { c1 with lock := .reading n })
            | .readWrite =>
              c1.lock = .writing ∧
              ∃ v2 : Val, s'.shape v2 ∧ v2.allLocs (isExposed h2) ∧
                Iris.Std.get? h2 s'.loc = some { c1 with val := v2, lock := .idle } :=
      fun s' r' hmem => hrel_lend s' r' (List.mem_cons_of_mem (s, r) hmem)
    iintro ⟨Hgh, HrA, HwA, Hrm, Hwm, #HexpM', Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
    cases r with
    | exposed l sh =>
      obtain rfl : s.loc = l := hsr
      obtain ⟨c1, c2, hc1, hexp1, hc2, hexp2⟩ := hrel_lend s (.exposed s.loc sh) (List.mem_cons_self ..)
      imod ih hnd.2 hrel_tl ghMap
        (fun s' hs' hm' c' hc' hun' => hgh_read s' (List.mem_cons_of_mem s hs') hm' c' hc' hun')
        rmap wmap
        $$ [$Hgh $HrA $HwA $Hrm $Hwm $HexpM' $Htl]
        with ⟨%ghMap', %rmap', %wmap', %⟨hlen', hidx', hout, hin⟩, Hgh', HrA', HwA', Hrm', Hwm', Htl_post⟩
      imodintro
      iexists ghMap', rmap', wmap'
      isplitr
      · ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.filter_cons, LendReceiptItem.isUnexposed, Bool.false_eq_true, ↓reduceIte]
          rw [lendVals_cons_exposed hc2 hexp2]; exact hlen'
        · intro i l' v' hi hv
          simp only [List.filter_cons, LendReceiptItem.isUnexposed, Bool.false_eq_true, ↓reduceIte] at hi
          rw [lendVals_cons_exposed hc2 hexp2] at hv
          exact hidx' i l' v' hi hv
        · intro l' hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          exact hout l' hnot.2
        · intro s' hs' c0 hc0
          rcases List.mem_cons.mp hs' with rfl | hmem_tl
          · rw [hc1] at hc0; cases hc0
            simp only [hexp1, ↓reduceIte]
            exact hout s'.loc hnd.1
          · exact hin s' hmem_tl c0 hc0
      iframe Hgh' HrA' HwA' Hrm' Hwm'
      simp only [List.filter_cons, LendReceiptItem.isUnexposed, Bool.false_eq_true, ↓reduceIte]
      rw [lendVals_cons_exposed hc2 hexp2]
      iexact Htl_post
    | read rid l dq v =>
      obtain ⟨rfl, hm⟩ := hsr
      isimp only [lendReceiptRes] at Hhd
      ihave %HgetR : ⌜Iris.Std.get? rmap rid = some (s.loc, dq, .unexposed v)⌝ $$ [HrA Hhd]
      · icases ghost_map_lookup $$ HrA Hhd with %hg; ipureintro; exact hg
      icases (BigSepM.bigSepM_delete HgetR).mp $$ Hrm with ⟨Hl, Hrm1⟩
      ihave %HgetGh : ⌜Iris.Std.get? ghMap s.loc = some (.unexposed v)⌝ $$ [Hgh Hl]
      · icases ghost_map_lookup $$ Hgh Hl with %hg; ipureintro; exact hg
      obtain ⟨c1, hc1, hexp1, hres⟩ := hrel_lend s (.read rid s.loc dq v) (List.mem_cons_self ..)
      have hc1_gh := hgh_read s (List.mem_cons_self ..) hm c1 hc1 hexp1
      rw [HgetGh] at hc1_gh
      have hv_eq : v = c1.val := HeapSlot.unexposed.inj (Option.some.inj hc1_gh)
      have ⟨c2, hc2, hexp2, hval2⟩ : ∃ c2, Iris.Std.get? h2 s.loc = some c2 ∧ c2.exposed = false ∧ c2.val = v := by
        rw [hm] at hres; dsimp only at hres
        rcases hres with ⟨_, hg2⟩ | ⟨_, _, hg2⟩
        · exact ⟨{ c1 with lock := .idle }, hg2, hexp1, hv_eq.symm⟩
        · exact ⟨{ c1 with lock := .reading _ }, hg2, hexp1, hv_eq.symm⟩
      imod ghost_map_delete $$ HrA Hhd with HrA1
      imod ih hnd.2 hrel_tl ghMap
        (fun s' hs' hm' c' hc' hun' => hgh_read s' (List.mem_cons_of_mem s hs') hm' c' hc' hun')
        (Iris.Std.delete rmap rid) wmap
        $$ [$Hgh $HrA1 $HwA $Hrm1 $Hwm $HexpM' $Htl]
        with ⟨%ghMap', %rmap', %wmap', %⟨hlen', hidx', hout, hin⟩, Hgh', HrA', HwA', Hrm', Hwm', Htl_post⟩
      imodintro
      iexists ghMap', rmap', wmap'
      isplitr
      · ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.length_cons]
          rw [lendVals_cons_unexposed hc2 hexp2, List.length_cons, hlen']
        · intro i l' v' hi hv
          simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.map_cons,
            LendReceiptItem.loc] at hi
          rw [lendVals_cons_unexposed hc2 hexp2] at hv
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hv
            subst hi; subst hv
            exact ⟨c2, hc2, hexp2, rfl⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hi hv
            exact hidx' j l' v' hi hv
        · intro l' hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          obtain ⟨h1', h2', h3'⟩ := hout l' hnot.2
          exact ⟨h1', h2'.trans (readCount_delete_ne rmap rid s.loc l' (Ne.symm hnot.1) dq (.unexposed v) HgetR).symm, h3'⟩
        · intro s' hs' c0 hc0
          rcases List.mem_cons.mp hs' with rfl | hmem_tl
          · rw [hc1] at hc0; cases hc0
            simp only [hexp1, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨h1', h2', h3'⟩ := hout s'.loc hnd.1
            rw [hm]; dsimp only
            exact ⟨h1', (readCount_delete_eq rmap rid s'.loc dq (.unexposed v) HgetR).trans (by omega), h3'⟩
          · have hne : s.loc ≠ s'.loc := fun heq =>
              hnd.1 (List.mem_map.mpr ⟨s', hmem_tl, heq.symm⟩)
            have h := hin s' hmem_tl c0 hc0
            cases he0 : c0.exposed with
            | true =>
              simp only [he0, ↓reduceIte] at h ⊢
              exact ⟨h.1, h.2.1.trans (readCount_delete_ne rmap rid s.loc s'.loc hne dq (.unexposed v) HgetR).symm, h.2.2⟩
            | false =>
              simp only [he0, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hm' : s'.mode with
              | readOnly =>
                rw [hm'] at h; dsimp only at h ⊢
                exact ⟨h.1, (readCount_delete_ne rmap rid s.loc s'.loc hne dq (.unexposed v) HgetR).trans h.2.1, h.2.2⟩
              | readWrite =>
                rw [hm'] at h; dsimp only at h ⊢
                exact ⟨h.1, h.2.1.trans (readCount_delete_ne rmap rid s.loc s'.loc hne dq (.unexposed v) HgetR).symm, h.2.2⟩
      iframe Hgh' HrA' HwA' Hrm' Hwm'
      simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte]
      rw [lendVals_cons_unexposed hc2 hexp2, hval2]
      simp only [List.zip_cons_cons]
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hl]
      · unfold lendPostResAt pointsTo
        isplitr; · ipureintro; rfl
        iexact Hl
      · iexact Htl_post
    | write l v0 sh =>
      obtain ⟨rfl, hm, hsh_eq⟩ := hsr
      subst hsh_eq
      isimp only [lendReceiptRes] at Hhd
      ihave %HgetW : ⌜Iris.Std.get? wmap s.loc = some (.unexposed v0)⌝ $$ [HwA Hhd]
      · icases ghost_map_lookup $$ HwA Hhd with %hg; ipureintro; exact hg
      icases (BigSepM.bigSepM_delete HgetW).mp $$ Hwm with ⟨Hl, Hwm1⟩
      imod ghost_map_delete $$ HwA Hhd with HwA1
      obtain ⟨c1, hc1, hexp1, hres⟩ := hrel_lend s (.write s.loc v0 s.shape) (List.mem_cons_self ..)
      rw [hm] at hres; dsimp only at hres
      obtain ⟨_, v2, hsh2, hlocs2, hg2⟩ := hres
      imod ghost_map_update (HeapSlot.unexposed v2) $$ Hgh Hl with ⟨Hgh1, Hl'⟩
      have hgh_read_tl : ∀ s' ∈ specs', s'.mode = .readOnly → ∀ c',
          Iris.Std.get? h1 s'.loc = some c' → c'.exposed = false →
          Iris.Std.get? (Iris.Std.insert ghMap s.loc (.unexposed v2)) s'.loc = some (.unexposed c'.val) := by
        intro s' hs' hm' c' hc' hun'
        have hne : s.loc ≠ s'.loc := fun heq => hnd.1 (List.mem_map.mpr ⟨s', hs', heq.symm⟩)
        rw [LawfulPartialMap.get?_insert_ne hne]
        exact hgh_read s' (List.mem_cons_of_mem s hs') hm' c' hc' hun'
      imod ih hnd.2 hrel_tl (Iris.Std.insert ghMap s.loc (.unexposed v2)) hgh_read_tl
        rmap (Iris.Std.delete wmap s.loc)
        $$ [$Hgh1 $HrA $HwA1 $Hrm $Hwm1 $HexpM' $Htl]
        with ⟨%ghMap', %rmap', %wmap', %⟨hlen', hidx', hout, hin⟩, Hgh', HrA', HwA', Hrm', Hwm', Htl_post⟩
      imodintro
      iexists ghMap', rmap', wmap'
      isplitr
      · ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.length_cons]
          rw [lendVals_cons_unexposed hg2 hexp1, List.length_cons, hlen']
        · intro i l' v' hi hv
          simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte, List.map_cons,
            LendReceiptItem.loc] at hi
          rw [lendVals_cons_unexposed hg2 hexp1] at hv
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hv
            subst hi; subst hv
            exact ⟨{ c1 with val := v2, lock := .idle }, hg2, hexp1, rfl⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hi hv
            exact hidx' j l' v' hi hv
        · intro l' hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          obtain ⟨h1', h2', h3'⟩ := hout l' hnot.2
          rw [LawfulPartialMap.get?_insert_ne (Ne.symm hnot.1)] at h1'
          rw [LawfulPartialMap.get?_delete_ne (Ne.symm hnot.1)] at h3'
          exact ⟨h1', h2', h3'⟩
        · intro s' hs' c0 hc0
          rcases List.mem_cons.mp hs' with rfl | hmem_tl
          · rw [hc1] at hc0; cases hc0
            simp only [hexp1, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨h1', h2', h3'⟩ := hout s'.loc hnd.1
            rw [LawfulPartialMap.get?_insert_eq rfl] at h1'
            rw [LawfulPartialMap.get?_delete_eq rfl] at h3'
            rw [hm]; dsimp only
            exact ⟨⟨{ c1 with val := v2, lock := .idle }, hg2, h1'⟩, h2', h3'⟩
          · have hne : s.loc ≠ s'.loc := fun heq =>
              hnd.1 (List.mem_map.mpr ⟨s', hmem_tl, heq.symm⟩)
            have h := hin s' hmem_tl c0 hc0
            cases he0 : c0.exposed with
            | true =>
              simp only [he0, ↓reduceIte] at h ⊢
              rw [LawfulPartialMap.get?_insert_ne hne] at h
              rw [LawfulPartialMap.get?_delete_ne hne] at h
              exact h
            | false =>
              simp only [he0, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hm' : s'.mode with
              | readOnly =>
                rw [hm'] at h; dsimp only at h ⊢
                rw [LawfulPartialMap.get?_insert_ne hne] at h
                rw [LawfulPartialMap.get?_delete_ne hne] at h
                exact h
              | readWrite =>
                rw [hm'] at h; dsimp only at h ⊢
                exact h
      iframe Hgh' HrA' HwA' Hrm' Hwm'
      simp only [List.filter_cons, LendReceiptItem.isUnexposed, ↓reduceIte]
      rw [lendVals_cons_unexposed hg2 hexp1]
      simp only [List.zip_cons_cons]
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hl']
      · unfold lendPostResAt
        isplitr; · ipureintro; exact hsh2
        isplitr
        · iapply allExposed_of_lookup expMap' v2.locs
            (fun x hx => (hExpIff x).mp (hlocs2 x hx)) $$ HexpM'
        · unfold pointsTo; iexact Hl'
      · iexact Htl_post

/-- Atomic `extRet` rule (TWP): releases unexposed lent cells tied to `lentOut` in
    `TraceEvent.ret cid ret lentOut`, lets already-exposed cells (including any
    passed in `specs`) evolve by their own relational shape, allocates
    `exposed ∗ exAcc 1 v` for newly exposed C objects, and updates `traceIs`. -/
theorem twp_extRet (cid : CallId) (specs : List LendSpec) (lrcpts : List LendReceiptItem)
    (retOk : ExpRel → Val → Prop) (t : Trace)
    (hnd : (specs.map LendSpec.loc).Nodup)
    (hmatch : LendReceiptsMatch specs lrcpts)
    (hsat : ExtRetSatisfiable specs retOk
      (fun l => l ∈ (lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc)) :
    let unexpRcpts := lrcpts.filter LendReceiptItem.isUnexposed
    let unexpLocs := unexpRcpts.map LendReceiptItem.loc
    traceIs t ∗ ([∗list] r ∈ lrcpts, lendReceiptRes r) ∗
    (∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel) (newLocs : List (Loc × Val × ShapeRel)),
      ⌜lentOut.length = unexpRcpts.length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle specs unexpLocs lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ specs.map LendSpec.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ unexpRcpts.zip lentOut, lendPostResAt p.1 p.2) -∗
      traceIs (t ++ [.ret cid ret lentOut]) -∗
      Φ ret) ⊢
      WP (extRetE cid specs retOk) @ s ; E [{ Φ }] := by
  let unexpRcpts := lrcpts.filter LendReceiptItem.isUnexposed
  let unexpLocs := unexpRcpts.map LendReceiptItem.loc
  iintro ⟨Htrace, Hlrcpts, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (extRetE cid specs retOk) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct, HtrA, HcbA, Htid, %ghMap, %rmap, %wmap, %expMap, %hcons,
    Hgh, HrA, HwA, HexpA, Hrm, Hwm, #HexpM⟩ !>
  ihave %HtrEq : ⌜σ₁.trace = t⌝ $$ [HtrA Htrace]
  · unfold traceIs; iapply singleton_ghost_eq $$ [$HtrA $Htrace]
  ihave %HlendsInfo : ⌜(∀ s ∈ specs, ∃ c : Cell, Iris.Std.get? σ₁.heap s.loc = some c ∧
      ((c.exposed = true ∧ s.loc ∉ unexpLocs) ∨
       (c.exposed = false ∧
         match s.mode with
         | .readOnly => ∃ n, c.lock = .reading n
         | .readWrite => c.lock = .writing))) ∧
      (∀ s r, (s, r) ∈ specs.zip lrcpts →
        match r with
        | .exposed _ _ => ∃ c : Cell, Iris.Std.get? σ₁.heap s.loc = some c ∧ c.exposed = true
        | _ => True)⌝ $$ [Hgh HrA HwA HexpA Hrm Hwm Hlrcpts]
  · iapply lendReceipts_info hcons specs lrcpts hnd hmatch
    iframe Hgh HrA HwA HexpA Hrm Hwm Hlrcpts
  obtain ⟨HlendsLock, HlendsExp⟩ := HlendsInfo
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      obtain ⟨h', ret0, hrel0, hretOk0, hretExp0⟩ := hsat σ₁.heap hcons.wellExposed HlendsLock
      exact ⟨_, _, [], PionPrimStep.extRet_step hnd hrel0 hretOk0 hretExp0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : extRetE cid specs retOk = lhs at Hstep
  cases Hstep with
  | @extRet_step _ _ _ ret _ _ h' _ hrel hretOk hretExp =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    let newL := newExposedList σ₁.heap h'
    have hnd_new : (newL.map Prod.fst).Nodup := newExposedList_nodup σ₁.heap h'
    have hfst_gh : ((newL.map fun p => (p.1, HeapSlot.exposed p.2.1)).map Prod.fst) = newL.map Prod.fst := by
      simp [List.map_map]
    have hnd_gh : ((newL.map fun p => (p.1, HeapSlot.exposed p.2.1)).map Prod.fst).Nodup := hfst_gh ▸ hnd_new
    have hfst_exp : ((newL.map fun p => (p.1, p.2.2)).map Prod.fst) = newL.map Prod.fst := by
      simp [List.map_map]
    have hnd_exp : ((newL.map fun p => (p.1, p.2.2)).map Prod.fst).Nodup := hfst_exp ▸ hnd_new
    have hfresh_new : ∀ l v sh, (l, v, sh) ∈ newL →
        Iris.Std.get? ghMap l = none ∧ Iris.Std.get? expMap l = none := by
      intro l v sh hmem
      obtain ⟨hnone, _⟩ := (mem_newExposedList_iff σ₁.heap h' l v sh).mp hmem
      have hc := hcons l; rw [hnone] at hc
      exact ⟨hc.1, hc.2.1⟩
    let expMap' := insertMany expMap (newL.map fun p => (p.1, p.2.2))
    let ghMap1 := insertMany ghMap (newL.map fun p => (p.1, HeapSlot.exposed p.2.1))
    have hExpWithIff : ∀ l sh, isExposedWith h' l sh ↔ Iris.Std.get? expMap' l = some sh := by
      intro l sh
      have hr := hrel l
      cases hg1 : Iris.Std.get? σ₁.heap l with
      | none =>
        rw [hg1] at hr
        rcases hr.2 with hg2 | ⟨c2, hg2, hexp2, _, _, _⟩
        · have hnot_new : l ∉ newL.map Prod.fst := by
            intro hm; obtain ⟨_, c2, hc2⟩ := (mem_newExposedList_fst_iff σ₁.heap h' l).mp hm
            rw [hg2] at hc2; cases hc2
          have hexp_none : Iris.Std.get? expMap' l = none := by
            rw [get?_insertMany_not_mem expMap _ l (hfst_exp ▸ hnot_new)]
            have hc := hcons l; rw [hg1] at hc; exact hc.2.1
          constructor
          · rintro ⟨c', hc', _, _⟩; rw [hg2] at hc'; cases hc'
          · intro h; rw [hexp_none] at h; cases h
        · have hmem_new : (l, c2.val, c2.shape) ∈ newL :=
            (mem_newExposedList_iff σ₁.heap h' l c2.val c2.shape).mpr ⟨hg1, c2, hg2, rfl, rfl⟩
          have hmem_exp : (l, c2.shape) ∈ newL.map fun p => (p.1, p.2.2) :=
            List.mem_map.mpr ⟨(l, c2.val, c2.shape), hmem_new, rfl⟩
          have hget_exp : Iris.Std.get? expMap' l = some c2.shape :=
            get?_insertMany_mem expMap _ hnd_exp hmem_exp
          constructor
          · rintro ⟨c', hc', _, rfl⟩; rw [hg2] at hc'; cases hc'; exact hget_exp
          · intro h; rw [hget_exp] at h; cases h; exact ⟨c2, hg2, hexp2, rfl⟩
      | some c1 =>
        rw [hg1] at hr
        have hnot_new : l ∉ newL.map Prod.fst := by
          intro hm; obtain ⟨hnone, _⟩ := (mem_newExposedList_fst_iff σ₁.heap h' l).mp hm
          rw [hg1] at hnone; cases hnone
        have hget_exp : Iris.Std.get? expMap' l = Iris.Std.get? expMap l :=
          get?_insertMany_not_mem expMap _ l (hfst_exp ▸ hnot_new)
        rw [hget_exp]
        have hc := hcons l; rw [hg1] at hc
        obtain ⟨_, _, hexpPart, _⟩ := hc
        cases hexp1 : c1.exposed with
        | true =>
          simp only [hexp1, ↓reduceIte] at hr hexpPart
          obtain ⟨v2, _, _, hg2⟩ := hr
          constructor
          · rintro ⟨c', hc', _, rfl⟩; rw [hg2] at hc'; cases hc'; exact hexpPart.2.1
          · intro h; rw [hexpPart.2.1] at h; cases h
            exact ⟨{ c1 with val := v2, exposed := true }, hg2, rfl, rfl⟩
        | false =>
          simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hr hexpPart
          constructor
          · rintro ⟨c', hc', he', _⟩
            by_cases hmem : l ∈ specs.map LendSpec.loc
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
              have hres := hr.1 s hs rfl
              cases hm : s.mode with
              | readOnly =>
                rw [hm] at hres
                rcases hres with ⟨_, hg2⟩ | ⟨_, _, hg2⟩ <;>
                  (rw [hg2] at hc'; cases hc'; dsimp at he'; cases he')
              | readWrite =>
                rw [hm] at hres
                obtain ⟨_, _, _, _, hg2⟩ := hres
                rw [hg2] at hc'; cases hc'; dsimp at he'; cases he'
            · rw [hr.2 hmem] at hc'; cases hc'; rw [hexp1] at he'; cases he'
          · intro h; rw [hexpPart.2] at h; cases h
    have hExpIff : ∀ l, isExposed h' l ↔ ∃ sh, Iris.Std.get? expMap' l = some sh := fun l =>
      ⟨fun ⟨c, hc, he⟩ => ⟨c.shape, (hExpWithIff l c.shape).mp ⟨c, hc, he, rfl⟩⟩,
       fun ⟨sh, hsh⟩ => isExposed_of_isExposedWith ((hExpWithIff l sh).mpr hsh)⟩
    have hgh_read : ∀ s ∈ specs, s.mode = .readOnly → ∀ c1,
        Iris.Std.get? σ₁.heap s.loc = some c1 → c1.exposed = false →
        Iris.Std.get? ghMap1 s.loc = some (.unexposed c1.val) := by
      intro s hs _ c1 hc1 hexp1
      have hnot_new : s.loc ∉ newL.map Prod.fst := by
        intro hm; obtain ⟨hnone, _⟩ := (mem_newExposedList_fst_iff σ₁.heap h' s.loc).mp hm
        rw [hc1] at hnone; cases hnone
      rw [get?_insertMany_not_mem ghMap _ s.loc (hfst_gh ▸ hnot_new)]
      have hc := hcons s.loc; rw [hc1] at hc
      obtain ⟨gv, hgv, hexpPart, _⟩ := hc
      simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hexpPart
      rw [hexpPart.1] at hgv; exact hgv
    -- Build `hrel_lend` for `releaseLend_ghost` from `HlendsLock` + `hrel`:
    have hmem_zip_loc : ∀ {ss rs}, LendReceiptsMatch ss rs → ∀ {s r}, (s, r) ∈ ss.zip rs →
        s ∈ ss ∧ r ∈ rs ∧ r.loc = s.loc := by
      intro ss rs hm
      induction hm with
      | nil => intro _ _ h; cases h
      | @cons s0 r0 ss' rs' h0 _ ih0 =>
        intro s1 r1 hmem
        rcases List.mem_cons.mp hmem with heq | htl
        · cases heq
          refine ⟨List.mem_cons_self .., List.mem_cons_self .., ?_⟩
          cases r0 with
          | read _ _ _ _ => exact h0.1.symm
          | write _ _ _ => exact h0.1.symm
          | exposed _ _ => exact h0.symm
        · obtain ⟨h1, h2, h3⟩ := ih0 htl
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩
    have hrel_lend : ∀ s r, (s, r) ∈ specs.zip lrcpts →
        match r with
        | .exposed _ _ =>
          ∃ c1 c2 : Cell, Iris.Std.get? σ₁.heap s.loc = some c1 ∧ c1.exposed = true ∧
            Iris.Std.get? h' s.loc = some c2 ∧ c2.exposed = true
        | _ =>
          ∃ c1 : Cell, Iris.Std.get? σ₁.heap s.loc = some c1 ∧ c1.exposed = false ∧
            match s.mode with
            | .readOnly =>
              (c1.lock = .reading 0 ∧ Iris.Std.get? h' s.loc = some { c1 with lock := .idle }) ∨
              (∃ n, c1.lock = .reading (n + 1) ∧ Iris.Std.get? h' s.loc = some { c1 with lock := .reading n })
            | .readWrite =>
              c1.lock = .writing ∧
              ∃ v2 : Val, s.shape v2 ∧ v2.allLocs (isExposed h') ∧
                Iris.Std.get? h' s.loc = some { c1 with val := v2, lock := .idle } := by
      intro s r hmem
      obtain ⟨hs, hr_mem, hrloc⟩ := hmem_zip_loc hmatch hmem
      obtain ⟨c1, hc1, hcase1⟩ := HlendsLock s hs
      have hr := hrel s.loc; rw [hc1] at hr
      cases r with
      | exposed l0 sh0 =>
        obtain ⟨c1', hc1', hexp1'⟩ := HlendsExp s (.exposed l0 sh0) hmem
        rw [hc1] at hc1'; cases hc1'
        simp only [hexp1', ↓reduceIte] at hr
        obtain ⟨v2, _, _, hg2⟩ := hr
        exact ⟨c1, { c1 with val := v2, exposed := true }, hc1, hexp1', hg2, rfl⟩
      | read rid l0 dq0 v0 =>
        have hmem_unexp : s.loc ∈ unexpLocs := by
          rw [← hrloc]
          exact List.mem_map.mpr ⟨.read rid l0 dq0 v0, List.mem_filter.mpr ⟨hr_mem, rfl⟩, rfl⟩
        rcases hcase1 with ⟨_, hnotu⟩ | ⟨hexp1, _⟩
        · exact (hnotu hmem_unexp).elim
        · simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hr
          refine ⟨c1, hc1, hexp1, ?_⟩
          have hr1 := hr.1 s hs rfl
          cases hm : s.mode <;> (rw [hm] at hr1; simpa [hexp1] using hr1)
      | write l0 v0 sh0 =>
        have hmem_unexp : s.loc ∈ unexpLocs := by
          rw [← hrloc]
          exact List.mem_map.mpr ⟨.write l0 v0 sh0, List.mem_filter.mpr ⟨hr_mem, rfl⟩, rfl⟩
        rcases hcase1 with ⟨_, hnotu⟩ | ⟨hexp1, _⟩
        · exact (hnotu hmem_unexp).elim
        · simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hr
          refine ⟨c1, hc1, hexp1, ?_⟩
          have hr1 := hr.1 s hs rfl
          cases hm : s.mode <;> (rw [hm] at hr1; simpa [hexp1] using hr1)
    imod ghost_alloc_new_exposed ghMap expMap newL hnd_new hfresh_new
      $$ [$Hgh $HexpA $HexpM] with ⟨Hgh1, HexpA', #HexpM', HnewAcc⟩
    imod releaseLend_ghost σ₁.heap h' expMap' hExpIff specs lrcpts hnd hmatch hrel_lend
      ghMap1 hgh_read rmap wmap
      $$ [$Hgh1 $HrA $HwA $Hrm $Hwm $HexpM' $Hlrcpts]
      with ⟨%ghMap', %rmap', %wmap', %⟨hlen_out, hidx_out, hout, hin⟩,
            Hgh', HrA', HwA', Hrm', Hwm', HlendPost⟩
    unfold traceIs
    let lentOut := lendVals h' specs
    imod ghost_map_update (t ++ [.ret cid ret lentOut]) $$ HtrA Htrace with ⟨HtrA', Htrace'⟩
    have hcons' : HeapConsistent h' ghMap' rmap' wmap' expMap' := by
      intro l
      have hr := hrel l
      have hc := hcons l
      cases hg1 : Iris.Std.get? σ₁.heap l with
      | none =>
        rw [hg1] at hc hr
        obtain ⟨hgh_o, hrc_o, hw_o⟩ := hout l hr.1
        rcases hr.2 with hg2 | ⟨c2, hg2, hexp2, hlk2, hpre2, hlocs2⟩
        · have hnot_new : l ∉ newL.map Prod.fst := by
            intro hm; obtain ⟨_, c2, hc2⟩ := (mem_newExposedList_fst_iff σ₁.heap h' l).mp hm
            rw [hg2] at hc2; cases hc2
          rw [hg2, hgh_o, get?_insertMany_not_mem ghMap _ l (hfst_gh ▸ hnot_new),
              get?_insertMany_not_mem expMap _ l (hfst_exp ▸ hnot_new), hrc_o, hw_o]
          exact hc
        · have hmem_new : (l, c2.val, c2.shape) ∈ newL :=
            (mem_newExposedList_iff σ₁.heap h' l c2.val c2.shape).mpr ⟨hg1, c2, hg2, rfl, rfl⟩
          have hmem_gh : (l, HeapSlot.exposed c2.val) ∈ newL.map fun p => (p.1, HeapSlot.exposed p.2.1) :=
            List.mem_map.mpr ⟨(l, c2.val, c2.shape), hmem_new, rfl⟩
          have hmem_exp : (l, c2.shape) ∈ newL.map fun p => (p.1, p.2.2) :=
            List.mem_map.mpr ⟨(l, c2.val, c2.shape), hmem_new, rfl⟩
          rw [hg2, hgh_o, get?_insertMany_mem ghMap _ hnd_gh hmem_gh,
              get?_insertMany_mem expMap _ hnd_exp hmem_exp, hrc_o, hw_o]
          refine ⟨.exposed c2.val, rfl, ?_, ?_⟩
          · simp only [hexp2, ↓reduceIte]
            exact ⟨⟨c2.val, rfl, hpre2.1 c2.val⟩, trivial, hpre2, hlocs2⟩
          · simp only [hlk2]; exact ⟨hc.2.2.1, hc.2.2.2⟩
      | some c1 =>
        rw [hg1] at hc hr
        obtain ⟨gv1, hgv1, hexpPart1, hlkPart1⟩ := hc
        have hnot_new : l ∉ newL.map Prod.fst := by
          intro hm; obtain ⟨hnone, _⟩ := (mem_newExposedList_fst_iff σ₁.heap h' l).mp hm
          rw [hg1] at hnone; cases hnone
        have hexp_eq : Iris.Std.get? expMap' l = Iris.Std.get? expMap l :=
          get?_insertMany_not_mem expMap _ l (hfst_exp ▸ hnot_new)
        have hgh1_eq : Iris.Std.get? ghMap1 l = Iris.Std.get? ghMap l :=
          get?_insertMany_not_mem ghMap _ l (hfst_gh ▸ hnot_new)
        cases hexp1 : c1.exposed with
        | true =>
          simp only [hexp1, ↓reduceIte] at hexpPart1 hr
          obtain ⟨⟨v0, rfl, hsh0⟩, hexp_c, hpre_c, _⟩ := hexpPart1
          obtain ⟨v2, hstep, hlocs2, hg2⟩ := hr
          have ⟨hgh_eq, hrc_eq, hw_eq⟩ :
              Iris.Std.get? ghMap' l = Iris.Std.get? ghMap1 l ∧
              readCount rmap' l = readCount rmap l ∧
              Iris.Std.get? wmap' l = Iris.Std.get? wmap l := by
            by_cases hmem : l ∈ specs.map LendSpec.loc
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
              have h := hin s hs c1 hg1
              simp only [hexp1, ↓reduceIte] at h; exact h
            · exact hout l hmem
          rw [hg2, hgh_eq, hgh1_eq, hexp_eq, hrc_eq, hw_eq]
          refine ⟨.exposed v0, hgv1, ?_, hlkPart1⟩
          simp only [↓reduceIte]
          exact ⟨⟨v0, rfl, hpre_c.2 v0 c1.val v2 hsh0 hstep⟩, hexp_c, hpre_c, hlocs2⟩
        | false =>
          simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hexpPart1 hr
          by_cases hmem : l ∈ specs.map LendSpec.loc
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
            have hin_s := hin s hs c1 hg1
            simp only [hexp1, Bool.false_eq_true, ↓reduceIte] at hin_s
            have hres := hr.1 s hs rfl
            cases hm : s.mode with
            | readOnly =>
              rw [hm] at hres hin_s; dsimp only at hres hin_s
              have hgh_eq : Iris.Std.get? ghMap' s.loc = some (.unexposed c1.val) := by
                rw [hin_s.1, hgh1_eq, hgv1, hexpPart1.1]
              rcases hres with ⟨hlk1, hg2⟩ | ⟨n, hlk1, hg2⟩
              · rw [hg2, hgh_eq, hexp_eq]
                rw [hlk1] at hlkPart1
                refine ⟨.unexposed c1.val, rfl, ?_, by omega, hin_s.2.2.trans hlkPart1.2⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, hexpPart1.2⟩
              · rw [hg2, hgh_eq, hexp_eq]
                rw [hlk1] at hlkPart1
                refine ⟨.unexposed c1.val, rfl, ?_, by omega, hin_s.2.2.trans hlkPart1.2⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, hexpPart1.2⟩
            | readWrite =>
              rw [hm] at hres hin_s; dsimp only at hres hin_s
              obtain ⟨hlk1, v2, _, _, hg2⟩ := hres
              obtain ⟨c2, hg2', hgh2'⟩ := hin_s.1
              rw [hg2] at hg2'; cases hg2'
              rw [hg2, hgh2', hexp_eq]
              rw [hlk1] at hlkPart1
              refine ⟨.unexposed v2, rfl, ?_, hin_s.2.1.trans hlkPart1.1, hin_s.2.2⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, hexpPart1.2⟩
          · obtain ⟨hgh_o, hrc_o, hw_o⟩ := hout l hmem
            rw [hr.2 hmem, hgh_o, hgh1_eq, hexp_eq, hrc_o, hw_o]
            refine ⟨gv1, hgv1, ?_, hlkPart1⟩
            simp only [hexp1, Bool.false_eq_true, ↓reduceIte]
            exact hexpPart1
    imodintro
    isplitr; · itrivial
    isplitl [HtrA' HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm']
    · iapply stateInterp_intro hct hcons'
      isplitl [HtrA']
      · simp only [HtrEq, lentOut, singleton_map_insert_eq]; iexact HtrA'
      iframe HcbA Htid Hgh' HrA' HwA' HexpA' Hrm' Hwm' HexpM'
    iapply twp_atomic_ret_post ret Φ
    ihave #Horacle : extRetOracle specs unexpLocs lentOut (extRetExpRel specs h') $$ []
    · unfold extRetOracle
      iintro !> %l %P %her
      rcases her with ⟨c, hg, hexp, hpre, himp⟩ | ⟨hmem, c, hg, hunexp, hP⟩
      · ileft
        iexists c.shape, c.val
        isplitr; · ipureintro; exact ⟨hpre, himp⟩
        iapply exposedMap_oracle expMap' $$ HexpM' %l %c.shape
          %((hExpWithIff l c.shape).mp ⟨c, hg, hexp, rfl⟩)
      · iright
        ipureintro
        refine ⟨hmem, ?_⟩
        intro i v' hi hv
        obtain ⟨c2, hc2, _, hv2⟩ := hidx_out i l v' hi hv
        rw [hg] at hc2; cases hc2
        exact hv2 ▸ hP
    ihave #HretExp : allExposed (ret.locs.filter (fun l => !(l ∈ specs.map LendSpec.loc))) $$ []
    · iapply allExposed_of_lookup expMap' _
        (fun l hl => by
          obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
          have hnot : l ∉ specs.map LendSpec.loc := by simpa using hl2
          rcases hretExp l hl1 with hexp | hmem
          · exact (hExpIff l).mp hexp
          · exact (hnot hmem).elim) $$ HexpM'
    iapply HΦ $$ %ret %lentOut %(extRetExpRel specs h') %newL %hlen_out %hretOk Horacle HretExp HnewAcc HlendPost Htrace'
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_extRet (cid : CallId) (specs : List LendSpec) (lrcpts : List LendReceiptItem)
    (retOk : ExpRel → Val → Prop) (t : Trace)
    (hnd : (specs.map LendSpec.loc).Nodup)
    (hmatch : LendReceiptsMatch specs lrcpts)
    (hsat : ExtRetSatisfiable specs retOk
      (fun l => l ∈ (lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc)) :
    let unexpRcpts := lrcpts.filter LendReceiptItem.isUnexposed
    let unexpLocs := unexpRcpts.map LendReceiptItem.loc
    (▷ traceIs t) ∗ ([∗list] r ∈ lrcpts, lendReceiptRes r) ∗
    (▷ ∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel) (newLocs : List (Loc × Val × ShapeRel)),
      ⌜lentOut.length = unexpRcpts.length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle specs unexpLocs lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ specs.map LendSpec.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ unexpRcpts.zip lentOut, lendPostResAt p.1 p.2) -∗
      traceIs (t ++ [.ret cid ret lentOut]) -∗
      Φ ret) ⊢
      WP (extRetE cid specs retOk) @ s ; E {{ Φ }} := by
  iintro ⟨>Htrace, Hlrcpts, HΦ⟩
  iapply twp.wp_step _ (show toVal (extRetE cid specs retOk) = none from toVal_vis _ _) $$ HΦ
  iapply twp_extRet cid specs lrcpts retOk t hnd hmatch hsat $$ [$Htrace $Hlrcpts]
  iintro %ret %lentOut %expRel %newLocs %hlen %hretOk #Horacle #HretExp Hnew Hpost Htr HΦ
  imodintro
  iapply HΦ $$ %ret %lentOut %expRel %newLocs %hlen %hretOk Horacle HretExp Hnew Hpost Htr

/-- High-level terminating `extAtE t` rule (TWP, requires `noCallbacks`). -/
theorem twp_extAt (tid : Nat) (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    noCallbacks ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    traceIs t ∗
    (∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
       (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
      noCallbacks -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
                     .ret (nextCallId t) ret lentOut]) -∗
      Φ ret) ⊢
      WP (extAtE tid fnName args retOk (lends.map LendPre.toSpec)) @ s ; E [{ Φ }] := by
  let specs := lends.map LendPre.toSpec
  have hlocs_eq : specs.map LendSpec.loc = lends.map LendPre.loc := by
    simp [specs, LendPre.toSpec, List.map_map]
  have hnd_specs : (specs.map LendSpec.loc).Nodup := hlocs_eq ▸ hnd
  iintro ⟨Hnocb, #HargsExp, Hlends, Htrace, HΦ⟩
  unfold extAtE
  iapply twp_extStart fnName args lends _ t hnd
  iframe HargsExp Hlends Htrace
  iintro %lrcpts %hmatch Htrace1 Hlrcpts
  iapply twp_bind_expr
  iapply twp_extWaitAt_no_cb tid
  isplitl [Hnocb]; · iexact Hnocb
  iintro Hnocb'
  have hunexp_eq : (lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc =
      LendPre.unexposedLocs lends := hmatch.unexposedLocs_eq
  iapply twp_extRet (nextCallId t) specs lrcpts retOk _ hnd_specs hmatch.toSpecs
    (by simpa [hunexp_eq] using hsat)
  iframe Htrace1 Hlrcpts
  iintro %ret %lentOut %expRel %newLocs %hlen %hretOk #Horacle #HretExp Hnew Hpost Htrace2
  have happ : (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) ++
      [.ret (nextCallId t) ret lentOut] =
      t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
            .ret (nextCallId t) ret lentOut] := by simp
  isimp only [happ] at Htrace2
  isimp only [hlocs_eq] at HretExp
  isimp only [hunexp_eq] at Horacle
  iapply HΦ $$ %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk Horacle HretExp Hnew Hpost Hnocb' Htrace2

theorem twp_ext (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    noCallbacks ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    traceIs t ∗
    (∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
       (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
      noCallbacks -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
                     .ret (nextCallId t) ret lentOut]) -∗
      Φ ret) ⊢
      WP (extE fnName args retOk (lends.map LendPre.toSpec)) @ s ; E [{ Φ }] :=
  twp_extAt 0 fnName args retOk lends t hnd hsat

theorem wp_extAt (tid : Nat) (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    (▷ noCallbacks) ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (▷ traceIs t) ∗
    (▷ ∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
       (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
      noCallbacks -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
                     .ret (nextCallId t) ret lentOut]) -∗
      Φ ret) ⊢
      WP (extAtE tid fnName args retOk (lends.map LendPre.toSpec)) @ s ; E {{ Φ }} := by
  iintro ⟨>Hnocb, #HargsExp, Hlends, >Htrace, HΦ⟩
  iapply twp.wp_step _ (show toVal (extAtE _ _ _ _ _) = none from toVal_vis _ _) $$ HΦ
  iapply twp_extAt tid fnName args retOk lends t hnd hsat
  iframe Hnocb HargsExp Hlends Htrace
  iintro %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk #Horacle #HretExp Hnew Hpost Hnocb' Htrace2 HΦ
  imodintro
  iapply HΦ $$ %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk Horacle HretExp Hnew Hpost Hnocb' Htrace2

theorem wp_ext (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    (▷ noCallbacks) ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (▷ traceIs t) ∗
    (▷ ∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
       (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
      ⌜retOk expRel ret⌝ -∗
      extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
      noCallbacks -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
                     .ret (nextCallId t) ret lentOut]) -∗
      Φ ret) ⊢
      WP (extE fnName args retOk (lends.map LendPre.toSpec)) @ s ; E {{ Φ }} :=
  wp_extAt 0 fnName args retOk lends t hnd hsat

/-- Thread-ID-aware callback-enabled `extAtE tid` rule with `cbRegistryTid N P` and
    mask-changing trace updates. -/
theorem wp_extAt_cb_fupd (N : Namespace) (P : Nat → IProp GF) (tid : Nat)
    (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (E_start E_ret : CoPset)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    cbRegistryTid N P ∗ P tid ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={⊤, E_start}=> ∃ t1 : Trace, ▷ traceIs t1 ∗
      (traceIs (t1 ++ [.call (nextCallId t1) fnName args (LendPre.unexposedVals lends)]) ={E_start, ⊤}=∗
        |={⊤, E_ret}=> ∃ t2 : Trace, ▷ traceIs t2 ∗
          (∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
             (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
            ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
            ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
            ⌜retOk expRel ret⌝ -∗
            extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
            allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
            ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
            ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
            P tid -∗
            traceIs (t2 ++ [.ret (nextCallId t1) ret lentOut]) ={E_ret, ⊤}=∗
            Φ ret))) ⊢
      WP (extAtE tid fnName args retOk (lends.map LendPre.toSpec)) @ s ; ⊤ {{ Φ }} := by
  let specs := lends.map LendPre.toSpec
  have hlocs_eq : specs.map LendSpec.loc = lends.map LendPre.loc := by
    simp [specs, LendPre.toSpec, List.map_map]
  have hnd_specs : (specs.map LendSpec.loc).Nodup := hlocs_eq ▸ hnd
  iintro ⟨#Hreg, HP, #HargsExp, Hlends, Hstart⟩
  unfold extAtE
  iapply wp_extStart_fupd fnName args lends _ ⊤ E_start hnd
  iframe HargsExp Hlends
  imod Hstart with ⟨%t1, Htr1, HafterStart⟩
  imodintro
  iexists t1
  iframe Htr1
  iintro !> %lrcpts %hmatch Htr1' Hlrcpts
  imod HafterStart $$ Htr1' with HretUpd
  imodintro
  iapply wp_bind_expr
  iapply wp_extWaitAt_cb N P tid
  iframe Hreg HP
  iintro HP' %new1 Hnew1
  iapply wp_atomic (E1 := ⊤) (E2 := E_ret)
  imod HretUpd with ⟨%t2, Htr2, HafterRet⟩
  imodintro
  have hunexp_eq : (lrcpts.filter LendReceiptItem.isUnexposed).map LendReceiptItem.loc =
      LendPre.unexposedLocs lends := hmatch.unexposedLocs_eq
  iapply wp_extRet (nextCallId t1) specs lrcpts retOk t2 hnd_specs hmatch.toSpecs
    (by simpa [hunexp_eq] using hsat)
  iframe Htr2 Hlrcpts
  iintro !> %ret %lentOut %expRel %new2 %hlen %hretOk #Horacle #HretExp Hnew2 Hpost Htr2'
  isimp only [hlocs_eq] at HretExp
  isimp only [hunexp_eq] at Horacle
  iapply HafterRet $$ %ret %lentOut %expRel %(new1 ++ new2) %lrcpts %hmatch %hlen %hretOk Horacle HretExp
    [Hnew1 Hnew2] Hpost HP' Htr2'
  iapply BigSepL.bigSepL_append.mpr
  iframe Hnew1 Hnew2

/-- Main-thread convenience callback-aware `extE` rule with `cbRegistry N P`. -/
theorem wp_ext_cb_fupd (N : Namespace) (P : IProp GF)
    (fnName : String) (args : List Val)
    (retOk : ExpRel → Val → Prop)
    (lends : List LendPre) (E_start E_ret : CoPset)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) retOk
      (fun l => l ∈ LendPre.unexposedLocs lends)) :
    cbRegistry N P ∗ P ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={⊤, E_start}=> ∃ t1 : Trace, ▷ traceIs t1 ∗
      (traceIs (t1 ++ [.call (nextCallId t1) fnName args (LendPre.unexposedVals lends)]) ={E_start, ⊤}=∗
        |={⊤, E_ret}=> ∃ t2 : Trace, ▷ traceIs t2 ∗
          (∀ (ret : Val) (lentOut : List Val) (expRel : ExpRel)
             (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
            ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
            ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
            ⌜retOk expRel ret⌝ -∗
            extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
            allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
            ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
            ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
            P -∗
            traceIs (t2 ++ [.ret (nextCallId t1) ret lentOut]) ={E_ret, ⊤}=∗
            Φ ret))) ⊢
      WP (extE fnName args retOk (lends.map LendPre.toSpec)) @ s ; ⊤ {{ Φ }} := by
  unfold extE
  iintro ⟨#Hreg, HP, #HargsExp, Hlends, Hstart⟩
  iapply wp_extAt_cb_fupd N (fun t => iprop(⌜t = 0⌝ ∗ P)) 0 fnName args retOk lends E_start E_ret hnd hsat
  iframe Hreg HargsExp Hlends
  isplitl [HP]
  · isplitr; · ipureintro; rfl
    iexact HP
  imod Hstart with ⟨%t1, Htr1, HafterStart⟩
  imodintro
  iexists t1
  iframe Htr1
  iintro Htr1'
  imod HafterStart $$ Htr1' with HretUpd
  imodintro
  imod HretUpd with ⟨%t2, Htr2, HafterRet⟩
  imodintro
  iexists t2
  iframe Htr2
  iintro %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk #Hor #Hre Hnew Hpost ⟨_, HP'⟩ Htr2'
  iapply HafterRet $$ %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk Hor Hre Hnew Hpost HP' Htr2'

/-- Non-returning external call rule (`extNoRetAtE tid`) when no synchronous callbacks are
    registered (`noCallbacks`). -/
theorem wp_extNoRetAt_fupd (tid : Nat) (fnName : String) (args : List Val) (lends : List LendPre)
    (E1 E2 : CoPset) (hnd : (lends.map LendPre.loc).Nodup) :
    (▷ noCallbacks) ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={E1, E2}=> ∃ t : Trace, ▷ traceIs t ∗
      (traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) ={E2, E1}=∗ True)) ⊢
      WP (extNoRetAtE tid fnName args (lends.map LendPre.toSpec)) @ s ; E1 {{ Φ }} := by
  iintro ⟨Hnocb, #HargsExp, Hlends, Hupd⟩
  unfold extNoRetAtE
  iapply wp_extStart_fupd fnName args lends _ E1 E2 hnd
  iframe HargsExp Hlends
  imod Hupd with ⟨%t, Htr, Hclose⟩
  imodintro
  iexists t
  iframe Htr
  iintro !> %_ %_ Htr' _
  imod Hclose $$ Htr' with _
  imodintro
  iapply wp_bind_expr
  iapply wp_extWaitAt_no_cb tid
  isplitl [Hnocb]; · inext; iexact Hnocb
  inext; iintro _
  iapply wp_div; itrivial

theorem wp_extNoRet_fupd (fnName : String) (args : List Val) (lends : List LendPre)
    (E1 E2 : CoPset) (hnd : (lends.map LendPre.loc).Nodup) :
    (▷ noCallbacks) ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={E1, E2}=> ∃ t : Trace, ▷ traceIs t ∗
      (traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) ={E2, E1}=∗ True)) ⊢
      WP (extNoRetE fnName args (lends.map LendPre.toSpec)) @ s ; E1 {{ Φ }} :=
  wp_extNoRetAt_fupd 0 fnName args lends E1 E2 hnd

/-- Thread-ID-aware callback-enabled non-returning external call rule (`extNoRetAtE tid`). -/
theorem wp_extNoRetAt_cb_fupd (N : Namespace) (P : Nat → IProp GF) (tid : Nat)
    (fnName : String) (args : List Val) (lends : List LendPre)
    (E_start : CoPset) (hnd : (lends.map LendPre.loc).Nodup) :
    cbRegistryTid N P ∗ P tid ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={⊤, E_start}=> ∃ t : Trace, ▷ traceIs t ∗
      (traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) ={E_start, ⊤}=∗ True)) ⊢
      WP (extNoRetAtE tid fnName args (lends.map LendPre.toSpec)) @ s ; ⊤ {{ Φ }} := by
  iintro ⟨#Hreg, HP, #HargsExp, Hlends, Hupd⟩
  unfold extNoRetAtE
  iapply wp_extStart_fupd fnName args lends _ ⊤ E_start hnd
  iframe HargsExp Hlends
  imod Hupd with ⟨%t, Htr, Hclose⟩
  imodintro
  iexists t
  iframe Htr
  iintro !> %_ %_ Htr' _
  imod Hclose $$ Htr' with _
  imodintro
  iapply wp_bind_expr
  iapply wp_extWaitAt_cb N P tid
  iframe Hreg HP
  iintro _ %_ _
  iapply wp_div; itrivial

theorem wp_extNoRet_cb_fupd (N : Namespace) (P : IProp GF)
    (fnName : String) (args : List Val) (lends : List LendPre)
    (E_start : CoPset) (hnd : (lends.map LendPre.loc).Nodup) :
    cbRegistry N P ∗ P ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    (|={⊤, E_start}=> ∃ t : Trace, ▷ traceIs t ∗
      (traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends)]) ={E_start, ⊤}=∗ True)) ⊢
      WP (extNoRetE fnName args (lends.map LendPre.toSpec)) @ s ; ⊤ {{ Φ }} := by
  unfold extNoRetE
  iintro ⟨#Hreg, HP, #HargsExp, Hlends, Hupd⟩
  iapply wp_extNoRetAt_cb_fupd N (fun t => iprop(⌜t = 0⌝ ∗ P)) 0 fnName args lends E_start hnd
  iframe Hreg HargsExp Hlends Hupd
  isplitr; · ipureintro; rfl
  iexact HP

/-! #### Internal nondeterministic choice (`chooseE`) -/

theorem twp_choose (P : Val → Prop) :
    ⌜∃ v : Val, P v⌝ ∗ (∀ v : Val, ⌜P v⌝ -∗ Φ v) ⊢
      WP (chooseE P) @ s ; E [{ Φ }] := by
  iintro ⟨%hex, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (chooseE P) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt Hst !>
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      obtain ⟨v0, hv0⟩ := hex
      exact ⟨_, _, [], PionPrimStep.choose_step hv0⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : chooseE P = lhs at Hstep
  cases Hstep with
  | choose_step hp =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imodintro
    isplitr; · itrivial
    isplitl [Hst]; · iexact Hst
    iapply twp_atomic_ret_post _ Φ
    iapply HΦ $$ %_ %hp
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_choose (P : Val → Prop) :
    ⌜∃ v : Val, P v⌝ ∗ (▷ ∀ v : Val, ⌜P v⌝ -∗ Φ v) ⊢
      WP (chooseE P) @ s ; E {{ Φ }} := by
  iintro ⟨%hex, HΦ⟩
  iapply twp.wp_step _ (show toVal (chooseE P) = none from toVal_vis _ _) $$ HΦ
  iapply twp_choose P
  isplitr; · ipureintro; exact hex
  iintro %v %hp HΦ; imodintro; iapply HΦ $$ %v %hp

/-! #### `call`, `spawn`, and thread ID (`tid`) -/

theorem twp_callAt {t : Nat} {id : ClosId} {env args : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    WP (bindTid t (body env args)) @ s ; E [{ Φ }] ⊢ WP (callAtE t id env args) @ s ; E [{ Φ }] := by
  iintro Hbody
  iapply twp.lift_step (show toVal (callAtE t id env args) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct_eq, Hrest⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.call_step (hct_eq.symm ▸ hct)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : callAtE t id env args = lhs at Hstep
  cases Hstep with
  | call_step hct' =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hct_eq, hct] at hct'; cases hct'
    imod Hclose with _
    imodintro
    isplitr; · ipureintro; rfl
    isplitl [Hrest]
    · isplitr; · ipureintro; exact hct_eq
      iexact Hrest
    isplitl [Hbody]
    · have hbr : (bindTid t (body env args)).bind ITree.ret = bindTid t (body env args) :=
        bind_pure (bindTid t (body env args))
      rw [hbr]; iexact Hbody
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem twp_call {id : ClosId} {env args : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    WP (body env args) @ s ; E [{ Φ }] ⊢ WP (callE id env args) @ s ; E [{ Φ }] := by
  unfold callE
  have h := twp_callAt (hlc := hlc) (GF := GF) (s := s) (E := E) (Φ := Φ) (t := 0) (env := env) (args := args) hct
  simpa only [bindTid_zero] using h

theorem wp_callAt {t : Nat} {id : ClosId} {env args : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    ▷ WP (bindTid t (body env args)) @ s ; E {{ Φ }} ⊢ WP (callAtE t id env args) @ s ; E {{ Φ }} := by
  iintro Hbody
  iapply wp_lift_step (show toVal (callAtE t id env args) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct_eq, Hrest⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.call_step (hct_eq.symm ▸ hct)⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : callAtE t id env args = lhs at Hstep
  cases Hstep with
  | call_step hct' =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hct_eq, hct] at hct'; cases hct'
    inext
    iintro _
    imod Hclose with _
    imodintro
    isplitl [Hrest]
    · isplitr; · ipureintro; exact hct_eq
      iexact Hrest
    isplitl [Hbody]
    · have hbr : (bindTid t (body env args)).bind ITree.ret = bindTid t (body env args) :=
        bind_pure (bindTid t (body env args))
      rw [hbr]; iexact Hbody
    · isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

theorem wp_call {id : ClosId} {env args : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    ▷ WP (body env args) @ s ; E {{ Φ }} ⊢ WP (callE id env args) @ s ; E {{ Φ }} := by
  unfold callE
  have h := wp_callAt (hlc := hlc) (GF := GF) (s := s) (E := E) (Φ := Φ) (t := 0) (env := env) (args := args) hct
  simpa only [bindTid_zero] using h

/-- Terminating `spawnE` rule: allocates a fresh even non-zero thread ID
    `t_child % 2 = 0 ∧ t_child ≠ 0` and hands its exclusive `tidToken t_child`
    to the forked child `bindTid t_child (body env [])`. -/
theorem twp_spawn {id : ClosId} {env : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    (∀ t_child : Nat, ⌜t_child % 2 = 0 ∧ t_child ≠ 0⌝ -∗ tidToken t_child -∗
      WP (bindTid t_child (body env [])) @ Stuckness.NotStuck ; ⊤ [{ _v, True }]) ∗
    Φ .unit ⊢
      WP (spawnE id env) @ s ; E [{ Φ }] := by
  iintro ⟨Hfork, HΦ⟩
  iapply twp.lift_atomic_step (show toVal (spawnE id env) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt ⟨%hct_eq, Htr, Hcb, ⟨%tidMap, %htidInv, HtidA⟩, Hheap⟩ !>
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, _, PionPrimStep.spawn_step (hct_eq.symm ▸ hct)⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : spawnE id env = lhs at Hstep
  cases Hstep with
  | spawn_step hct' =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hct_eq, hct] at hct'; cases hct'
    let t_child := 2 * (σ₁.nextTid + 1)
    have hfresh_tid : Iris.Std.get? tidMap t_child = none := by
      cases hg : Iris.Std.get? tidMap t_child with
      | none => rfl
      | some u =>
        cases u
        have hle := ((htidInv t_child).mp hg).2
        omega
    imod ghost_map_insert t_child () hfresh_tid $$ HtidA with ⟨HtidA', Htok⟩
    imodintro
    isplitr; · itrivial
    isplitl [Htr Hcb HtidA' Hheap]
    · isplitr; · ipureintro; exact hct_eq
      iframe Htr Hcb
      isplitl [HtidA']
      · iexists (Iris.Std.insert tidMap t_child ())
        isplitr
        · ipureintro
          intro t
          by_cases hteq : t = t_child
          · subst hteq
            rw [LawfulPartialMap.get?_insert_eq rfl]
            simp only [true_iff]
            omega
          · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hteq), htidInv t]
            dsimp only
            omega
        · iexact HtidA'
      · iexact Hheap
    isplitl [HΦ]
    · iexists .unit
      isplit; · ipureintro; exact toVal_ret _
      iexact HΦ
    · iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hfork Htok]
      · iapply twp.stuck_mono (s₁ := .NotStuck) (s₂ := s) (by rintro ⟨h, _⟩; cases h)
        iapply Hfork $$ %t_child %(by omega) [Htok]
        unfold tidToken tidOwned; iexact Htok
      · iapply BigSepL.bigSepL_nil.mpr; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Partial-correctness `spawnE` rule: allocates a fresh even non-zero thread ID
    `t_child % 2 = 0 ∧ t_child ≠ 0` and hands its exclusive `tidToken t_child`
    to the forked child `bindTid t_child (body env [])`. -/
theorem wp_spawn {id : ClosId} {env : List Val} {body : List Val → List Val → Expr}
    (hct : PionGS.ct (hlc := hlc) (GF := GF) id = some body) :
    (▷ ∀ t_child : Nat, ⌜t_child % 2 = 0 ∧ t_child ≠ 0⌝ -∗ tidToken t_child -∗
      WP (bindTid t_child (body env [])) @ Stuckness.NotStuck ; ⊤ {{ _v, True }}) ∗
    ▷ Φ .unit ⊢
      WP (spawnE id env) @ s ; E {{ Φ }} := by
  iintro ⟨Hfork, HΦ⟩
  iapply wp_lift_step (show toVal (spawnE id env) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt ⟨%hct_eq, Htr, Hcb, ⟨%tidMap, %htidInv, HtidA⟩, Hheap⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, _, PionPrimStep.spawn_step (hct_eq.symm ▸ hct)⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : spawnE id env = lhs at Hstep
  cases Hstep with
  | spawn_step hct' =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    rw [hct_eq, hct] at hct'; cases hct'
    let t_child := 2 * (σ₁.nextTid + 1)
    have hfresh_tid : Iris.Std.get? tidMap t_child = none := by
      cases hg : Iris.Std.get? tidMap t_child with
      | none => rfl
      | some u =>
        cases u
        have hle := ((htidInv t_child).mp hg).2
        omega
    inext
    iintro _
    imod Hclose with _
    imod ghost_map_insert t_child () hfresh_tid $$ HtidA with ⟨HtidA', Htok⟩
    imodintro
    isplitl [Htr Hcb HtidA' Hheap]
    · isplitr; · ipureintro; exact hct_eq
      iframe Htr Hcb
      isplitl [HtidA']
      · iexists (Iris.Std.insert tidMap t_child ())
        isplitr
        · ipureintro
          intro t
          by_cases hteq : t = t_child
          · subst hteq
            rw [LawfulPartialMap.get?_insert_eq rfl]
            simp only [true_iff]
            omega
          · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hteq), htidInv t]
            dsimp only
            omega
        · iexact HtidA'
      · iexact Hheap
    isplitl [HΦ]
    · iapply wp_value'; iexact HΦ
    · iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hfork Htok]
      · iapply wp_stuck_mono (s₁ := .NotStuck) (s₂ := s) (by rintro ⟨h, _⟩; cases h)
        iapply Hfork $$ %t_child %(by omega) [Htok]
        unfold tidToken tidOwned; iexact Htok
      · iapply BigSepL.bigSepL_nil.mpr; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Single-step thread-ID query rule (`TWP`): `ITree.vis (.tid t) k` steps directly
    to `k t` leaving the state unchanged. -/
theorem twp_tid (t : Nat) (k : Nat → Expr) :
    WP (k t) @ s ; E [{ Φ }] ⊢ WP (ITree.vis (E := PionE) (.tid t) k) @ s ; E [{ Φ }] := by
  iintro Hk
  iapply twp.lift_step (show toVal (ITree.vis (E := PionE) (.tid t) k) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %obs %nt Hst
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨_, _, [], PionPrimStep.tid_step⟩
  iintro %κ %e₂ %σ₂ %eₜ %Hstep
  generalize heq : ITree.vis (E := PionE) (.tid t) k = lhs at Hstep
  cases Hstep with
  | tid_step =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    imod Hclose with _
    imodintro
    isplitr; · ipureintro; rfl
    iframe Hst Hk
    isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-- Single-step thread-ID query rule (`WP`). -/
theorem wp_tid (t : Nat) (k : Nat → Expr) :
    ▷ WP (k t) @ s ; E {{ Φ }} ⊢ WP (ITree.vis (E := PionE) (.tid t) k) @ s ; E {{ Φ }} := by
  iintro Hk
  iapply wp_lift_step (show toVal (ITree.vis (E := PionE) (.tid t) k) = none from toVal_vis _ _)
  isimp [stateInterp]
  iintro %σ₁ %ns %κ %κs %nt Hst
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck => exact ⟨[], _, _, [], PionPrimStep.tid_step⟩
  iintro %e₂ %σ₂ %eₜ %Hstep
  generalize heq : ITree.vis (E := PionE) (.tid t) k = lhs at Hstep
  cases Hstep with
  | tid_step =>
    obtain ⟨heq1, hk⟩ := ITree.vis_inj heq; cases heq1; cases hk
    inext
    iintro _
    imod Hclose with _
    imodintro
    iframe Hst Hk
    isimp; itrivial
  | div_step => exact (ITree.vis_ne_div heq).elim
  | _ => cases (ITree.vis_inj heq).1

/-! ## 5. Typed `twpM` / `wpM` combinators, typed `extT`, unified div/rem, and `loopM` -/

def twpM {α : Type 0} [Codec α] (m : PionM α) (Ψ : α → IProp GF) : IProp GF :=
  iprop(WP (liftVal m) @ Stuckness.NotStuck ; ⊤ [{ v, ∃ a : α, ⌜v = Codec.encode a⌝ ∗ Ψ a }])

def wpM {α : Type 0} [Codec α] (m : PionM α) (Ψ : α → IProp GF) : IProp GF :=
  iprop(WP (liftVal m) @ Stuckness.NotStuck ; ⊤ {{ v, ∃ a : α, ⌜v = Codec.encode a⌝ ∗ Ψ a }})

theorem twpM_ret {α : Type 0} [Codec α] (a : α) (Ψ : α → IProp GF) :
    Ψ a ⊢ twpM (pure a) Ψ := by
  unfold twpM
  rw [liftVal_pure]
  iintro H
  iapply twp.value (v := Codec.encode a) rfl
  iexists a
  isplitr; · ipureintro; rfl
  iexact H

theorem twpM_wand {α : Type 0} [Codec α] (m : PionM α) (Ψ₁ Ψ₂ : α → IProp GF) :
    twpM m Ψ₁ ⊢ (∀ a, Ψ₁ a -∗ Ψ₂ a) -∗ twpM m Ψ₂ := by
  unfold twpM
  iintro Hm Hw
  iapply twp.wand $$ Hm
  iintro %v ⟨%a, %hv, H1⟩
  iexists a
  isplitr; · ipureintro; exact hv
  iapply Hw $$ H1

theorem twpM_bind {α β : Type 0} [Codec α] [Codec β]
    (m : PionM α) (f : α → PionM β) (Ψ : β → IProp GF) :
    twpM m (fun a => twpM (f a) Ψ) ⊢ twpM (m >>= f) Ψ := by
  unfold twpM; rw [liftVal_bind]
  iintro Hm
  iapply twp_bind_expr
  iapply twp.wand $$ Hm
  iintro %v ⟨%a, %hv, Hf⟩
  subst hv; rw [Codec.decode_encode]; iexact Hf

theorem wpM_ret {α : Type 0} [Codec α] (a : α) (Ψ : α → IProp GF) :
    Ψ a ⊢ wpM (pure a) Ψ := by
  unfold wpM; rw [liftVal_pure]
  iintro H; iapply wp_value'
  iexists a; isplitr; · ipureintro; rfl
  iexact H

theorem wpM_wand {α : Type 0} [Codec α] (m : PionM α) (Ψ₁ Ψ₂ : α → IProp GF) :
    wpM m Ψ₁ ⊢ (∀ a, Ψ₁ a -∗ Ψ₂ a) -∗ wpM m Ψ₂ := by
  unfold wpM
  iintro Hm Hw
  iapply wp_wand $$ Hm
  iintro %v ⟨%a, %hv, H1⟩
  iexists a; isplitr; · ipureintro; exact hv
  iapply Hw $$ H1

theorem wpM_bind {α β : Type 0} [Codec α] [Codec β]
    (m : PionM α) (f : α → PionM β) (Ψ : β → IProp GF) :
    wpM m (fun a => wpM (f a) Ψ) ⊢ wpM (m >>= f) Ψ := by
  unfold wpM; rw [liftVal_bind]
  iintro Hm
  iapply wp_bind_expr
  iapply wp_wand $$ Hm
  iintro %v ⟨%a, %hv, Hf⟩
  subst hv; rw [Codec.decode_encode]; iexact Hf

/-- Typed `extT` rule (TWP, requires `noCallbacks`). -/
theorem twpM_extT {α : Type 0} [Codec α] (fnName : String) (args : List Val)
    (lends : List LendPre) (t : Trace)
    (hnd : (lends.map LendPre.loc).Nodup)
    (hsat : ExtRetSatisfiable (lends.map LendPre.toSpec) (Codec.retOk α)
      (fun l => l ∈ LendPre.unexposedLocs lends))
    (Ψ : α → IProp GF) :
    noCallbacks ∗
    allExposed ((Val.locsList args).filter (fun l => !(l ∈ lends.map LendPre.loc))) ∗
    ([∗list] lp ∈ lends,
      lendPreRes lp ∗ lendPreLocsExposed (lends.map LendPre.loc) lp) ∗
    traceIs t ∗
    (∀ (a : α) (ret : Val) (lentOut : List Val) (expRel : ExpRel)
       (newLocs : List (Loc × Val × ShapeRel)) (lrcpts : List LendReceiptItem),
      ⌜LendReceiptsMatchPre lends lrcpts⌝ -∗
      ⌜lentOut.length = (lrcpts.filter LendReceiptItem.isUnexposed).length⌝ -∗
      ⌜Codec.decode ret = some a⌝ -∗
      ⌜Codec.retOk α expRel ret⌝ -∗
      extRetOracle (lends.map LendPre.toSpec) (LendPre.unexposedLocs lends) lentOut expRel -∗
      allExposed (ret.locs.filter (fun l => !(l ∈ lends.map LendPre.loc))) -∗
      ([∗list] p ∈ newLocs, exposed p.1 p.2.2 ∗ exAcc p.1 (.own 1) p.2.1) -∗
      ([∗list] p ∈ (lrcpts.filter LendReceiptItem.isUnexposed).zip lentOut, lendPostResAt p.1 p.2) -∗
      noCallbacks -∗
      traceIs (t ++ [.call (nextCallId t) fnName args (LendPre.unexposedVals lends),
                     .ret (nextCallId t) ret lentOut]) -∗
      Ψ a) ⊢
      twpM (extT α fnName args (lends.map LendPre.toSpec)) Ψ := by
  let specs := lends.map LendPre.toSpec
  unfold twpM extT liftVal
  let k : Val → Expr := fun v =>
    (match Codec.decode (α := α) v with | some a => pure a | none => ubM .typeError).bind
      (fun a => ITree.ret (Codec.encode a))
  have hrew : (ITree.vis (E := PionE) (.extStart fnName args specs) fun cid =>
      (extWaitE).bind fun _ =>
        ITree.vis (E := PionE) (.extRet cid specs (Codec.retOk α)) fun v =>
          match Codec.decode (α := α) v with | some a => pure a | none => ubM .typeError).bind
      (fun a => ITree.ret (Codec.encode a)) =
      (extE fnName args (Codec.retOk α) specs).bind k := by
    unfold extE extAtE extRetE extWaitE extWaitAtE
    rw [itree_vis_bind, itree_vis_bind]
    congr 1; funext cid
    rw [itree_bind_assoc, itree_bind_assoc]
    congr 1; funext _
    rw [itree_vis_bind, itree_vis_bind]
    congr 1; funext v
    rw [itree_ret_bind]
  change _ ⊢ WP ((ITree.vis (E := PionE) (.extStart fnName args specs) fun cid =>
      (extWaitE).bind fun _ =>
        ITree.vis (E := PionE) (.extRet cid specs (Codec.retOk α)) fun v =>
          match Codec.decode (α := α) v with | some a => pure a | none => ubM .typeError).bind
      (fun a => ITree.ret (Codec.encode a))) @ _ ; _ [{ _ }]
  rw [hrew]
  iintro ⟨Hnocb, #HargsExp, Hlends, Htrace, HΨ⟩
  iapply twp_bind_expr
  iapply twp_ext fnName args (Codec.retOk α) lends t hnd hsat
  iframe Hnocb HargsExp Hlends Htrace
  iintro %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hretOk #Horacle #HretExp Hnew Hpost Hnocb' Htrace2
  obtain ⟨a, hdec⟩ := Codec.decode_of_retOk hretOk
  have hk : k ret = ITree.ret (Codec.encode a) := by
    dsimp only [k]; rw [hdec]; exact itree_ret_bind a _
  rw [hk]
  iapply twp.value (v := Codec.encode a) rfl
  iexists a
  isplitr; · ipureintro; rfl
  iapply HΨ $$ %a %ret %lentOut %expRel %newLocs %lrcpts %hmatch %hlen %hdec %hretOk Horacle HretExp Hnew Hpost Hnocb' Htrace2

/-- Unified unsigned division rule under `twpM`. -/
theorem twpM_uDiv {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty)
    (hy : y.bv ≠ 0) (Ψ : Aeneas.Std.UScalar ty → IProp GF) :
    Ψ ⟨BitVec.udiv x.bv y.bv⟩ ⊢ twpM (uDiv x y) Ψ := by
  unfold uDiv
  have hy0 : (y.bv == 0) = false := beq_false_of_ne hy
  rw [hy0]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact twpM_ret ⟨BitVec.udiv x.bv y.bv⟩ Ψ

/-- Unified unsigned remainder rule under `twpM`. -/
theorem twpM_uRem {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty)
    (hy : y.bv ≠ 0) (Ψ : Aeneas.Std.UScalar ty → IProp GF) :
    Ψ ⟨BitVec.umod x.bv y.bv⟩ ⊢ twpM (uRem x y) Ψ := by
  unfold uRem
  have hy0 : (y.bv == 0) = false := beq_false_of_ne hy
  rw [hy0]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact twpM_ret ⟨BitVec.umod x.bv y.bv⟩ Ψ

/-- Unified signed division rule under `twpM`. -/
theorem twpM_iDiv {ty : Aeneas.Std.IScalarTy} (x y : Aeneas.Std.IScalar ty)
    (hy : y.bv ≠ 0)
    (hov : ¬ (x.bv = BitVec.intMin ty.numBits ∧ y.bv = BitVec.allOnes ty.numBits))
    (Ψ : Aeneas.Std.IScalar ty → IProp GF) :
    Ψ ⟨BitVec.sdiv x.bv y.bv⟩ ⊢ twpM (iDiv x y) Ψ := by
  unfold iDiv
  have hy0 : (y.bv == 0) = false := beq_false_of_ne hy
  have hov0 : (x.bv == BitVec.intMin ty.numBits && y.bv == BitVec.allOnes ty.numBits) = false := by
    cases h1 : (x.bv == BitVec.intMin ty.numBits) with
    | false => rfl
    | true =>
      cases h2 : (y.bv == BitVec.allOnes ty.numBits) with
      | false => rfl
      | true => exact (hov ⟨eq_of_beq h1, eq_of_beq h2⟩).elim
  rw [hy0, hov0]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact twpM_ret ⟨BitVec.sdiv x.bv y.bv⟩ Ψ

/-- Unified signed remainder rule under `twpM`. -/
theorem twpM_iRem {ty : Aeneas.Std.IScalarTy} (x y : Aeneas.Std.IScalar ty)
    (hy : y.bv ≠ 0)
    (hov : ¬ (x.bv = BitVec.intMin ty.numBits ∧ y.bv = BitVec.allOnes ty.numBits))
    (Ψ : Aeneas.Std.IScalar ty → IProp GF) :
    Ψ ⟨BitVec.srem x.bv y.bv⟩ ⊢ twpM (iRem x y) Ψ := by
  unfold iRem
  have hy0 : (y.bv == 0) = false := beq_false_of_ne hy
  have hov0 : (x.bv == BitVec.intMin ty.numBits && y.bv == BitVec.allOnes ty.numBits) = false := by
    cases h1 : (x.bv == BitVec.intMin ty.numBits) with
    | false => rfl
    | true =>
      cases h2 : (y.bv == BitVec.allOnes ty.numBits) with
      | false => rfl
      | true => exact (hov ⟨eq_of_beq h1, eq_of_beq h2⟩).elim
  rw [hy0, hov0]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact twpM_ret ⟨BitVec.srem x.bv y.bv⟩ Ψ

/-- Total-correctness loop rule via well-founded `Nat` measure. -/
theorem loopM_twp_decr {σ ρ : Type 0} [Codec σ] [Codec ρ]
    (measure : σ → Nat)
    (Inv : σ → IProp GF)
    (Post : ρ → IProp GF)
    (body : σ → PionM (σ ⊕ ρ))
    (hstep : ∀ s,
      Inv s ⊢ twpM (body s) (fun r =>
        match r with
        | .inl s' => iprop(Inv s' ∗ ⌜measure s' < measure s⌝)
        | .inr y => Post y)) :
    ∀ s, Inv s ⊢ twpM (loopM body s) Post := by
  intro s
  induction hM : measure s using Nat.strongRecOn generalizing s with
  | ind m ih =>
    unfold loopM
    rw [ITree.iter]
    iintro HI
    iapply twpM_bind
    iapply twpM_wand $$ [HI]
    · iapply hstep s $$ HI
    iintro %r Hr
    cases r with
    | inl s' =>
      isimp only []
      icases Hr with ⟨HI', %hlt⟩
      have hih := ih (measure s') (hM ▸ hlt) s' rfl
      unfold loopM at hih
      iapply hih $$ HI'
    | inr y =>
      isimp only []
      iapply (twpM_ret y Post) $$ Hr

end PrimRules

end PionLean.Sem
