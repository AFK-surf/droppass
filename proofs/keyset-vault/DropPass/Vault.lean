import DropPass.Basic
open PionLean.Sem Pt.droppass_profile4 Px.droppass_profile4
open Aeneas.Std hiding Str

namespace DropPass

abbrev emptyRefsHash : Str :=
  Str.lit "f1752a448e0ec72d425088c5cd14054385719fab10f19fc18ecbba644a491ca3"

def refsUnset (s : Str) : Prop :=
  s = Str.lit "" ∨ s = emptyRefsHash

instance : DecidablePred refsUnset := fun s =>
  inferInstanceAs (Decidable (s = Str.lit "" ∨ s = emptyRefsHash))

theorem head_acceptance (w : ClientWatermark) (h : VaultHeadP4) (n : ClientWatermark) :
    p4_accept_head w h = pure (.inl n) ↔
      h.vault_id = w.vault_id ∧ h.manifest_rev ≠ 0#u64 ∧ h.epoch ≠ 0#u64 ∧
      h.manifest_hash ≠ Str.lit "" ∧ h.generation ≠ Str.lit "" ∧
      w.max_seq ≤ h.seq ∧ w.max_epoch ≤ h.epoch ∧ w.max_manifest_rev ≤ h.manifest_rev ∧
      (h.manifest_rev = w.max_manifest_rev → h.manifest_hash = w.last_manifest_hash) ∧
      (w.max_manifest_rev ≠ 0#u64 → h.seq = w.max_seq →
        h.epoch = w.max_epoch ∧ h.manifest_rev = w.max_manifest_rev ∧
        h.generation = w.last_generation ∧
        (¬ refsUnset w.last_log_refs_hash → h.log_refs_hash ≠ Str.lit "" →
          h.log_refs_hash = w.last_log_refs_hash)) ∧
      ClientWatermark.mk w.vault_id h.seq h.epoch h.manifest_rev h.manifest_hash
        h.generation
        (if h.seq = w.max_seq ∧ refsUnset h.log_refs_hash ∧ w.last_log_refs_hash ≠ Str.lit ""
         then w.last_log_refs_hash else h.log_refs_hash)
        w.seen_versions w.seen_tombstones w.seen_epochs = n := by
  unfold p4_accept_head P4_EMPTY_REFS_HASH refsUnset
  by_cases hw : w.last_log_refs_hash = Str.lit "" <;>
  by_cases hh : h.log_refs_hash = Str.lit "" <;>
  simp [hw, hh, ite_eq_iff, not_or, not_and, and_assoc]

theorem record_advance (w : ClientWatermark) (epoch : U64)
    (versions tombstones epochs : Arr RecordVerEntry)
    (n : ClientWatermark) (ok : p4_record_watermark w epoch versions tombstones epochs = pure n) :
    w.max_seq = n.max_seq ∧ w.max_epoch ≤ n.max_epoch ∧
    w.max_manifest_rev = n.max_manifest_rev ∧ w.last_manifest_hash = n.last_manifest_hash ∧
    w.last_generation = n.last_generation ∧ w.last_log_refs_hash = n.last_log_refs_hash := by
  simp [p4_record_watermark] at ok
  subst n
  simp
  split <;> grind

theorem checked_record_write (current base proposed : U64) :
    p4_check_record_write current base proposed = pure (.inl ()) ↔
      base = current ∧ proposed.val = current.val + 1 := by
  unfold p4_check_record_write
  by_cases same : base = current <;> simp [same, p4_is_successor]
  have bound : current.val < 2^64 := current.bv.isLt
  have proposedBound : proposed.val < 2^64 := proposed.bv.isLt
  rw [U64.size_eq]
  omega

theorem stale_base_conflicts (current base proposed : U64) (stale : base ≠ current) :
    p4_check_record_write current base proposed = pure (.inr .VersionConflict) := by
  simp [p4_check_record_write, stale]

theorem stale_write_cannot_revive (deletedAt current base proposed : U64)
    (retained : deletedAt ≤ current) (stale : base < deletedAt) :
    p4_check_record_write current base proposed = pure (.inr .VersionConflict) :=
  stale_base_conflicts _ _ _ (ne_of_lt (lt_of_lt_of_le stale retained))

/-- All client paths which update a watermark. Array writes are abstracted by
the address of the next version index and cannot change the head counters. -/
inductive Step : ClientWatermark → ClientWatermark → Prop where
  | head {w h n} (ok : p4_accept_head w h = pure (.inl n)) : Step w n
  | record {w epoch versions tombstones epochs n}
      (ok : p4_record_watermark w epoch versions tombstones epochs = pure n) : Step w n

theorem watermark_step {w n : ClientWatermark} (step : Step w n) :
    w.max_seq ≤ n.max_seq ∧ w.max_epoch ≤ n.max_epoch ∧ w.max_manifest_rev ≤ n.max_manifest_rev := by
  cases step with
  | head ok =>
    obtain ⟨_, _, _, _, _, hseq, hepoch, hrev, _, _, rfl⟩ := (head_acceptance _ _ _).mp ok
    exact ⟨hseq, hepoch, hrev⟩
  | record ok =>
    obtain ⟨hseq, hepoch, hrev, _⟩ := record_advance _ _ _ _ _ _ ok
    exact ⟨le_of_eq hseq, hepoch, le_of_eq hrev⟩

theorem watermark_trace {w n : ClientWatermark} (trace : Relation.ReflTransGen Step w n) :
    w.max_seq ≤ n.max_seq ∧ w.max_epoch ≤ n.max_epoch ∧ w.max_manifest_rev ≤ n.max_manifest_rev := by
  induction trace with
  | refl => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | tail _ step ih =>
    obtain ⟨s, e, r⟩ := watermark_step step
    exact ⟨ih.1.trans s, ih.2.1.trans e, ih.2.2.trans r⟩

theorem rollback_rejected (w : ClientWatermark) (h : VaultHeadP4)
    (stale : h.seq < w.max_seq ∨ h.epoch < w.max_epoch ∨ h.manifest_rev < w.max_manifest_rev)
    (n : ClientWatermark) : p4_accept_head w h ≠ pure (.inl n) := by
  intro ok
  obtain ⟨_, _, _, _, _, s, e, r, _⟩ := (head_acceptance _ _ _).mp ok
  rcases stale with hs | he | hr
  · exact not_lt_of_ge s hs
  · exact not_lt_of_ge e he
  · exact not_lt_of_ge r hr

theorem fork_rejected (w : ClientWatermark) (h : VaultHeadP4)
    (pinned : w.max_manifest_rev ≠ 0#u64) (same : h.seq = w.max_seq)
    (fork : (h.manifest_hash, h.generation) ≠ (w.last_manifest_hash, w.last_generation) ∨
      (¬ refsUnset w.last_log_refs_hash ∧ h.log_refs_hash ≠ Str.lit "" ∧ h.log_refs_hash ≠ w.last_log_refs_hash))
    (n : ClientWatermark) : p4_accept_head w h ≠ pure (.inl n) := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, lock, ident, _⟩ := (head_acceptance _ _ _).mp ok
  obtain ⟨_, rev, gen, lrefs⟩ := ident pinned same
  rcases fork with hmg | ⟨hwp, hhn, hdiff⟩
  · exact hmg (Prod.ext (lock rev) gen)
  · exact hdiff (lrefs hwp hhn)

/-- Head and record reads can be interleaved arbitrarily. If the terminal
sequence is unchanged, the pinned manifest/generation remain fixed, and once a
non-empty refs digest is pinned it cannot change or be stripped back to the empty digest. -/
theorem same_seq_history {w n : ClientWatermark}
    (history : Relation.ReflTransGen Step w n)
    (pinned : w.max_manifest_rev ≠ 0#u64) (same : n.max_seq = w.max_seq) :
    n.max_manifest_rev = w.max_manifest_rev ∧ n.last_manifest_hash = w.last_manifest_hash ∧
    n.last_generation = w.last_generation ∧
    (¬ refsUnset w.last_log_refs_hash → n.last_log_refs_hash = w.last_log_refs_hash) := by
  induction history with
  | refl => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | @tail mid final history step ih =>
    have sameMid : mid.max_seq = w.max_seq :=
      le_antisymm ((watermark_step step).1.trans (le_of_eq same)) (watermark_trace history).1
    obtain ⟨rev, hash, gen, lrefs⟩ := ih sameMid
    cases step with
    | head ok =>
      rename_i hhd
      obtain ⟨_, _, _, _, _, _, _, _, lock, ident, rfl⟩ := (head_acceptance mid hhd final).mp ok
      have hseq_eq : hhd.seq = mid.max_seq := same.trans sameMid.symm
      obtain ⟨_, unchanged, fixedGen, fixedLogs⟩ := ident (rev ▸ pinned) hseq_eq
      refine ⟨unchanged.trans rev, (lock unchanged).trans hash, fixedGen.trans gen, ?_⟩
      intro hwp
      have hmid_eq := lrefs hwp
      have hmid_pinned : ¬ refsUnset mid.last_log_refs_hash := hmid_eq ▸ hwp
      by_cases hh : hhd.log_refs_hash = Str.lit ""
      · have hu : refsUnset hhd.log_refs_hash := Or.inl hh
        have hw_ne : w.last_log_refs_hash ≠ Str.lit "" := fun hw0 => hwp (Or.inl hw0)
        simp [hseq_eq, hu, hmid_eq, hw_ne]
      · have heq := fixedLogs hmid_pinned hh
        simp [heq, hmid_eq]
    | record ok =>
      obtain ⟨_, _, r, h, g, lr⟩ := record_advance _ _ _ _ _ _ ok
      exact ⟨r.symm.trans rev, h.symm.trans hash, g.symm.trans gen, fun hwp => lr.symm.trans (lrefs hwp)⟩

/-- Histories of a fixed (vault,item,field). Other keys take zero steps. -/
def Written (old new : U64) : Prop :=
  ∃ base, p4_check_record_write old base new = pure (.inl ())

theorem deleted_version_retained {deletedAt current : U64}
    (trace : Relation.ReflTransGen Written deletedAt current) : deletedAt ≤ current := by
  induction trace with
  | refl => exact le_rfl
  | tail _ step ih =>
    obtain ⟨base, ok⟩ := step
    have advance := ((checked_record_write _ base _).mp ok).2
    apply ih.trans
    simp
    omega

theorem stale_after_writes {deletedAt current base proposed : U64}
    (trace : Relation.ReflTransGen Written deletedAt current) (stale : base < deletedAt) :
    p4_check_record_write current base proposed = pure (.inr .VersionConflict) :=
  stale_write_cannot_revive _ _ _ _ (deleted_version_retained trace) stale

theorem record_domain_iff (kind : RecordKindP4) (deletion : Bool) :
    p4_record_domain_matches kind deletion = pure true ↔
      (deletion = true ↔ kind = .Tombstone) := by
  cases kind <;> cases deletion <;> simp [p4_record_domain_matches, p4_is_tombstone]

theorem record_acceptance (seen deleted ver : U64) (kind : RecordKindP4) (next : U64) :
    p4_record_version seen deleted ver kind = pure (.inl next) ↔
      seen ≤ ver ∧ deleted ≤ ver ∧
      ((kind = .Tombstone ∧ ver = next) ∨ (kind ≠ .Tombstone ∧ ver ≠ deleted ∧ deleted = next)) := by
  cases kind <;> simp [p4_record_version, p4_is_tombstone, ite_eq_iff, not_or, and_assoc]

theorem tombstone_replay (seen deleted : U64) (same : seen = deleted) :
    p4_record_version seen deleted deleted .Tombstone = pure (.inl deleted) :=
  (record_acceptance _ _ _ _ _).mpr ⟨le_of_eq same, le_rfl, .inl ⟨rfl, rfl⟩⟩

/-- Versions of the last accepted record and last accepted deletion for one key. -/
def Observed (old new : U64 × U64) : Prop :=
  ∃ kind, p4_record_version old.1 old.2 new.1 kind = pure (.inl new.2)

theorem observed_deletion_retained {a b : U64 × U64}
    (trace : Relation.ReflTransGen Observed a b) : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  induction trace with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ step ih =>
    obtain ⟨kind, ok⟩ := step
    obtain ⟨v, d, cases⟩ := (record_acceptance _ _ _ _ _).mp ok
    refine ⟨ih.1.trans v, ih.2.trans ?_⟩
    rcases cases with ⟨_, eq⟩ | ⟨_, _, eq⟩
    · exact d.trans (le_of_eq eq)
    · exact le_of_eq eq

theorem no_silent_revival {deletedAt : U64} {current : U64 × U64}
    (history : Relation.ReflTransGen Observed (deletedAt, deletedAt) current)
    (ver : U64) (old : ver ≤ deletedAt) (kind : RecordKindP4) (value : kind ≠ .Tombstone)
    (next : U64) : p4_record_version current.1 current.2 ver kind ≠ pure (.inl next) := by
  intro ok
  obtain ⟨_, ge, cases⟩ := (record_acceptance _ _ _ _ _).mp ok
  have eq := le_antisymm (old.trans (observed_deletion_retained history).2) ge
  exact ((cases.resolve_left (fun h => value h.1)).2.1 eq)

end DropPass
