import PionLean
import PionLean.Sem.Rt
import Pt.DroppassProfile4
/-!
Pure value-level Aeneas/PionLean model of the extracted `droppass_profile4`
members, approvals, and migration pure decision kernels (`Px.DroppassProfile4`).
Every function returns an `Aeneas.Std.Result` over plain values and `Pion.Array`s.
`DropPassProofs.MembersApprovalsRefine` proves via `PionLean.Refine` (`prefine`)
that every extracted `Px.droppass_profile4.*` function refines this model.
-/
open Aeneas
open Aeneas.Std hiding Str
open Result ControlFlow Error Pion
open PionLean.Sem

noncomputable section

set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace droppass_profile4

abbrev Profile4Error := Pt.droppass_profile4.Profile4Error
abbrev MemberRole := Pt.droppass_profile4.MemberRole
abbrev PinnedMemberKey := Pt.droppass_profile4.PinnedMemberKey
abbrev KernelMember := Pt.droppass_profile4.KernelMember
abbrev KernelEpochKeyRef := Pt.droppass_profile4.KernelEpochKeyRef
abbrev KernelBatchRekeyPlan := Pt.droppass_profile4.KernelBatchRekeyPlan
abbrev ApprovalDecisionP4 := Pt.droppass_profile4.ApprovalDecisionP4
abbrev KernelApprovalStatus := Pt.droppass_profile4.KernelApprovalStatus
abbrev KernelApprovalRequest := Pt.droppass_profile4.KernelApprovalRequest
abbrev KernelApprovalState := Pt.droppass_profile4.KernelApprovalState
abbrev LegacyVaultKindP4 := Pt.droppass_profile4.LegacyVaultKindP4
abbrev LegacyRoleP4 := Pt.droppass_profile4.LegacyRoleP4
abbrev LegacyMemberP4 := Pt.droppass_profile4.LegacyMemberP4
abbrev MigratedMemberP4 := Pt.droppass_profile4.MigratedMemberP4
abbrev MigratedRecordState := Pt.droppass_profile4.MigratedRecordState
abbrev MigrationStepP4 := Pt.droppass_profile4.MigrationStepP4
abbrev MigrationStateP4 := Pt.droppass_profile4.MigrationStateP4

def P4K_APPROVAL_MAX_TTL_SECS : Result U64 :=
  ok 86400#u64

def p4k_approval_is_expired (created_at ttl_secs server_now : U64) : Result Bool :=
  ok ((decide (server_now < created_at)) || (decide ((Pion.U64.sub server_now created_at) >= ttl_secs)))

def p4k_str_in_list_loop0.body (n : I32) (xs : Pion.Array Str) (target : Str) (i : I32) :
    Result (ControlFlow I32 (Sum Bool I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get xs i
    if Rt.eq __t_1 target then
      ok (.done (.inl true))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_str_in_list_loop0 (n : I32) (xs : Pion.Array Str) (target : Str) (i : I32) :
    Result (Sum Bool I32) :=
  Aeneas.Std.loop (fun i => p4k_str_in_list_loop0.body n xs target i) i

def p4k_str_in_list (xs : Pion.Array Str) (target : Str) : Result Bool := do
  let n ← Pion.Array.length xs
  let i := 0#i32
  let __s ← p4k_str_in_list_loop0 n xs target i
  match __s with
  | .inl r => ok r
  | .inr _ => ok false

def p4k_is_terminal_approval_status (status : KernelApprovalStatus) : Result Bool :=
  ok (!Rt.eq status .Pending)

def p4k_find_member_index_loop0.body (n : I32) (members : Pion.Array KernelMember) (sub : Str) (i : I32) :
    Result (ControlFlow I32 (Sum I32 I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get members i
    if Rt.eq __t_1.sub sub then
      ok (.done (.inl i))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_find_member_index_loop0 (n : I32) (members : Pion.Array KernelMember) (sub : Str) (i : I32) :
    Result (Sum I32 I32) :=
  Aeneas.Std.loop (fun i => p4k_find_member_index_loop0.body n members sub i) i

def p4k_find_member_index (members : Pion.Array KernelMember) (sub : Str) : Result I32 := do
  let n ← Pion.Array.length members
  let i := 0#i32
  let __s ← p4k_find_member_index_loop0 n members sub i
  match __s with
  | .inl r => ok r
  | .inr _ => ok (-1)#i32

def p4k_find_pin_index_loop0.body (n : I32) (pins : Pion.Array PinnedMemberKey) (sub : Str) (i : I32) :
    Result (ControlFlow I32 (Sum I32 I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get pins i
    if Rt.eq __t_1.sub sub then
      ok (.done (.inl i))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_find_pin_index_loop0 (n : I32) (pins : Pion.Array PinnedMemberKey) (sub : Str) (i : I32) :
    Result (Sum I32 I32) :=
  Aeneas.Std.loop (fun i => p4k_find_pin_index_loop0.body n pins sub i) i

def p4k_find_pin_index (pins : Pion.Array PinnedMemberKey) (sub : Str) : Result I32 := do
  let n ← Pion.Array.length pins
  let i := 0#i32
  let __s ← p4k_find_pin_index_loop0 n pins sub i
  match __s with
  | .inl r => ok r
  | .inr _ => ok (-1)#i32

def p4k_pin_matches (pin : PinnedMemberKey) (enc_hash sign_hash rec_hash : Str) (key_version : U64) : Result Bool :=
  ok ((((Rt.eq pin.enc_pk_hash enc_hash) && (Rt.eq pin.sign_pk_hash sign_hash)) && (Rt.eq pin.recovery_sign_pk_hash rec_hash)) && (pin.key_version == key_version))

def p4k_find_epoch_key_exact_loop0.body (n : I32) (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) (boxed_hash : Str) (i : I32) :
    Result (ControlFlow I32 (Sum I32 I32)) := do
  if i < n then
    let k ← Pion.Array.get keys i
    if (((Rt.eq k.sub sub) && (k.epoch == epoch)) && (Rt.eq k.boxed_hash boxed_hash)) then
      ok (.done (.inl i))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_find_epoch_key_exact_loop0 (n : I32) (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) (boxed_hash : Str) (i : I32) :
    Result (Sum I32 I32) :=
  Aeneas.Std.loop (fun i => p4k_find_epoch_key_exact_loop0.body n keys sub epoch boxed_hash i) i

def p4k_find_epoch_key_exact (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) (boxed_hash : Str) : Result I32 := do
  let n ← Pion.Array.length keys
  let i := 0#i32
  let __s ← p4k_find_epoch_key_exact_loop0 n keys sub epoch boxed_hash i
  match __s with
  | .inl r => ok r
  | .inr _ => ok (-1)#i32

def p4k_has_epoch_key_for_sub_epoch_loop0.body (n : I32) (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) (i : I32) :
    Result (ControlFlow I32 (Sum Bool I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get keys i
    let __t_3 ← if Rt.eq __t_1.sub sub then do
        let __t_2 ← Pion.Array.get keys i
        ok (__t_2.epoch == epoch)
      else
        ok false
    if __t_3 then
      ok (.done (.inl true))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_has_epoch_key_for_sub_epoch_loop0 (n : I32) (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) (i : I32) :
    Result (Sum Bool I32) :=
  Aeneas.Std.loop (fun i => p4k_has_epoch_key_for_sub_epoch_loop0.body n keys sub epoch i) i

def p4k_has_epoch_key_for_sub_epoch (keys : Pion.Array KernelEpochKeyRef) (sub : Str) (epoch : U64) : Result Bool := do
  let n ← Pion.Array.length keys
  let i := 0#i32
  let __s ← p4k_has_epoch_key_for_sub_epoch_loop0 n keys sub epoch i
  match __s with
  | .inl r => ok r
  | .inr _ => ok false

def p4k_count_owners_loop0.body (n : I32) (members : Pion.Array KernelMember) (i count : I32) :
    Result (ControlFlow (I32 × I32) (I32 × I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get members i
    let count1 := if Rt.eq __t_1.role .Owner then Pion.I32.add count 1#i32 else count
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (i1, count1))
  else
    ok (.done (i, count))

def p4k_count_owners_loop0 (n : I32) (members : Pion.Array KernelMember) (i count : I32) :
    Result (I32 × I32) :=
  Aeneas.Std.loop (fun (i, count) => p4k_count_owners_loop0.body n members i count) (i, count)

def p4k_count_owners (members : Pion.Array KernelMember) : Result I32 := do
  let n ← Pion.Array.length members
  let i := 0#i32
  let count := 0#i32
  let (_, count1) ← p4k_count_owners_loop0 n members i count
  ok count1

def p4k_legacy_vault_kind_tag (kind : LegacyVaultKindP4) : Result I32 :=
  match kind with
  | .Personal => ok 0#i32
  | .Workspace => ok 1#i32
  | .Shared => ok 2#i32

def p4k_merge_migrated_record (has_existing : Bool) (cur incoming : MigratedRecordState) (incoming_id_valid : Bool) :
    Result (Pion.Res MigratedRecordState Profile4Error) := do
  if (!incoming_id_valid) || (incoming.ver == 0#u64) then
    ok (.Err .InvalidFormat)
  else if !has_existing then
    ok (.Ok incoming)
  else if !Rt.eq cur.item_id incoming.item_id then
    ok (.Err .InvalidFormat)
  else if cur.is_tombstone && decide (cur.ver >= incoming.ver) then
    ok (.Ok cur)
  else if incoming.is_tombstone && decide (incoming.ver >= cur.ver) then
    ok (.Ok incoming)
  else
    ok (if decide (incoming.ver > cur.ver) then .Ok incoming else .Ok cur)

def migration_step_index (step : MigrationStepP4) : Result I32 :=
  match step with
  | .NotStarted => ok 0#i32
  | .ShadowSnapshot => ok 1#i32
  | .DeterministicIdMap => ok 2#i32
  | .DualWriteShadow => ok 3#i32
  | .ParityVerify => ok 4#i32
  | .CutoverHead => ok 5#i32
  | .Completed => ok 6#i32

def p4_advance_migration (state : MigrationStateP4) (target : MigrationStepP4) :
    Result (Pion.Res MigrationStateP4 Profile4Error) := do
  let __t := (state.step, target)
  match __t with
  | (.NotStarted, .ShadowSnapshot) =>
    ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | (.ShadowSnapshot, .DeterministicIdMap) =>
    if decide (state.total_items < 0#i32) then
      ok (.Err .InvalidTransition)
    else
      ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | (.DeterministicIdMap, .DualWriteShadow) =>
    if state.mapped_items != state.total_items then
      ok (.Err .InvalidTransition)
    else
      ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | (.DualWriteShadow, .ParityVerify) =>
    ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | (.ParityVerify, .CutoverHead) =>
    if (state.verified_items != state.total_items) || (state.mismatches != 0#i32) then
      ok (.Err .InvalidTransition)
    else
      ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | (.CutoverHead, .Completed) =>
    ok (.Ok (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved))
  | _ => ok (.Err .InvalidTransition)

def p4k_legacy_role_rank (r : LegacyRoleP4) : Result I32 :=
  match r with
  | .LegacyViewer => ok 0#i32
  | .LegacyEditor => ok 1#i32
  | .LegacyAdmin => ok 2#i32
  | .LegacyOwner => ok 3#i32

def p4k_member_role_rank (r : MemberRole) : Result I32 :=
  match r with
  | .Member => ok 0#i32
  | .Admin => ok 1#i32
  | .Owner => ok 2#i32

def p4k_map_legacy_role (r : LegacyRoleP4) : Result MemberRole :=
  match r with
  | .LegacyOwner => ok .Owner
  | .LegacyAdmin => ok .Admin
  | .LegacyEditor => ok .Member
  | .LegacyViewer => ok .Member

def p4k_migrated_member_exists_loop0.body (n : I32) (members : Pion.Array MigratedMemberP4) (sub : Str) (i : I32) :
    Result (ControlFlow I32 (Sum Bool I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get members i
    if Rt.eq __t_1.sub sub then
      ok (.done (.inl true))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_migrated_member_exists_loop0 (n : I32) (members : Pion.Array MigratedMemberP4) (sub : Str) (i : I32) :
    Result (Sum Bool I32) :=
  Aeneas.Std.loop (fun i => p4k_migrated_member_exists_loop0.body n members sub i) i

def p4k_migrated_member_exists (members : Pion.Array MigratedMemberP4) (sub : Str) : Result Bool := do
  let n ← Pion.Array.length members
  let i := 0#i32
  let __s ← p4k_migrated_member_exists_loop0 n members sub i
  match __s with
  | .inl r => ok r
  | .inr _ => ok false

def p4k_approval_ttl_valid (ttl_secs : U64) : Result Bool := do
  if decide (ttl_secs >= 1#u64) then
    let r1 ← P4K_APPROVAL_MAX_TTL_SECS
    ok (decide (ttl_secs <= r1))
  else
    ok false

def p4k_verify_key_pin_tail
    (pins : Pion.Array PinnedMemberKey) (m_idx : I32)
    (sub enc_hash sign_hash rec_hash : Str) (key_version : U64) (recovery_endorsed : Bool) :
    Result (Pion.Res Bool Profile4Error) := do
  let p_idx ← p4k_find_pin_index pins sub
  if decide (p_idx >= 0#i32) then
    let pin ← Pion.Array.get pins p_idx
    if recovery_endorsed then
      if decide (key_version <= pin.key_version) then
        ok (.Err .RollbackDetected)
      else
        ok (.Ok false)
    else
      if decide (key_version < pin.key_version) then
        ok (.Err .RollbackDetected)
      else
        let __t_4 ← p4k_pin_matches pin enc_hash sign_hash rec_hash key_version
        if !__t_4 then
          ok (.Err (.PinnedKeyMismatch sub))
        else
          ok (.Ok false)
  else if decide (m_idx >= 0#i32) then
    ok (.Ok false)
  else
    ok (.Ok true)

def p4k_verify_key_against_pins_and_members
    (members : Pion.Array KernelMember) (pins : Pion.Array PinnedMemberKey)
    (sub enc_hash sign_hash rec_hash : Str) (key_version : U64) (recovery_endorsed : Bool) :
    Result (Pion.Res Bool Profile4Error) := do
  if key_version == 0#u64 then
    ok (.Err .InvalidFormat)
  else
    let m_idx ← p4k_find_member_index members sub
    if decide (m_idx >= 0#i32) then
      let m ← Pion.Array.get members m_idx
      if recovery_endorsed then
        if decide (key_version <= m.key_version) then
          ok (.Err .RollbackDetected)
        else
          p4k_verify_key_pin_tail pins m_idx sub enc_hash sign_hash rec_hash key_version recovery_endorsed
      else
        if decide (key_version < m.key_version) then
          ok (.Err .RollbackDetected)
        else
          let same := ((((Rt.eq m.enc_pk_hash enc_hash) && (Rt.eq m.sign_pk_hash sign_hash)) && (Rt.eq m.recovery_sign_pk_hash rec_hash)) && (m.key_version == key_version))
          if !same then
            ok (.Err (.PinnedKeyMismatch sub))
          else
            p4k_verify_key_pin_tail pins m_idx sub enc_hash sign_hash rec_hash key_version recovery_endorsed
    else
      p4k_verify_key_pin_tail pins m_idx sub enc_hash sign_hash rec_hash key_version recovery_endorsed

def p4k_all_members_strictly_pinned_loop0.body
    (n : I32) (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember) (i : I32) :
    Result (ControlFlow I32 (Sum (Pion.Res Unit Profile4Error) I32)) := do
  if i < n then
    let m ← Pion.Array.get members i
    let p_idx ← p4k_find_pin_index pins m.sub
    if decide (p_idx < 0#i32) then
      ok (.done (.inl (.Err (.PinnedKeyMismatch m.sub))))
    else
      let pin ← Pion.Array.get pins p_idx
      let __t_4 ← p4k_pin_matches pin m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash m.key_version
      if !__t_4 then
        ok (.done (.inl (.Err (.PinnedKeyMismatch m.sub))))
      else
        let i1 := Pion.I32.add i 1#i32
        ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_all_members_strictly_pinned_loop0
    (n : I32) (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember) (i : I32) :
    Result (Sum (Pion.Res Unit Profile4Error) I32) :=
  Aeneas.Std.loop (fun i => p4k_all_members_strictly_pinned_loop0.body n pins members i) i

def p4k_all_members_strictly_pinned
    (pins : Pion.Array PinnedMemberKey) (members : Pion.Array KernelMember) :
    Result (Pion.Res Unit Profile4Error) := do
  let n ← Pion.Array.length members
  let i := 0#i32
  let __s ← p4k_all_members_strictly_pinned_loop0 n pins members i
  match __s with
  | .inl r => ok r
  | .inr _ => ok (.Ok ())

def p4k_all_subs_in_members_loop0.body
    (n : I32) (needles haystack : Pion.Array KernelMember) (i : I32) :
    Result (ControlFlow I32 (Sum Bool I32)) := do
  if i < n then
    let __t_1 ← Pion.Array.get needles i
    let idx ← p4k_find_member_index haystack __t_1.sub
    if decide (idx < 0#i32) then
      ok (.done (.inl false))
    else
      let i1 := Pion.I32.add i 1#i32
      ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_all_subs_in_members_loop0
    (n : I32) (needles haystack : Pion.Array KernelMember) (i : I32) :
    Result (Sum Bool I32) :=
  Aeneas.Std.loop (fun i => p4k_all_subs_in_members_loop0.body n needles haystack i) i

def p4k_all_subs_in_members
    (needles haystack : Pion.Array KernelMember) :
    Result Bool := do
  let n ← Pion.Array.length needles
  let i := 0#i32
  let __s ← p4k_all_subs_in_members_loop0 n needles haystack i
  match __s with
  | .inl r => ok r
  | .inr _ => ok true

def p4k_verify_self_rotation_loop0.body
    (pn : I32) (next_epoch : U64) (prev_members next_members : Pion.Array KernelMember)
    (next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (i : I32) :
    Result (ControlFlow I32 (Sum (Pion.Res Unit Profile4Error) I32)) := do
  if i < pn then
    let pm ← Pion.Array.get prev_members i
    let n_idx ← p4k_find_member_index next_members pm.sub
    if decide (n_idx < 0#i32) then
      ok (.done (.inl (.Err .Unauthorized)))
    else
      let nm ← Pion.Array.get next_members n_idx
      if !Rt.eq nm.role pm.role then
        ok (.done (.inl (.Err .Unauthorized)))
      else
        if Rt.eq pm.sub actor_sub then
          if decide (nm.key_version <= pm.key_version) then
            ok (.done (.inl (.Err .RollbackDetected)))
          else
            let __t_6 ← p4k_has_epoch_key_for_sub_epoch next_epoch_keys nm.sub next_epoch
            if !__t_6 then
              ok (.done (.inl (.Err .InvalidFormat)))
            else
              let i1 := Pion.I32.add i 1#i32
              ok (.cont i1)
        else
          if ((((!Rt.eq nm.enc_pk_hash pm.enc_pk_hash) || (!Rt.eq nm.sign_pk_hash pm.sign_pk_hash)) || (!Rt.eq nm.recovery_sign_pk_hash pm.recovery_sign_pk_hash)) || (nm.key_version != pm.key_version)) then
            ok (.done (.inl (.Err .Unauthorized)))
          else
            let __t_6 ← p4k_has_epoch_key_for_sub_epoch next_epoch_keys nm.sub next_epoch
            if !__t_6 then
              ok (.done (.inl (.Err .InvalidFormat)))
            else
              let i1 := Pion.I32.add i 1#i32
              ok (.cont i1)
  else
    ok (.done (.inr i))

def p4k_verify_self_rotation_loop0
    (pn : I32) (next_epoch : U64) (prev_members next_members : Pion.Array KernelMember)
    (next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (i : I32) :
    Result (Sum (Pion.Res Unit Profile4Error) I32) :=
  Aeneas.Std.loop (fun i => p4k_verify_self_rotation_loop0.body pn next_epoch prev_members next_members next_epoch_keys actor_sub i) i

def p4k_verify_self_rotation_loop1.body
    (pekn : I32) (prev_epoch min_retained_epoch : U64)
    (prev_epoch_keys next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (j : I32) :
    Result (ControlFlow I32 (Sum (Pion.Res Unit Profile4Error) I32)) := do
  if j < pekn then
    let pek ← Pion.Array.get prev_epoch_keys j
    if (((!Rt.eq pek.sub actor_sub) && decide (pek.epoch >= min_retained_epoch)) && decide (pek.epoch <= prev_epoch)) then
      let __t_9 ← p4k_find_epoch_key_exact next_epoch_keys pek.sub pek.epoch pek.boxed_hash
      if decide (__t_9 < 0#i32) then
        ok (.done (.inl (.Err .Unauthorized)))
      else
        let j1 := Pion.I32.add j 1#i32
        ok (.cont j1)
    else
      let j1 := Pion.I32.add j 1#i32
      ok (.cont j1)
  else
    ok (.done (.inr j))

def p4k_verify_self_rotation_loop1
    (pekn : I32) (prev_epoch min_retained_epoch : U64)
    (prev_epoch_keys next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (j : I32) :
    Result (Sum (Pion.Res Unit Profile4Error) I32) :=
  Aeneas.Std.loop (fun j => p4k_verify_self_rotation_loop1.body pekn prev_epoch min_retained_epoch prev_epoch_keys next_epoch_keys actor_sub j) j

def p4k_verify_self_rotation_loop2.body
    (nekn : I32) (prev_epoch next_epoch min_retained_epoch : U64)
    (next_members : Pion.Array KernelMember)
    (prev_epoch_keys next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (k : I32) :
    Result (ControlFlow I32 (Sum (Pion.Res Unit Profile4Error) I32)) := do
  if k < nekn then
    let nek ← Pion.Array.get next_epoch_keys k
    if decide (nek.epoch < min_retained_epoch) || decide (nek.epoch > next_epoch) then
      ok (.done (.inl (.Err .StaleEpoch)))
    else
      let __t_12 ← p4k_find_member_index next_members nek.sub
      if decide (__t_12 < 0#i32) then
        ok (.done (.inl (.Err .Unauthorized)))
      else
        if (!Rt.eq nek.sub actor_sub) && decide (nek.epoch <= prev_epoch) then
          let __t_13 ← p4k_find_epoch_key_exact prev_epoch_keys nek.sub nek.epoch nek.boxed_hash
          if decide (__t_13 < 0#i32) then
            ok (.done (.inl (.Err .Unauthorized)))
          else
            let k1 := Pion.I32.add k 1#i32
            ok (.cont k1)
        else
          let k1 := Pion.I32.add k 1#i32
          ok (.cont k1)
  else
    ok (.done (.inr k))

def p4k_verify_self_rotation_loop2
    (nekn : I32) (prev_epoch next_epoch min_retained_epoch : U64)
    (next_members : Pion.Array KernelMember)
    (prev_epoch_keys next_epoch_keys : Pion.Array KernelEpochKeyRef) (actor_sub : Str) (k : I32) :
    Result (Sum (Pion.Res Unit Profile4Error) I32) :=
  Aeneas.Std.loop (fun k => p4k_verify_self_rotation_loop2.body nekn prev_epoch next_epoch min_retained_epoch next_members prev_epoch_keys next_epoch_keys actor_sub k) k

def p4k_verify_self_rotation_transition
    (prev_epoch next_epoch min_retained_epoch : U64)
    (prev_members next_members : Pion.Array KernelMember)
    (prev_epoch_keys next_epoch_keys : Pion.Array KernelEpochKeyRef)
    (actor_sub rotated_sub : Str) (rotation_proof_valid : Bool) :
    Result (Pion.Res Unit Profile4Error) := do
  if (!rotation_proof_valid) || (!Rt.eq rotated_sub actor_sub) then
    ok (.Err .Unauthorized)
  else if (prev_epoch == 18446744073709551615#u64) || (next_epoch != Pion.U64.add prev_epoch 1#u64) then
    ok (.Err .StaleEpoch)
  else if (min_retained_epoch == 0#u64) || decide (min_retained_epoch > next_epoch) then
    ok (.Err .InvalidFormat)
  else
    let pn ← Pion.Array.length prev_members
    let nn ← Pion.Array.length next_members
    if pn != nn then
      ok (.Err .Unauthorized)
    else
      let __t_2 ← p4k_all_subs_in_members next_members prev_members
      if !__t_2 then
        ok (.Err .Unauthorized)
      else
        let __s0 ← p4k_verify_self_rotation_loop0 pn next_epoch prev_members next_members next_epoch_keys actor_sub 0#i32
        match __s0 with
        | .inl r => ok r
        | .inr _ =>
          let pekn ← Pion.Array.length prev_epoch_keys
          let __s1 ← p4k_verify_self_rotation_loop1 pekn prev_epoch min_retained_epoch prev_epoch_keys next_epoch_keys actor_sub 0#i32
          match __s1 with
          | .inl r => ok r
          | .inr _ =>
            let nekn ← Pion.Array.length next_epoch_keys
            let __s2 ← p4k_verify_self_rotation_loop2 nekn prev_epoch next_epoch min_retained_epoch next_members prev_epoch_keys next_epoch_keys actor_sub 0#i32
            match __s2 with
            | .inl r => ok r
            | .inr _ => ok (.Ok ())

def p4k_change_member_role_loop0.body
    (n : I32) (members : Pion.Array KernelMember) (target_sub : Str) (new_role : MemberRole)
    (out : Pion.Array KernelMember) (i : I32) :
    Result (ControlFlow (Pion.Array KernelMember × I32) (Pion.Array KernelMember × I32)) := do
  if i < n then
    let m ← Pion.Array.get members i
    let out1 := if Rt.eq m.sub target_sub then
      Pion.Array.push out (Pt.droppass_profile4.KernelMember.mk m.sub new_role m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash m.key_version)
    else
      Pion.Array.push out m
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (out1, i1))
  else
    ok (.done (out, i))

def p4k_change_member_role_loop0
    (n : I32) (members : Pion.Array KernelMember) (target_sub : Str) (new_role : MemberRole)
    (out : Pion.Array KernelMember) (i : I32) :
    Result (Pion.Array KernelMember × I32) :=
  Aeneas.Std.loop (fun (out, i) => p4k_change_member_role_loop0.body n members target_sub new_role out i) (out, i)

def p4k_change_member_role
    (members : Pion.Array KernelMember) (actor_sub target_sub : Str) (new_role : MemberRole) :
    Result (Pion.Res (Pion.Array KernelMember) Profile4Error) := do
  let actor_idx ← p4k_find_member_index members actor_sub
  if decide (actor_idx < 0#i32) then
    ok (.Err .Unauthorized)
  else
    let __t_1 ← Pion.Array.get members actor_idx
    let actor_role := __t_1.role
    if Rt.eq actor_role .Member then
      ok (.Err .Unauthorized)
    else
      let target_idx ← p4k_find_member_index members target_sub
      if decide (target_idx < 0#i32) then
        ok (.Err .MemberNotFound)
      else
        let __t_3 ← Pion.Array.get members target_idx
        let target_was_owner := Rt.eq __t_3.role .Owner
        if (target_was_owner || Rt.eq new_role .Owner) && (!Rt.eq actor_role .Owner) then
          ok (.Err .Unauthorized)
        else
          let owner_count ← p4k_count_owners members
          if (target_was_owner && (!Rt.eq new_role .Owner)) && decide (owner_count <= 1#i32) then
            ok (.Err .Unauthorized)
          else
            let out := (Pion.Array.ofList [] : Pion.Array KernelMember)
            let n ← Pion.Array.length members
            let i := 0#i32
            let (out1, _) ← p4k_change_member_role_loop0 n members target_sub new_role out i
            ok (.Ok out1)

def p4k_mark_member_departed_loop0.body
    (pn : I32) (pending_removals : Pion.Array Str) (next_pending : Pion.Array Str) (i : I32) :
    Result (ControlFlow (Pion.Array Str × I32) (Pion.Array Str × I32)) := do
  if i < pn then
    let __t_2 ← Pion.Array.get pending_removals i
    let next_pending1 := Pion.Array.push next_pending __t_2
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (next_pending1, i1))
  else
    ok (.done (next_pending, i))

def p4k_mark_member_departed_loop0
    (pn : I32) (pending_removals : Pion.Array Str) (next_pending : Pion.Array Str) (i : I32) :
    Result (Pion.Array Str × I32) :=
  Aeneas.Std.loop (fun (np, i) => p4k_mark_member_departed_loop0.body pn pending_removals np i) (next_pending, i)

def p4k_mark_member_departed_loop1.body
    (kn : I32) (pins : Pion.Array PinnedMemberKey) (departed_sub : Str)
    (next_pins : Pion.Array PinnedMemberKey) (j : I32) (pin_found : Bool) :
    Result (ControlFlow (Pion.Array PinnedMemberKey × I32 × Bool) (Pion.Array PinnedMemberKey × I32 × Bool)) := do
  if j < kn then
    let p ← Pion.Array.get pins j
    let pin_found1 := if Rt.eq p.sub departed_sub then true else pin_found
    let next_pins1 := Pion.Array.push next_pins p
    let j1 := Pion.I32.add j 1#i32
    ok (.cont (next_pins1, j1, pin_found1))
  else
    ok (.done (next_pins, j, pin_found))

def p4k_mark_member_departed_loop1
    (kn : I32) (pins : Pion.Array PinnedMemberKey) (departed_sub : Str)
    (next_pins : Pion.Array PinnedMemberKey) (j : I32) (pin_found : Bool) :
    Result (Pion.Array PinnedMemberKey × I32 × Bool) :=
  Aeneas.Std.loop (fun (np, j, pf) => p4k_mark_member_departed_loop1.body kn pins departed_sub np j pf) (next_pins, j, pin_found)

def p4k_mark_member_departed
    (members : Pion.Array KernelMember) (pending_removals : Pion.Array Str)
    (pins : Pion.Array PinnedMemberKey) (rekey_pending : Bool) (departed_sub : Str) :
    Result (Pion.Array Str × Pion.Array PinnedMemberKey × Bool) := do
  let m_idx ← p4k_find_member_index members departed_sub
  if decide (m_idx < 0#i32) then
    ok (pending_removals, pins, rekey_pending)
  else
    let next_pending := (Pion.Array.ofList [] : Pion.Array Str)
    let pn ← Pion.Array.length pending_removals
    let i := 0#i32
    let (next_pending1, _) ← p4k_mark_member_departed_loop0 pn pending_removals next_pending i
    let __t_3 ← p4k_str_in_list pending_removals departed_sub
    let next_pending2 := if !__t_3 then Pion.Array.push next_pending1 departed_sub else next_pending1
    let m ← Pion.Array.get members m_idx
    let next_pins := (Pion.Array.ofList [] : Pion.Array PinnedMemberKey)
    let kn ← Pion.Array.length pins
    let j := 0#i32
    let pin_found := false
    let (next_pins1, _, pin_found1) ← p4k_mark_member_departed_loop1 kn pins departed_sub next_pins j pin_found
    let next_pins2 := if !pin_found1 then
      Pion.Array.push next_pins1 (Pt.droppass_profile4.PinnedMemberKey.mk m.sub m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash m.key_version)
    else
      next_pins1
    ok (next_pending2, next_pins2, true)

def p4k_push_i32_loop.body (n : I32) (src : Pion.Array I32) (out : Pion.Array I32) (i : I32) :
    Result (ControlFlow (Pion.Array I32 × I32) (Pion.Array I32 × I32)) := do
  if i < n then
    let v ← Pion.Array.get src i
    let out1 := Pion.Array.push out v
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (out1, i1))
  else
    ok (.done (out, i))

def p4k_push_i32_loop (n : I32) (src : Pion.Array I32) (out : Pion.Array I32) (i : I32) :
    Result (Pion.Array I32 × I32) :=
  Aeneas.Std.loop (fun (out, i) => p4k_push_i32_loop.body n src out i) (out, i)

def p4k_encode_tagged_id_preimage
    (kind : LegacyVaultKindP4) (ws vault item : Pion.Array I32) :
    Result (Pion.Array I32) := do
  let out := (Pion.Array.ofList [] : Pion.Array I32)
  let __t ← p4k_legacy_vault_kind_tag kind
  let out1 := Pion.Array.push out __t
  let wn ← Pion.Array.length ws
  let out2 := Pion.Array.push out1 wn
  let (out3, _) ← p4k_push_i32_loop wn ws out2 0#i32
  let vn ← Pion.Array.length vault
  let out4 := Pion.Array.push out3 vn
  let (out5, _) ← p4k_push_i32_loop vn vault out4 0#i32
  let itn ← Pion.Array.length item
  let out6 := Pion.Array.push out5 itn
  let (out7, _) ← p4k_push_i32_loop itn item out6 0#i32
  ok out7

def p4k_migrate_members_loop0.body
    (n : I32) (legacy_members : Pion.Array LegacyMemberP4) (selected_subs : Pion.Array Str)
    (out : Pion.Array MigratedMemberP4) (has_owner : Bool) (i : I32) :
    Result (ControlFlow (Pion.Array MigratedMemberP4 × Bool × I32) (Pion.Array MigratedMemberP4 × Bool × I32)) := do
  if i < n then
    let m ← Pion.Array.get legacy_members i
    let __t_3 ← p4k_str_in_list selected_subs m.sub
    let __t_5 ← if __t_3 then do
        let __t_4 ← p4k_migrated_member_exists out m.sub
        ok (!__t_4)
      else ok false
    let (out1, has_owner1) ← if __t_5 then do
        let mapped ← p4k_map_legacy_role m.legacy_role
        let ho := if Rt.eq mapped .Owner then true else has_owner
        ok (Pion.Array.push out (Pt.droppass_profile4.MigratedMemberP4.mk m.sub mapped), ho)
      else
        ok (out, has_owner)
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (out1, has_owner1, i1))
  else
    ok (.done (out, has_owner, i))

def p4k_migrate_members_loop0
    (n : I32) (legacy_members : Pion.Array LegacyMemberP4) (selected_subs : Pion.Array Str)
    (out : Pion.Array MigratedMemberP4) (has_owner : Bool) (i : I32) :
    Result (Pion.Array MigratedMemberP4 × Bool × I32) :=
  Aeneas.Std.loop (fun (out, ho, i) => p4k_migrate_members_loop0.body n legacy_members selected_subs out ho i) (out, has_owner, i)

def p4k_migrate_members_tail
    (n : I32) (legacy_members : Pion.Array LegacyMemberP4) (selected_subs : Pion.Array Str) :
    Result (Pion.Res (Pion.Array MigratedMemberP4) Profile4Error) := do
  let out := (Pion.Array.ofList [] : Pion.Array MigratedMemberP4)
  let has_owner := false
  let i := 0#i32
  let (out1, has_owner1, _) ← p4k_migrate_members_loop0 n legacy_members selected_subs out has_owner i
  let fail_empty ← if !has_owner1 then
      ok true
    else do
      let __t_7 ← Pion.Array.length out1
      ok (__t_7 == 0#i32)
  if fail_empty then
    ok (.Err .Unauthorized)
  else
    ok (.Ok out1)

def p4k_migrate_members
    (kind : LegacyVaultKindP4) (legacy_members : Pion.Array LegacyMemberP4) (selected_subs : Pion.Array Str) :
    Result (Pion.Res (Pion.Array MigratedMemberP4) Profile4Error) := do
  let n ← Pion.Array.length legacy_members
  if Rt.eq kind .Personal then
    if n != 1#i32 then
      ok (.Err .Unauthorized)
    else
      let __t_1 ← Pion.Array.get legacy_members 0#i32
      if !Rt.eq __t_1.legacy_role .LegacyOwner then
        ok (.Err .Unauthorized)
      else
        p4k_migrate_members_tail n legacy_members selected_subs
  else
    p4k_migrate_members_tail n legacy_members selected_subs

def p4k_submit_approval
    (req : KernelApprovalRequest) (server_now : U64) (revoked_callers revoked_grants : Pion.Array Str) :
    Result (Pion.Res KernelApprovalState Profile4Error) := do
  let __t ← p4k_approval_ttl_valid req.ttl_secs
  if !__t then
    ok (.Err .InvalidFormat)
  else
    let __t_1 ← p4k_approval_is_expired req.created_at req.ttl_secs server_now
    if __t_1 then
      ok (.Err .RequestExpired)
    else if !req.eph_is_memory_only then
      ok (.Err .InvalidFormat)
    else if (Rt.eq req.req_eph_pk_hash (Str.lit "")) || (Rt.eq req.req_eph_pk_hash req.caller_disk_pk_hash) then
      ok (.Err .InvalidKey)
    else if !req.caller_registered then
      ok (.Err .Unauthorized)
    else if !req.caller_sig_valid then
      ok (.Err .InvalidSignature)
    else
      let __t_2 ← p4k_str_in_list revoked_callers req.caller_id
      if __t_2 then
        ok (.Err .Unauthorized)
      else
        if req.has_plugin_grant then
          if Rt.eq req.plugin_grant_id (Str.lit "") then
            ok (.Err .InvalidFormat)
          else
            let __t_3 ← p4k_str_in_list revoked_grants req.plugin_grant_id
            if __t_3 then
              ok (.Err .Unauthorized)
            else
              ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk
                req.req_id req.vault_id req.caller_id req.has_plugin_grant req.plugin_grant_id
                req.created_at req.ttl_secs .Pending (Str.lit "")))
        else
          ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk
            req.req_id req.vault_id req.caller_id req.has_plugin_grant req.plugin_grant_id
            req.created_at req.ttl_secs .Pending (Str.lit "")))

def p4k_decide_approval_cas
    (state : KernelApprovalState) (req : KernelApprovalRequest)
    (decision : ApprovalDecisionP4) (decided_by : Str) (server_now : U64)
    (approver_sig_valid : Bool) (revoked_callers revoked_grants : Pion.Array Str) :
    Result (Pion.Res KernelApprovalState Profile4Error) := do
  if !Rt.eq state.status .Pending then
    ok (.Err .AlreadyDecided)
  else if ((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id) then
    ok (.Err .InvalidFormat)
  else
    let __t ← p4k_approval_ttl_valid state.ttl_secs
    if !__t then
      ok (.Err .InvalidFormat)
    else
      let expired ← p4k_approval_is_expired state.created_at state.ttl_secs server_now
      match decision with
      | .Expired =>
        if !expired then
          ok (.Err .InvalidTransition)
        else
          ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs .Expired (Str.lit "")))
      | .Cancelled =>
        if expired then
          ok (.Err .RequestExpired)
        else if (!req.caller_sig_valid) && (!approver_sig_valid) then
          ok (.Err .InvalidSignature)
        else
          ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs .Cancelled decided_by))
      | .Denied =>
        if expired then
          ok (.Err .RequestExpired)
        else if !approver_sig_valid then
          ok (.Err .InvalidSignature)
        else
          ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs .Denied decided_by))
      | .Approved =>
        if expired then
          ok (.Err .RequestExpired)
        else if !req.eph_is_memory_only then
          ok (.Err .InvalidFormat)
        else if (Rt.eq req.req_eph_pk_hash (Str.lit "")) || (Rt.eq req.req_eph_pk_hash req.caller_disk_pk_hash) then
          ok (.Err .InvalidKey)
        else if !req.caller_registered then
          ok (.Err .Unauthorized)
        else if (!req.caller_sig_valid) || (!approver_sig_valid) then
          ok (.Err .InvalidSignature)
        else
          let __t_3 ← p4k_str_in_list revoked_callers state.caller_id
          if __t_3 then
            ok (.Err .Unauthorized)
          else
            if state.has_plugin_grant then
              if Rt.eq state.plugin_grant_id (Str.lit "") then
                ok (.Err .InvalidFormat)
              else
                let __t_4 ← p4k_str_in_list revoked_grants state.plugin_grant_id
                if __t_4 then
                  ok (.Err .Unauthorized)
                else
                  ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs .Approved decided_by))
            else
              ok (.Ok (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs .Approved decided_by))

def p4k_batch_rekey_loop0.body
    (n : I32) (members : Pion.Array KernelMember) (pending_removals extra_removals : Pion.Array Str) (actor_sub : Str)
    (survivors : Pion.Array KernelMember) (removed_any extra_removed_owner : Bool)
    (surviving_owners surviving_admins : I32) (actor_found : Bool) (actor_role : MemberRole) (i : I32) :
    Result (ControlFlow
      (Pion.Array KernelMember × Bool × Bool × I32 × I32 × Bool × MemberRole × I32)
      (Pion.Array KernelMember × Bool × Bool × I32 × I32 × Bool × MemberRole × I32)) := do
  if i < n then
    let m ← Pion.Array.get members i
    let in_pending ← p4k_str_in_list pending_removals m.sub
    let in_extra ← p4k_str_in_list extra_removals m.sub
    let (surv1, rem1, exo1, so1, sa1, af1, ar1) ←
      if in_pending || in_extra then do
        let exo' ← if in_extra && Rt.eq m.role .Owner then ok true else ok extra_removed_owner
        ok (survivors, true, exo', surviving_owners, surviving_admins, actor_found, actor_role)
      else do
        let s' := Pion.Array.push survivors m
        let (so', sa') ←
          if Rt.eq m.role .Owner then
            ok (Pion.I32.add surviving_owners 1#i32, surviving_admins)
          else if Rt.eq m.role .Admin then
            ok (surviving_owners, Pion.I32.add surviving_admins 1#i32)
          else
            ok (surviving_owners, surviving_admins)
        let (af', ar') ← if Rt.eq m.sub actor_sub then ok (true, m.role) else ok (actor_found, actor_role)
        ok (s', removed_any, extra_removed_owner, so', sa', af', ar')
    let i1 := Pion.I32.add i 1#i32
    ok (.cont (surv1, rem1, exo1, so1, sa1, af1, ar1, i1))
  else
    ok (.done (survivors, removed_any, extra_removed_owner, surviving_owners, surviving_admins, actor_found, actor_role, i))

def p4k_batch_rekey_loop0
    (n : I32) (members : Pion.Array KernelMember) (pending_removals extra_removals : Pion.Array Str) (actor_sub : Str)
    (survivors : Pion.Array KernelMember) (removed_any extra_removed_owner : Bool)
    (surviving_owners surviving_admins : I32) (actor_found : Bool) (actor_role : MemberRole) (i : I32) :
    Result (Pion.Array KernelMember × Bool × Bool × I32 × I32 × Bool × MemberRole × I32) :=
  Aeneas.Std.loop
    (fun (s, r, e, so, sa, af, ar, i) => p4k_batch_rekey_loop0.body n members pending_removals extra_removals actor_sub s r e so sa af ar i)
    (survivors, removed_any, extra_removed_owner, surviving_owners, surviving_admins, actor_found, actor_role, i)

def p4k_batch_rekey_loop1.body
    (sn : I32) (survivors : Pion.Array KernelMember) (has_promote : Bool) (promote_owner_sub : Str)
    (final_members : Pion.Array KernelMember) (promo_found : Bool) (final_owners j : I32) :
    Result (ControlFlow
      (Pion.Array KernelMember × Bool × I32 × I32)
      (Pion.Array KernelMember × Bool × I32 × I32)) := do
  if j < sn then
    let s ← Pion.Array.get survivors j
    let (fm1, pf1, fo1) ←
      if has_promote && Rt.eq s.sub promote_owner_sub then
        ok (Pion.Array.push final_members (Pt.droppass_profile4.KernelMember.mk s.sub .Owner s.enc_pk_hash s.sign_pk_hash s.recovery_sign_pk_hash s.key_version),
          true, Pion.I32.add final_owners 1#i32)
      else do
        let fo' ← if Rt.eq s.role .Owner then ok (Pion.I32.add final_owners 1#i32) else ok final_owners
        ok (Pion.Array.push final_members s, promo_found, fo')
    let j1 := Pion.I32.add j 1#i32
    ok (.cont (fm1, pf1, fo1, j1))
  else
    ok (.done (final_members, promo_found, final_owners, j))

def p4k_batch_rekey_loop1
    (sn : I32) (survivors : Pion.Array KernelMember) (has_promote : Bool) (promote_owner_sub : Str)
    (final_members : Pion.Array KernelMember) (promo_found : Bool) (final_owners j : I32) :
    Result (Pion.Array KernelMember × Bool × I32 × I32) :=
  Aeneas.Std.loop
    (fun (fm, pf, fo, j) => p4k_batch_rekey_loop1.body sn survivors has_promote promote_owner_sub fm pf fo j)
    (final_members, promo_found, final_owners, j)

def p4k_batch_rekey_loop2.body
    (ekn : I32) (epoch_keys : Pion.Array KernelEpochKeyRef) (min_retained_epoch key_epoch : U64) (final_members : Pion.Array KernelMember)
    (next_keys : Pion.Array KernelEpochKeyRef) (k : I32) :
    Result (ControlFlow (Pion.Array KernelEpochKeyRef × I32) (Pion.Array KernelEpochKeyRef × I32)) := do
  if k < ekn then
    let wk ← Pion.Array.get epoch_keys k
    let keep ← if decide (wk.epoch >= min_retained_epoch) && decide (wk.epoch <= key_epoch) then do
        let idx ← p4k_find_member_index final_members wk.sub
        ok (decide (idx >= 0#i32))
      else ok false
    let nk1 := if keep then Pion.Array.push next_keys wk else next_keys
    let k1 := Pion.I32.add k 1#i32
    ok (.cont (nk1, k1))
  else
    ok (.done (next_keys, k))

def p4k_batch_rekey_loop2
    (ekn : I32) (epoch_keys : Pion.Array KernelEpochKeyRef) (min_retained_epoch key_epoch : U64) (final_members : Pion.Array KernelMember)
    (next_keys : Pion.Array KernelEpochKeyRef) (k : I32) :
    Result (Pion.Array KernelEpochKeyRef × I32) :=
  Aeneas.Std.loop
    (fun (nk, k) => p4k_batch_rekey_loop2.body ekn epoch_keys min_retained_epoch key_epoch final_members nk k)
    (next_keys, k)

def p4k_batch_rekey_loop3.body
    (fn_len : I32) (final_members : Pion.Array KernelMember) (next_epoch : U64)
    (next_keys : Pion.Array KernelEpochKeyRef) (m_i : I32) :
    Result (ControlFlow (Pion.Array KernelEpochKeyRef × I32) (Pion.Array KernelEpochKeyRef × I32)) := do
  if m_i < fn_len then
    let m ← Pion.Array.get final_members m_i
    let nk1 := Pion.Array.push next_keys (Pt.droppass_profile4.KernelEpochKeyRef.mk m.sub next_epoch (Str.lit ""))
    let mi1 := Pion.I32.add m_i 1#i32
    ok (.cont (nk1, mi1))
  else
    ok (.done (next_keys, m_i))

def p4k_batch_rekey_loop3
    (fn_len : I32) (final_members : Pion.Array KernelMember) (next_epoch : U64)
    (next_keys : Pion.Array KernelEpochKeyRef) (m_i : I32) :
    Result (Pion.Array KernelEpochKeyRef × I32) :=
  Aeneas.Std.loop
    (fun (nk, mi) => p4k_batch_rekey_loop3.body fn_len final_members next_epoch nk mi)
    (next_keys, m_i)

def p4k_batch_remove_and_rekey
    (key_epoch manifest_rev min_retained_epoch : U64)
    (members : Pion.Array KernelMember)
    (pending_removals extra_removals : Pion.Array Str)
    (pins : Pion.Array PinnedMemberKey)
    (epoch_keys : Pion.Array KernelEpochKeyRef)
    (actor_sub : Str) (has_promote : Bool) (promote_owner_sub : Str) :
    Result (Pion.Res (KernelBatchRekeyPlan × Pion.Array KernelMember × Pion.Array KernelEpochKeyRef) Profile4Error) := do
  if (key_epoch == 18446744073709551615#u64) || (manifest_rev == 18446744073709551615#u64) then
    ok (.Err .InvalidTransition)
  else
    let next_epoch := Pion.U64.add key_epoch 1#u64
    let next_rev := Pion.U64.add manifest_rev 1#u64
    if (min_retained_epoch == 0#u64) || decide (min_retained_epoch > next_epoch) then
      ok (.Err .InvalidTransition)
    else
      let n ← Pion.Array.length members
      let (survivors, removed_any, extra_removed_owner, surviving_owners, surviving_admins, actor_found, actor_role, _) ←
        p4k_batch_rekey_loop0 n members pending_removals extra_removals actor_sub
          (Pion.Array.ofList [] : Pion.Array KernelMember) false false 0#i32 0#i32 false .Member 0#i32
      if !removed_any then
        ok (.Err .MemberNotFound)
      else
        let surv_len ← Pion.Array.length survivors
        if surv_len == 0#i32 then
          ok (.Err .Unauthorized)
        else
          let pin_res ← p4k_all_members_strictly_pinned pins survivors
          match pin_res with
          | .Err e => ok (.Err e)
          | .Ok () =>
            if !actor_found then
              ok (.Err .Unauthorized)
            else
              let extra_len ← Pion.Array.length extra_removals
              let extra_err :=
                if decide (extra_len > 0#i32) then
                  Rt.eq actor_role .Member || (Rt.eq actor_role .Admin && extra_removed_owner)
                else false
              if extra_err then
                ok (.Err .Unauthorized)
              else
                let tier_err :=
                  if decide (surviving_owners > 0#i32) then
                    Rt.eq actor_role .Member || has_promote
                  else
                    (decide (surviving_admins > 0#i32) && Rt.eq actor_role .Member) || !has_promote
                if tier_err then
                  ok (.Err .Unauthorized)
                else
                  let sn ← Pion.Array.length survivors
                  let (final_members, promo_found, final_owners, _) ←
                    p4k_batch_rekey_loop1 sn survivors has_promote promote_owner_sub
                      (Pion.Array.ofList [] : Pion.Array KernelMember) false 0#i32 0#i32
                  if has_promote && !promo_found then
                    ok (.Err .MemberNotFound)
                  else if final_owners == 0#i32 then
                    ok (.Err .Unauthorized)
                  else
                    let ekn ← Pion.Array.length epoch_keys
                    let (next_keys1, _) ← p4k_batch_rekey_loop2 ekn epoch_keys min_retained_epoch key_epoch final_members
                      (Pion.Array.ofList [] : Pion.Array KernelEpochKeyRef) 0#i32
                    let fn_len ← Pion.Array.length final_members
                    let (next_keys2, _) ← p4k_batch_rekey_loop3 fn_len final_members next_epoch next_keys1 0#i32
                    ok (.Ok (Pt.droppass_profile4.KernelBatchRekeyPlan.mk next_epoch next_rev false, final_members, next_keys2))

end droppass_profile4
