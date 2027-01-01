import PionLean.Sem.Rt
import Pt.DroppassProfile4

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

def Px.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS : PionM (U64) := do
  pure 86400#u64

def Px.droppass_profile4.p4k_str_in_list (xs : (Arr Str)) (target : Str) : PionM (Bool) := do
  let n : I32 ← Rt.Array.length Str xs
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Str ← Rt.Array.get Str xs i
      if (Rt.eq __t_1 target) then
        return true
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure false

def Px.droppass_profile4.p4k_find_member_index (members : (Arr Pt.droppass_profile4.KernelMember)) (sub : Str) : PionM (I32) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember members
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members i
      if (Rt.eq __t_1.sub sub) then
        return i
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure (-1)#i32

def Px.droppass_profile4.p4k_find_pin_index (pins : (Arr Pt.droppass_profile4.PinnedMemberKey)) (sub : Str) : PionM (I32) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.PinnedMemberKey pins
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Pt.droppass_profile4.PinnedMemberKey ← Rt.Array.get Pt.droppass_profile4.PinnedMemberKey pins i
      if (Rt.eq __t_1.sub sub) then
        return i
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure (-1)#i32

def Px.droppass_profile4.p4k_pin_matches (pin : Pt.droppass_profile4.PinnedMemberKey) (enc_hash : Str) (sign_hash : Str) (rec_hash : Str) : PionM (Bool) := do
  pure (((Rt.eq pin.enc_pk_hash enc_hash) && (Rt.eq pin.sign_pk_hash sign_hash)) && (Rt.eq pin.recovery_sign_pk_hash rec_hash))

def Px.droppass_profile4.p4k_approval_is_expired (created_at : U64) (ttl_secs : U64) (server_now : U64) : PionM (Bool) := do
  pure ((decide (server_now < created_at)) || (decide ((Pion.U64.sub server_now created_at) >= ttl_secs)))

def Px.droppass_profile4.p4k_is_terminal_approval_status (status : Pt.droppass_profile4.KernelApprovalStatus) : PionM (Bool) := do
  pure (!Rt.eq status (Pt.droppass_profile4.KernelApprovalStatus.Pending : Pt.droppass_profile4.KernelApprovalStatus))

def Px.droppass_profile4.p4k_count_owners (members : (Arr Pt.droppass_profile4.KernelMember)) : PionM (I32) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember members
  let mut i : I32 := 0#i32
  let mut count : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members i
      if (Rt.eq __t_1.role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole)) then
        count := (Pion.I32.add count 1#i32)
      else
        pure ()
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure count

def Px.droppass_profile4.p4k_legacy_vault_kind_tag (kind : Pt.droppass_profile4.LegacyVaultKindP4) : PionM (I32) := do
  let __t : I32 ← match kind with
    | (Pt.droppass_profile4.LegacyVaultKindP4.Personal) =>
      pure 0#i32
    | (Pt.droppass_profile4.LegacyVaultKindP4.Workspace) =>
      pure 1#i32
    | (Pt.droppass_profile4.LegacyVaultKindP4.Shared) =>
      pure 2#i32
  pure __t

def Px.droppass_profile4.p4k_merge_migrated_record (has_existing : Bool) (cur : Pt.droppass_profile4.MigratedRecordState) (incoming : Pt.droppass_profile4.MigratedRecordState) (incoming_id_valid : Bool) : PionM ((Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error)) := do
  if ((!incoming_id_valid) || (incoming.ver == 0#u64)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error))
  else
  if (!has_existing) then
    return (Sum.inl incoming : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error))
  else
  if (!Rt.eq cur.item_id incoming.item_id) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error))
  else
  if (cur.is_tombstone && (decide (cur.ver >= incoming.ver))) then
    return (Sum.inl cur : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error))
  else
  if (incoming.is_tombstone && (decide (incoming.ver >= cur.ver))) then
    return (Sum.inl incoming : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error))
  else
  pure (if (decide (incoming.ver > cur.ver)) then (Sum.inl incoming : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error)) else (Sum.inl cur : (Sum Pt.droppass_profile4.MigratedRecordState Pt.droppass_profile4.Profile4Error)))

def Px.droppass_profile4.migration_step_index (step : Pt.droppass_profile4.MigrationStepP4) : PionM (I32) := do
  let __t : I32 ← match step with
    | (Pt.droppass_profile4.MigrationStepP4.NotStarted) =>
      pure 0#i32
    | (Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot) =>
      pure 1#i32
    | (Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap) =>
      pure 2#i32
    | (Pt.droppass_profile4.MigrationStepP4.DualWriteShadow) =>
      pure 3#i32
    | (Pt.droppass_profile4.MigrationStepP4.ParityVerify) =>
      pure 4#i32
    | (Pt.droppass_profile4.MigrationStepP4.CutoverHead) =>
      pure 5#i32
    | (Pt.droppass_profile4.MigrationStepP4.Completed) =>
      pure 6#i32
  pure __t

def Px.droppass_profile4.p4_advance_migration (state : Pt.droppass_profile4.MigrationStateP4) (target : Pt.droppass_profile4.MigrationStepP4) : PionM ((Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error)) := do
  let __t : (Pt.droppass_profile4.MigrationStepP4 × Pt.droppass_profile4.MigrationStepP4) := (state.step, target)
  let __t_1 : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error) ← match __t with
    | ((Pt.droppass_profile4.MigrationStepP4.NotStarted), (Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot)) =>
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | ((Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot), (Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap)) =>
      if (decide (state.total_items < 0#i32)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | ((Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap), (Pt.droppass_profile4.MigrationStepP4.DualWriteShadow)) =>
      if (state.mapped_items != state.total_items) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | ((Pt.droppass_profile4.MigrationStepP4.DualWriteShadow), (Pt.droppass_profile4.MigrationStepP4.ParityVerify)) =>
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | ((Pt.droppass_profile4.MigrationStepP4.ParityVerify), (Pt.droppass_profile4.MigrationStepP4.CutoverHead)) =>
      if ((state.verified_items != state.total_items) || (state.mismatches != 0#i32)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | ((Pt.droppass_profile4.MigrationStepP4.CutoverHead), (Pt.droppass_profile4.MigrationStepP4.Completed)) =>
      pure (Sum.inl (Pt.droppass_profile4.MigrationStateP4.mk state.ws state.vault_id target state.total_items state.mapped_items state.verified_items state.mismatches state.tombstones_preserved : Pt.droppass_profile4.MigrationStateP4) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
    | _ =>
      pure (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.MigrationStateP4 Pt.droppass_profile4.Profile4Error))
  pure __t_1

def Px.droppass_profile4.p4k_legacy_role_rank (r : Pt.droppass_profile4.LegacyRoleP4) : PionM (I32) := do
  let __t : I32 ← match r with
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyViewer) =>
      pure 0#i32
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyEditor) =>
      pure 1#i32
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyAdmin) =>
      pure 2#i32
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyOwner) =>
      pure 3#i32
  pure __t

def Px.droppass_profile4.p4k_member_role_rank (r : Pt.droppass_profile4.MemberRole) : PionM (I32) := do
  let __t : I32 ← match r with
    | (Pt.droppass_profile4.MemberRole.Member) =>
      pure 0#i32
    | (Pt.droppass_profile4.MemberRole.Admin) =>
      pure 1#i32
    | (Pt.droppass_profile4.MemberRole.Owner) =>
      pure 2#i32
  pure __t

def Px.droppass_profile4.p4k_map_legacy_role (r : Pt.droppass_profile4.LegacyRoleP4) : PionM (Pt.droppass_profile4.MemberRole) := do
  let __t : Pt.droppass_profile4.MemberRole ← match r with
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyOwner) =>
      pure (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole)
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyAdmin) =>
      pure (Pt.droppass_profile4.MemberRole.Admin : Pt.droppass_profile4.MemberRole)
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyEditor) =>
      pure (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)
    | (Pt.droppass_profile4.LegacyRoleP4.LegacyViewer) =>
      pure (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)
  pure __t

def Px.droppass_profile4.p4k_migrated_member_exists (members : (Arr Pt.droppass_profile4.MigratedMemberP4)) (sub : Str) : PionM (Bool) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.MigratedMemberP4 members
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Pt.droppass_profile4.MigratedMemberP4 ← Rt.Array.get Pt.droppass_profile4.MigratedMemberP4 members i
      if (Rt.eq __t_1.sub sub) then
        return true
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure false

def Px.droppass_profile4.p4k_approval_ttl_valid (ttl_secs : U64) : PionM (Bool) := do
  let r2 : Bool ← if (decide (ttl_secs >= 1#u64)) then do
      let r1 : U64 ← Px.droppass_profile4.P4K_APPROVAL_MAX_TTL_SECS
      pure (decide (ttl_secs <= r1))
    else do
      pure false
  pure r2

def Px.droppass_profile4.p4k_verify_key_against_pins_and_members (members : (Arr Pt.droppass_profile4.KernelMember)) (pins : (Arr Pt.droppass_profile4.PinnedMemberKey)) (sub : Str) (enc_hash : Str) (sign_hash : Str) (rec_hash : Str) (recovery_endorsed : Bool) : PionM ((Sum Bool Pt.droppass_profile4.Profile4Error)) := do
  let m_idx : I32 ← Px.droppass_profile4.p4k_find_member_index members sub
  if (decide (m_idx >= 0#i32)) then
    let m : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members m_idx
    let same : Bool := (((Rt.eq m.enc_pk_hash enc_hash) && (Rt.eq m.sign_pk_hash sign_hash)) && (Rt.eq m.recovery_sign_pk_hash rec_hash))
    if ((!same) && (!recovery_endorsed)) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch sub : Pt.droppass_profile4.Profile4Error) : (Sum Bool Pt.droppass_profile4.Profile4Error))
    else
      pure ()
  else
    pure ()
  let p_idx : I32 ← Px.droppass_profile4.p4k_find_pin_index pins sub
  if (decide (p_idx >= 0#i32)) then
    let pin : Pt.droppass_profile4.PinnedMemberKey ← Rt.Array.get Pt.droppass_profile4.PinnedMemberKey pins p_idx
    let __t_4 : Bool ← Px.droppass_profile4.p4k_pin_matches pin enc_hash sign_hash rec_hash
    if (!__t_4) then
      if (!recovery_endorsed) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch sub : Pt.droppass_profile4.Profile4Error) : (Sum Bool Pt.droppass_profile4.Profile4Error))
      else
        pure ()
    else
      pure ()
    return (Sum.inl false : (Sum Bool Pt.droppass_profile4.Profile4Error))
  else
  if (decide (m_idx >= 0#i32)) then
    return (Sum.inl false : (Sum Bool Pt.droppass_profile4.Profile4Error))
  else
  pure (Sum.inl true : (Sum Bool Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_all_members_strictly_pinned (pins : (Arr Pt.droppass_profile4.PinnedMemberKey)) (members : (Arr Pt.droppass_profile4.KernelMember)) : PionM ((Sum Unit Pt.droppass_profile4.Profile4Error)) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember members
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let m : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members i
      let p_idx : I32 ← Px.droppass_profile4.p4k_find_pin_index pins m.sub
      if (decide (p_idx < 0#i32)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch m.sub : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
      else
      let pin : Pt.droppass_profile4.PinnedMemberKey ← Rt.Array.get Pt.droppass_profile4.PinnedMemberKey pins p_idx
      let __t_4 : Bool ← Px.droppass_profile4.p4k_pin_matches pin m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash
      if (!__t_4) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch m.sub : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure (Sum.inl () : (Sum Unit Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_all_subs_in_members (needles : (Arr Pt.droppass_profile4.KernelMember)) (haystack : (Arr Pt.droppass_profile4.KernelMember)) : PionM (Bool) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember needles
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let __t_1 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember needles i
      let idx : I32 ← Px.droppass_profile4.p4k_find_member_index haystack __t_1.sub
      if (decide (idx < 0#i32)) then
        return false
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure true

def Px.droppass_profile4.p4k_change_member_role (members : (Arr Pt.droppass_profile4.KernelMember)) (actor_sub : Str) (target_sub : Str) (new_role : Pt.droppass_profile4.MemberRole) : PionM ((Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error)) := do
  let actor_idx : I32 ← Px.droppass_profile4.p4k_find_member_index members actor_sub
  if (decide (actor_idx < 0#i32)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))
  else
  let __t_1 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members actor_idx
  let actor_role : Pt.droppass_profile4.MemberRole := __t_1.role
  if (Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))
  else
  let target_idx : I32 ← Px.droppass_profile4.p4k_find_member_index members target_sub
  if (decide (target_idx < 0#i32)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.MemberNotFound : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))
  else
  let __t_3 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members target_idx
  let target_was_owner : Bool := (Rt.eq __t_3.role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole))
  if ((target_was_owner || (Rt.eq new_role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole))) && (!Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole))) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))
  else
  let owner_count : I32 ← Px.droppass_profile4.p4k_count_owners members
  if ((target_was_owner && (!Rt.eq new_role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole))) && (decide (owner_count <= 1#i32))) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))
  else
  let r1 : (Arr Pt.droppass_profile4.KernelMember) ← Rt.Array.lit Pt.droppass_profile4.KernelMember []
  let out : (Arr Pt.droppass_profile4.KernelMember) := r1
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember members
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let m : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members i
      if (Rt.eq m.sub target_sub) then
        Rt.Array.push Pt.droppass_profile4.KernelMember out (Pt.droppass_profile4.KernelMember.mk m.sub new_role m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash : Pt.droppass_profile4.KernelMember)
      else
        Rt.Array.push Pt.droppass_profile4.KernelMember out m
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure (Sum.inl out : (Sum (Arr Pt.droppass_profile4.KernelMember) Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_mark_member_departed (members : (Arr Pt.droppass_profile4.KernelMember)) (pending_removals : (Arr Str)) (pins : (Arr Pt.droppass_profile4.PinnedMemberKey)) (rekey_pending : Bool) (departed_sub : Str) : PionM (((Arr Str) × (Arr Pt.droppass_profile4.PinnedMemberKey) × Bool)) := do
  let m_idx : I32 ← Px.droppass_profile4.p4k_find_member_index members departed_sub
  if (decide (m_idx < 0#i32)) then
    return (pending_removals, pins, rekey_pending)
  else
  let r1 : (Arr Str) ← Rt.Array.lit Str []
  let next_pending : (Arr Str) := r1
  let pn : I32 ← Rt.Array.length Str pending_removals
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < pn)) then
      let __t_2 : Str ← Rt.Array.get Str pending_removals i
      Rt.Array.push Str next_pending __t_2
      i := (Pion.I32.add i 1#i32)
    else
      break
  let __t_3 : Bool ← Px.droppass_profile4.p4k_str_in_list pending_removals departed_sub
  if (!__t_3) then
    Rt.Array.push Str next_pending departed_sub
  else
    pure ()
  let m : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members m_idx
  let r2 : (Arr Pt.droppass_profile4.PinnedMemberKey) ← Rt.Array.lit Pt.droppass_profile4.PinnedMemberKey []
  let next_pins : (Arr Pt.droppass_profile4.PinnedMemberKey) := r2
  let kn : I32 ← Rt.Array.length Pt.droppass_profile4.PinnedMemberKey pins
  let mut j : I32 := 0#i32
  let mut pin_found : Bool := false
  for _ in forever do
    if (decide (j < kn)) then
      let p : Pt.droppass_profile4.PinnedMemberKey ← Rt.Array.get Pt.droppass_profile4.PinnedMemberKey pins j
      if (Rt.eq p.sub departed_sub) then
        pin_found := true
      else
        pure ()
      Rt.Array.push Pt.droppass_profile4.PinnedMemberKey next_pins p
      j := (Pion.I32.add j 1#i32)
    else
      break
  if (!pin_found) then
    Rt.Array.push Pt.droppass_profile4.PinnedMemberKey next_pins (Pt.droppass_profile4.PinnedMemberKey.mk m.sub m.enc_pk_hash m.sign_pk_hash m.recovery_sign_pk_hash : Pt.droppass_profile4.PinnedMemberKey)
  else
    pure ()
  pure (next_pending, next_pins, true)

def Px.droppass_profile4.p4k_encode_tagged_id_preimage (kind : Pt.droppass_profile4.LegacyVaultKindP4) (ws : (Arr I32)) (vault : (Arr I32)) (item : (Arr I32)) : PionM ((Arr I32)) := do
  let r1 : (Arr I32) ← Rt.Array.lit I32 []
  let out : (Arr I32) := r1
  let __t : I32 ← Px.droppass_profile4.p4k_legacy_vault_kind_tag kind
  Rt.Array.push I32 out __t
  let wn : I32 ← Rt.Array.length I32 ws
  Rt.Array.push I32 out wn
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < wn)) then
      let __t_2 : I32 ← Rt.Array.get I32 ws i
      Rt.Array.push I32 out __t_2
      i := (Pion.I32.add i 1#i32)
    else
      break
  let vn : I32 ← Rt.Array.length I32 vault
  Rt.Array.push I32 out vn
  let mut j : I32 := 0#i32
  for _ in forever do
    if (decide (j < vn)) then
      let __t_4 : I32 ← Rt.Array.get I32 vault j
      Rt.Array.push I32 out __t_4
      j := (Pion.I32.add j 1#i32)
    else
      break
  let itn : I32 ← Rt.Array.length I32 item
  Rt.Array.push I32 out itn
  let mut k : I32 := 0#i32
  for _ in forever do
    if (decide (k < itn)) then
      let __t_6 : I32 ← Rt.Array.get I32 item k
      Rt.Array.push I32 out __t_6
      k := (Pion.I32.add k 1#i32)
    else
      break
  pure out

def Px.droppass_profile4.p4k_migrate_members (kind : Pt.droppass_profile4.LegacyVaultKindP4) (legacy_members : (Arr Pt.droppass_profile4.LegacyMemberP4)) (selected_subs : (Arr Str)) : PionM ((Sum (Arr Pt.droppass_profile4.MigratedMemberP4) Pt.droppass_profile4.Profile4Error)) := do
  let n : I32 ← Rt.Array.length Pt.droppass_profile4.LegacyMemberP4 legacy_members
  if (Rt.eq kind (Pt.droppass_profile4.LegacyVaultKindP4.Personal : Pt.droppass_profile4.LegacyVaultKindP4)) then
    if (n != 1#i32) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.MigratedMemberP4) Pt.droppass_profile4.Profile4Error))
    else
    let __t_1 : Pt.droppass_profile4.LegacyMemberP4 ← Rt.Array.get Pt.droppass_profile4.LegacyMemberP4 legacy_members 0#i32
    if (!Rt.eq __t_1.legacy_role (Pt.droppass_profile4.LegacyRoleP4.LegacyOwner : Pt.droppass_profile4.LegacyRoleP4)) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.MigratedMemberP4) Pt.droppass_profile4.Profile4Error))
    else
      pure ()
  else
    pure ()
  let r1 : (Arr Pt.droppass_profile4.MigratedMemberP4) ← Rt.Array.lit Pt.droppass_profile4.MigratedMemberP4 []
  let out : (Arr Pt.droppass_profile4.MigratedMemberP4) := r1
  let mut has_owner : Bool := false
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < n)) then
      let m : Pt.droppass_profile4.LegacyMemberP4 ← Rt.Array.get Pt.droppass_profile4.LegacyMemberP4 legacy_members i
      let __t_3 : Bool ← Px.droppass_profile4.p4k_str_in_list selected_subs m.sub
      let __t_5 : Bool ← if __t_3 then
          let __t_4 : Bool ← Px.droppass_profile4.p4k_migrated_member_exists out m.sub
          pure (!__t_4)
        else
          pure false
      if __t_5 then
        let mapped : Pt.droppass_profile4.MemberRole ← Px.droppass_profile4.p4k_map_legacy_role m.legacy_role
        if (Rt.eq mapped (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole)) then
          has_owner := true
        else
          pure ()
        Rt.Array.push Pt.droppass_profile4.MigratedMemberP4 out (Pt.droppass_profile4.MigratedMemberP4.mk m.sub mapped : Pt.droppass_profile4.MigratedMemberP4)
      else
        pure ()
      i := (Pion.I32.add i 1#i32)
    else
      break
  let __t_8 : Bool ← if (!has_owner) then
      pure true
    else
      let __t_7 : I32 ← Rt.Array.length Pt.droppass_profile4.MigratedMemberP4 out
      pure (__t_7 == 0#i32)
  if __t_8 then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Arr Pt.droppass_profile4.MigratedMemberP4) Pt.droppass_profile4.Profile4Error))
  else
  pure (Sum.inl out : (Sum (Arr Pt.droppass_profile4.MigratedMemberP4) Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_submit_approval (req : Pt.droppass_profile4.KernelApprovalRequest) (revoked_callers : (Arr Str)) (revoked_grants : (Arr Str)) : PionM ((Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error)) := do
  let __t : Bool ← Px.droppass_profile4.p4k_approval_ttl_valid req.ttl_secs
  if (!__t) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if (!req.eph_is_memory_only) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if ((Rt.eq req.req_eph_pk_hash (Str.lit "")) || (Rt.eq req.req_eph_pk_hash req.caller_disk_pk_hash)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidKey : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if (!req.caller_registered) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if (!req.caller_sig_valid) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidSignature : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  let __t_1 : Bool ← Px.droppass_profile4.p4k_str_in_list revoked_callers req.caller_id
  if __t_1 then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if req.has_plugin_grant then
    if (Rt.eq req.plugin_grant_id (Str.lit "")) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
    else
    let __t_2 : Bool ← Px.droppass_profile4.p4k_str_in_list revoked_grants req.plugin_grant_id
    if __t_2 then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
    else
      pure ()
  else
    pure ()
  pure (Sum.inl (Pt.droppass_profile4.KernelApprovalState.mk req.req_id req.vault_id req.caller_id req.has_plugin_grant req.plugin_grant_id req.created_at req.ttl_secs (Pt.droppass_profile4.KernelApprovalStatus.Pending : Pt.droppass_profile4.KernelApprovalStatus) (Str.lit "") : Pt.droppass_profile4.KernelApprovalState) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_decide_approval_cas (state : Pt.droppass_profile4.KernelApprovalState) (req : Pt.droppass_profile4.KernelApprovalRequest) (decision : Pt.droppass_profile4.ApprovalDecisionP4) (decided_by : Str) (server_now : U64) (approver_sig_valid : Bool) (revoked_callers : (Arr Str)) (revoked_grants : (Arr Str)) : PionM ((Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error)) := do
  if (!Rt.eq state.status (Pt.droppass_profile4.KernelApprovalStatus.Pending : Pt.droppass_profile4.KernelApprovalStatus)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.AlreadyDecided : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  if (((((((!Rt.eq req.req_id state.req_id) || (!Rt.eq req.vault_id state.vault_id)) || (!Rt.eq req.caller_id state.caller_id)) || (req.created_at != state.created_at)) || (req.ttl_secs != state.ttl_secs)) || (req.has_plugin_grant != state.has_plugin_grant)) || (!Rt.eq req.plugin_grant_id state.plugin_grant_id)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  let __t : Bool ← Px.droppass_profile4.p4k_approval_ttl_valid state.ttl_secs
  if (!__t) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  else
  let expired : Bool ← Px.droppass_profile4.p4k_approval_is_expired state.created_at state.ttl_secs server_now
  let __t_2 : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error) ← match decision with
    | (Pt.droppass_profile4.ApprovalDecisionP4.Expired) =>
      if (!expired) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs (Pt.droppass_profile4.KernelApprovalStatus.Expired : Pt.droppass_profile4.KernelApprovalStatus) (Str.lit "") : Pt.droppass_profile4.KernelApprovalState) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
    | (Pt.droppass_profile4.ApprovalDecisionP4.Cancelled) =>
      if expired then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.RequestExpired : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if ((!req.caller_sig_valid) && (!approver_sig_valid)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidSignature : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs (Pt.droppass_profile4.KernelApprovalStatus.Cancelled : Pt.droppass_profile4.KernelApprovalStatus) decided_by : Pt.droppass_profile4.KernelApprovalState) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
    | (Pt.droppass_profile4.ApprovalDecisionP4.Denied) =>
      if expired then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.RequestExpired : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if (!approver_sig_valid) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidSignature : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      pure (Sum.inl (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs (Pt.droppass_profile4.KernelApprovalStatus.Denied : Pt.droppass_profile4.KernelApprovalStatus) decided_by : Pt.droppass_profile4.KernelApprovalState) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
    | (Pt.droppass_profile4.ApprovalDecisionP4.Approved) =>
      if expired then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.RequestExpired : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if (!req.eph_is_memory_only) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if ((Rt.eq req.req_eph_pk_hash (Str.lit "")) || (Rt.eq req.req_eph_pk_hash req.caller_disk_pk_hash)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidKey : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if (!req.caller_registered) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if ((!req.caller_sig_valid) || (!approver_sig_valid)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidSignature : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      let __t_3 : Bool ← Px.droppass_profile4.p4k_str_in_list revoked_callers state.caller_id
      if __t_3 then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
      else
      if state.has_plugin_grant then
        if (Rt.eq state.plugin_grant_id (Str.lit "")) then
          return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidFormat : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
        else
        let __t_4 : Bool ← Px.droppass_profile4.p4k_str_in_list revoked_grants state.plugin_grant_id
        if __t_4 then
          return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
        else
          pure ()
      else
        pure ()
      pure (Sum.inl (Pt.droppass_profile4.KernelApprovalState.mk state.req_id state.vault_id state.caller_id state.has_plugin_grant state.plugin_grant_id state.created_at state.ttl_secs (Pt.droppass_profile4.KernelApprovalStatus.Approved : Pt.droppass_profile4.KernelApprovalStatus) decided_by : Pt.droppass_profile4.KernelApprovalState) : (Sum Pt.droppass_profile4.KernelApprovalState Pt.droppass_profile4.Profile4Error))
  pure __t_2

def Px.droppass_profile4.p4k_verify_self_rotation_transition (prev_epoch : U64) (next_epoch : U64) (prev_members : (Arr Pt.droppass_profile4.KernelMember)) (next_members : (Arr Pt.droppass_profile4.KernelMember)) (actor_sub : Str) (rotated_sub : Str) (rotation_proof_valid : Bool) : PionM ((Sum Unit Pt.droppass_profile4.Profile4Error)) := do
  if ((!rotation_proof_valid) || (!Rt.eq rotated_sub actor_sub)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
  else
  if ((prev_epoch == 18446744073709551615#u64) || (next_epoch != (Pion.U64.add prev_epoch 1#u64))) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.StaleEpoch : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
  else
  let pn : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember prev_members
  let nn : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember next_members
  if (pn != nn) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
  else
  let __t_2 : Bool ← Px.droppass_profile4.p4k_all_subs_in_members next_members prev_members
  if (!__t_2) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
  else
  let mut i : I32 := 0#i32
  for _ in forever do
    if (decide (i < pn)) then
      let pm : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember prev_members i
      let n_idx : I32 ← Px.droppass_profile4.p4k_find_member_index next_members pm.sub
      if (decide (n_idx < 0#i32)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
      else
      let nm : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember next_members n_idx
      if (!Rt.eq nm.role pm.role) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
      else
      if ((!Rt.eq pm.sub actor_sub) && (((!Rt.eq nm.enc_pk_hash pm.enc_pk_hash) || (!Rt.eq nm.sign_pk_hash pm.sign_pk_hash)) || (!Rt.eq nm.recovery_sign_pk_hash pm.recovery_sign_pk_hash))) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum Unit Pt.droppass_profile4.Profile4Error))
      else
      i := (Pion.I32.add i 1#i32)
    else
      break
  pure (Sum.inl () : (Sum Unit Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.p4k_batch_remove_and_rekey (key_epoch : U64) (manifest_rev : U64) (members : (Arr Pt.droppass_profile4.KernelMember)) (pending_removals : (Arr Str)) (extra_removals : (Arr Str)) (pins : (Arr Pt.droppass_profile4.PinnedMemberKey)) (epoch_keys : (Arr Pt.droppass_profile4.KernelEpochKeyRef)) (actor_sub : Str) (has_promote : Bool) (promote_owner_sub : Str) : PionM ((Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error)) := do
  if ((key_epoch == 18446744073709551615#u64) || (manifest_rev == 18446744073709551615#u64)) then
    return (Sum.inr (Pt.droppass_profile4.Profile4Error.InvalidTransition : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
  else
  let __t : (Sum Unit Pt.droppass_profile4.Profile4Error) ← Px.droppass_profile4.p4k_all_members_strictly_pinned pins members
  match __t with
  | (Sum.inl __t_2) =>
    let __t_1 : Unit := __t_2
    let n : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember members
    let r1 : (Arr Pt.droppass_profile4.KernelMember) ← Rt.Array.lit Pt.droppass_profile4.KernelMember []
    let survivors : (Arr Pt.droppass_profile4.KernelMember) := r1
    let mut removed_any : Bool := false
    let mut extra_removed_owner : Bool := false
    let mut surviving_owners : I32 := 0#i32
    let mut surviving_admins : I32 := 0#i32
    let mut actor_found : Bool := false
    let mut actor_role : Pt.droppass_profile4.MemberRole := (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)
    let mut i : I32 := 0#i32
    for _ in forever do
      if (decide (i < n)) then
        let m : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember members i
        let in_pending : Bool ← Px.droppass_profile4.p4k_str_in_list pending_removals m.sub
        let in_extra : Bool ← Px.droppass_profile4.p4k_str_in_list extra_removals m.sub
        if (in_pending || in_extra) then
          removed_any := true
          if (in_extra && (Rt.eq m.role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole))) then
            extra_removed_owner := true
          else
            pure ()
        else
          Rt.Array.push Pt.droppass_profile4.KernelMember survivors m
          if (Rt.eq m.role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole)) then
            surviving_owners := (Pion.I32.add surviving_owners 1#i32)
          else
            if (Rt.eq m.role (Pt.droppass_profile4.MemberRole.Admin : Pt.droppass_profile4.MemberRole)) then
              surviving_admins := (Pion.I32.add surviving_admins 1#i32)
            else
              pure ()
          if (Rt.eq m.sub actor_sub) then
            actor_found := true
            actor_role := m.role
          else
            pure ()
        i := (Pion.I32.add i 1#i32)
      else
        break
    if (!removed_any) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.MemberNotFound : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
    else
    let __t_8 : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember survivors
    if (__t_8 == 0#i32) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
    else
    if (!actor_found) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
    else
    let __t_9 : I32 ← Rt.Array.length Str extra_removals
    if (decide (__t_9 > 0#i32)) then
      if (Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
      if ((Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Admin : Pt.droppass_profile4.MemberRole)) && extra_removed_owner) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
        pure ()
    else
      pure ()
    if (decide (surviving_owners > 0#i32)) then
      if (Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole)) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
      if has_promote then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
        pure ()
    else
      if ((decide (surviving_admins > 0#i32)) && (Rt.eq actor_role (Pt.droppass_profile4.MemberRole.Member : Pt.droppass_profile4.MemberRole))) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
      if (!has_promote) then
        return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
      else
        pure ()
    let sn : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember survivors
    let r2 : (Arr Pt.droppass_profile4.KernelMember) ← Rt.Array.lit Pt.droppass_profile4.KernelMember []
    let final_members : (Arr Pt.droppass_profile4.KernelMember) := r2
    let mut promo_found : Bool := false
    let mut final_owners : I32 := 0#i32
    let mut j : I32 := 0#i32
    for _ in forever do
      if (decide (j < sn)) then
        let s : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember survivors j
        if (has_promote && (Rt.eq s.sub promote_owner_sub)) then
          promo_found := true
          final_owners := (Pion.I32.add final_owners 1#i32)
          Rt.Array.push Pt.droppass_profile4.KernelMember final_members (Pt.droppass_profile4.KernelMember.mk s.sub (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole) s.enc_pk_hash s.sign_pk_hash s.recovery_sign_pk_hash : Pt.droppass_profile4.KernelMember)
        else
          if (Rt.eq s.role (Pt.droppass_profile4.MemberRole.Owner : Pt.droppass_profile4.MemberRole)) then
            final_owners := (Pion.I32.add final_owners 1#i32)
          else
            pure ()
          Rt.Array.push Pt.droppass_profile4.KernelMember final_members s
        j := (Pion.I32.add j 1#i32)
      else
        break
    if (has_promote && (!promo_found)) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.MemberNotFound : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
    else
    if (final_owners == 0#i32) then
      return (Sum.inr (Pt.droppass_profile4.Profile4Error.Unauthorized : Pt.droppass_profile4.Profile4Error) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
    else
    let next_epoch : U64 := (Pion.U64.add key_epoch 1#u64)
    let next_rev : U64 := (Pion.U64.add manifest_rev 1#u64)
    let r3 : (Arr Pt.droppass_profile4.KernelEpochKeyRef) ← Rt.Array.lit Pt.droppass_profile4.KernelEpochKeyRef []
    let next_keys : (Arr Pt.droppass_profile4.KernelEpochKeyRef) := r3
    let ekn : I32 ← Rt.Array.length Pt.droppass_profile4.KernelEpochKeyRef epoch_keys
    let mut k : I32 := 0#i32
    for _ in forever do
      if (decide (k < ekn)) then
        let wk : Pt.droppass_profile4.KernelEpochKeyRef ← Rt.Array.get Pt.droppass_profile4.KernelEpochKeyRef epoch_keys k
        let __t_15 : Bool ← if (decide (wk.epoch <= key_epoch)) then
            let __t_14 : I32 ← Px.droppass_profile4.p4k_find_member_index final_members wk.sub
            pure (decide (__t_14 >= 0#i32))
          else
            pure false
        if __t_15 then
          Rt.Array.push Pt.droppass_profile4.KernelEpochKeyRef next_keys wk
        else
          pure ()
        k := (Pion.I32.add k 1#i32)
      else
        break
    let fn_len : I32 ← Rt.Array.length Pt.droppass_profile4.KernelMember final_members
    let mut m_i : I32 := 0#i32
    for _ in forever do
      if (decide (m_i < fn_len)) then
        let __t_17 : Pt.droppass_profile4.KernelMember ← Rt.Array.get Pt.droppass_profile4.KernelMember final_members m_i
        Rt.Array.push Pt.droppass_profile4.KernelEpochKeyRef next_keys (Pt.droppass_profile4.KernelEpochKeyRef.mk __t_17.sub next_epoch : Pt.droppass_profile4.KernelEpochKeyRef)
        m_i := (Pion.I32.add m_i 1#i32)
      else
        break
    pure (Sum.inl ((Pt.droppass_profile4.KernelBatchRekeyPlan.mk next_epoch next_rev false : Pt.droppass_profile4.KernelBatchRekeyPlan), final_members, next_keys) : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))
  | (Sum.inr __t_3) =>
    return (Sum.inr __t_3 : (Sum (Pt.droppass_profile4.KernelBatchRekeyPlan × (Arr Pt.droppass_profile4.KernelMember) × (Arr Pt.droppass_profile4.KernelEpochKeyRef)) Pt.droppass_profile4.Profile4Error))

def Px.droppass_profile4.«codes 0» : List (ClosId × (List Val → List Val → Expr)) :=
  []
