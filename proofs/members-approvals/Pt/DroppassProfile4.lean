import PionLean.Sem.Rt

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open PionLean.Sem
open Aeneas.Std hiding Str

inductive Pt.droppass_profile4.Profile4Error where
  | InvalidFormat
  | InvalidSignature
  | InvalidKey
  | CryptoFailed
  | VersionConflict
  | RollbackDetected
  | StaleEpoch
  | PinnedKeyMismatch (a0 : Str)
  | MemberNotFound
  | Unauthorized
  | AlreadyDecided
  | RequestExpired
  | PayloadTooLarge
  | InvalidTransition

def Pt.droppass_profile4.Profile4Error.enc' : Pt.droppass_profile4.Profile4Error → Val
  | Pt.droppass_profile4.Profile4Error.InvalidFormat => .ctor "Pt.droppass_profile4.Profile4Error" 0 []
  | Pt.droppass_profile4.Profile4Error.InvalidSignature => .ctor "Pt.droppass_profile4.Profile4Error" 1 []
  | Pt.droppass_profile4.Profile4Error.InvalidKey => .ctor "Pt.droppass_profile4.Profile4Error" 2 []
  | Pt.droppass_profile4.Profile4Error.CryptoFailed => .ctor "Pt.droppass_profile4.Profile4Error" 3 []
  | Pt.droppass_profile4.Profile4Error.VersionConflict => .ctor "Pt.droppass_profile4.Profile4Error" 4 []
  | Pt.droppass_profile4.Profile4Error.RollbackDetected => .ctor "Pt.droppass_profile4.Profile4Error" 5 []
  | Pt.droppass_profile4.Profile4Error.StaleEpoch => .ctor "Pt.droppass_profile4.Profile4Error" 6 []
  | Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch a0 => .ctor "Pt.droppass_profile4.Profile4Error" 7 [Codec.encode a0]
  | Pt.droppass_profile4.Profile4Error.MemberNotFound => .ctor "Pt.droppass_profile4.Profile4Error" 8 []
  | Pt.droppass_profile4.Profile4Error.Unauthorized => .ctor "Pt.droppass_profile4.Profile4Error" 9 []
  | Pt.droppass_profile4.Profile4Error.AlreadyDecided => .ctor "Pt.droppass_profile4.Profile4Error" 10 []
  | Pt.droppass_profile4.Profile4Error.RequestExpired => .ctor "Pt.droppass_profile4.Profile4Error" 11 []
  | Pt.droppass_profile4.Profile4Error.PayloadTooLarge => .ctor "Pt.droppass_profile4.Profile4Error" 12 []
  | Pt.droppass_profile4.Profile4Error.InvalidTransition => .ctor "Pt.droppass_profile4.Profile4Error" 13 []

def Pt.droppass_profile4.Profile4Error.dec' : Val → Option (Pt.droppass_profile4.Profile4Error)
  | .ctor _ k fs => match k with
    | 0 => some (Pt.droppass_profile4.Profile4Error.InvalidFormat)
    | 1 => some (Pt.droppass_profile4.Profile4Error.InvalidSignature)
    | 2 => some (Pt.droppass_profile4.Profile4Error.InvalidKey)
    | 3 => some (Pt.droppass_profile4.Profile4Error.CryptoFailed)
    | 4 => some (Pt.droppass_profile4.Profile4Error.VersionConflict)
    | 5 => some (Pt.droppass_profile4.Profile4Error.RollbackDetected)
    | 6 => some (Pt.droppass_profile4.Profile4Error.StaleEpoch)
    | 7 => dField fs fun (a0 : Str) fs => some (Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch a0)
    | 8 => some (Pt.droppass_profile4.Profile4Error.MemberNotFound)
    | 9 => some (Pt.droppass_profile4.Profile4Error.Unauthorized)
    | 10 => some (Pt.droppass_profile4.Profile4Error.AlreadyDecided)
    | 11 => some (Pt.droppass_profile4.Profile4Error.RequestExpired)
    | 12 => some (Pt.droppass_profile4.Profile4Error.PayloadTooLarge)
    | 13 => some (Pt.droppass_profile4.Profile4Error.InvalidTransition)
    | _ => none
  | _ => none

theorem Pt.droppass_profile4.Profile4Error.law' : ∀ x : Pt.droppass_profile4.Profile4Error, Pt.droppass_profile4.Profile4Error.dec' (Pt.droppass_profile4.Profile4Error.enc' x) = some x
  | Pt.droppass_profile4.Profile4Error.InvalidFormat => rfl
  | Pt.droppass_profile4.Profile4Error.InvalidSignature => rfl
  | Pt.droppass_profile4.Profile4Error.InvalidKey => rfl
  | Pt.droppass_profile4.Profile4Error.CryptoFailed => rfl
  | Pt.droppass_profile4.Profile4Error.VersionConflict => rfl
  | Pt.droppass_profile4.Profile4Error.RollbackDetected => rfl
  | Pt.droppass_profile4.Profile4Error.StaleEpoch => rfl
  | Pt.droppass_profile4.Profile4Error.PinnedKeyMismatch a0 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.Profile4Error.enc', Pt.droppass_profile4.Profile4Error.dec', dField_cons]
  | Pt.droppass_profile4.Profile4Error.MemberNotFound => rfl
  | Pt.droppass_profile4.Profile4Error.Unauthorized => rfl
  | Pt.droppass_profile4.Profile4Error.AlreadyDecided => rfl
  | Pt.droppass_profile4.Profile4Error.RequestExpired => rfl
  | Pt.droppass_profile4.Profile4Error.PayloadTooLarge => rfl
  | Pt.droppass_profile4.Profile4Error.InvalidTransition => rfl

instance Pt.droppass_profile4.Profile4Error.codec' : Codec (Pt.droppass_profile4.Profile4Error) := ⟨Pt.droppass_profile4.Profile4Error.enc', Pt.droppass_profile4.Profile4Error.dec', Pt.droppass_profile4.Profile4Error.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.ApprovalDecisionP4 where
  | Approved
  | Denied
  | Cancelled
  | Expired

def Pt.droppass_profile4.ApprovalDecisionP4.enc' : Pt.droppass_profile4.ApprovalDecisionP4 → Val
  | Pt.droppass_profile4.ApprovalDecisionP4.Approved => .ctor "Pt.droppass_profile4.ApprovalDecisionP4" 0 []
  | Pt.droppass_profile4.ApprovalDecisionP4.Denied => .ctor "Pt.droppass_profile4.ApprovalDecisionP4" 1 []
  | Pt.droppass_profile4.ApprovalDecisionP4.Cancelled => .ctor "Pt.droppass_profile4.ApprovalDecisionP4" 2 []
  | Pt.droppass_profile4.ApprovalDecisionP4.Expired => .ctor "Pt.droppass_profile4.ApprovalDecisionP4" 3 []

def Pt.droppass_profile4.ApprovalDecisionP4.dec' : Val → Option (Pt.droppass_profile4.ApprovalDecisionP4)
  | .ctor _ k _ => ([Pt.droppass_profile4.ApprovalDecisionP4.Approved, Pt.droppass_profile4.ApprovalDecisionP4.Denied, Pt.droppass_profile4.ApprovalDecisionP4.Cancelled, Pt.droppass_profile4.ApprovalDecisionP4.Expired] : List (Pt.droppass_profile4.ApprovalDecisionP4))[k]?
  | _ => none

theorem Pt.droppass_profile4.ApprovalDecisionP4.law' : ∀ x : Pt.droppass_profile4.ApprovalDecisionP4, Pt.droppass_profile4.ApprovalDecisionP4.dec' (Pt.droppass_profile4.ApprovalDecisionP4.enc' x) = some x
  | Pt.droppass_profile4.ApprovalDecisionP4.Approved => rfl
  | Pt.droppass_profile4.ApprovalDecisionP4.Denied => rfl
  | Pt.droppass_profile4.ApprovalDecisionP4.Cancelled => rfl
  | Pt.droppass_profile4.ApprovalDecisionP4.Expired => rfl

instance Pt.droppass_profile4.ApprovalDecisionP4.codec' : Codec (Pt.droppass_profile4.ApprovalDecisionP4) := ⟨Pt.droppass_profile4.ApprovalDecisionP4.enc', Pt.droppass_profile4.ApprovalDecisionP4.dec', Pt.droppass_profile4.ApprovalDecisionP4.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.KernelApprovalRequest where
  req_id : Str
  vault_id : Str
  caller_id : Str
  has_plugin_grant : Bool
  plugin_grant_id : Str
  created_at : U64
  ttl_secs : U64
  req_eph_pk_hash : Str
  caller_disk_pk_hash : Str
  eph_is_memory_only : Bool
  caller_registered : Bool
  caller_sig_valid : Bool

def Pt.droppass_profile4.KernelApprovalRequest.enc' : Pt.droppass_profile4.KernelApprovalRequest → Val
  | Pt.droppass_profile4.KernelApprovalRequest.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => .ctor "Pt.droppass_profile4.KernelApprovalRequest" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2, Codec.encode a3, Codec.encode a4, Codec.encode a5, Codec.encode a6, Codec.encode a7, Codec.encode a8, Codec.encode a9, Codec.encode a10, Codec.encode a11]

def Pt.droppass_profile4.KernelApprovalRequest.dec' : Val → Option (Pt.droppass_profile4.KernelApprovalRequest)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Str) fs => dField fs fun (a2 : Str) fs => dField fs fun (a3 : Bool) fs => dField fs fun (a4 : Str) fs => dField fs fun (a5 : U64) fs => dField fs fun (a6 : U64) fs => dField fs fun (a7 : Str) fs => dField fs fun (a8 : Str) fs => dField fs fun (a9 : Bool) fs => dField fs fun (a10 : Bool) fs => dField fs fun (a11 : Bool) fs => some (Pt.droppass_profile4.KernelApprovalRequest.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
  | _ => none

theorem Pt.droppass_profile4.KernelApprovalRequest.law' : ∀ x : Pt.droppass_profile4.KernelApprovalRequest, Pt.droppass_profile4.KernelApprovalRequest.dec' (Pt.droppass_profile4.KernelApprovalRequest.enc' x) = some x
  | Pt.droppass_profile4.KernelApprovalRequest.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.KernelApprovalRequest.enc', Pt.droppass_profile4.KernelApprovalRequest.dec', dField_cons]

instance Pt.droppass_profile4.KernelApprovalRequest.codec' : Codec (Pt.droppass_profile4.KernelApprovalRequest) := ⟨Pt.droppass_profile4.KernelApprovalRequest.enc', Pt.droppass_profile4.KernelApprovalRequest.dec', Pt.droppass_profile4.KernelApprovalRequest.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.KernelApprovalStatus where
  | Pending
  | Approved
  | Denied
  | Expired
  | Cancelled

def Pt.droppass_profile4.KernelApprovalStatus.enc' : Pt.droppass_profile4.KernelApprovalStatus → Val
  | Pt.droppass_profile4.KernelApprovalStatus.Pending => .ctor "Pt.droppass_profile4.KernelApprovalStatus" 0 []
  | Pt.droppass_profile4.KernelApprovalStatus.Approved => .ctor "Pt.droppass_profile4.KernelApprovalStatus" 1 []
  | Pt.droppass_profile4.KernelApprovalStatus.Denied => .ctor "Pt.droppass_profile4.KernelApprovalStatus" 2 []
  | Pt.droppass_profile4.KernelApprovalStatus.Expired => .ctor "Pt.droppass_profile4.KernelApprovalStatus" 3 []
  | Pt.droppass_profile4.KernelApprovalStatus.Cancelled => .ctor "Pt.droppass_profile4.KernelApprovalStatus" 4 []

def Pt.droppass_profile4.KernelApprovalStatus.dec' : Val → Option (Pt.droppass_profile4.KernelApprovalStatus)
  | .ctor _ k _ => ([Pt.droppass_profile4.KernelApprovalStatus.Pending, Pt.droppass_profile4.KernelApprovalStatus.Approved, Pt.droppass_profile4.KernelApprovalStatus.Denied, Pt.droppass_profile4.KernelApprovalStatus.Expired, Pt.droppass_profile4.KernelApprovalStatus.Cancelled] : List (Pt.droppass_profile4.KernelApprovalStatus))[k]?
  | _ => none

theorem Pt.droppass_profile4.KernelApprovalStatus.law' : ∀ x : Pt.droppass_profile4.KernelApprovalStatus, Pt.droppass_profile4.KernelApprovalStatus.dec' (Pt.droppass_profile4.KernelApprovalStatus.enc' x) = some x
  | Pt.droppass_profile4.KernelApprovalStatus.Pending => rfl
  | Pt.droppass_profile4.KernelApprovalStatus.Approved => rfl
  | Pt.droppass_profile4.KernelApprovalStatus.Denied => rfl
  | Pt.droppass_profile4.KernelApprovalStatus.Expired => rfl
  | Pt.droppass_profile4.KernelApprovalStatus.Cancelled => rfl

instance Pt.droppass_profile4.KernelApprovalStatus.codec' : Codec (Pt.droppass_profile4.KernelApprovalStatus) := ⟨Pt.droppass_profile4.KernelApprovalStatus.enc', Pt.droppass_profile4.KernelApprovalStatus.dec', Pt.droppass_profile4.KernelApprovalStatus.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.KernelApprovalState where
  req_id : Str
  vault_id : Str
  caller_id : Str
  has_plugin_grant : Bool
  plugin_grant_id : Str
  created_at : U64
  ttl_secs : U64
  status : Pt.droppass_profile4.KernelApprovalStatus
  decided_by : Str

def Pt.droppass_profile4.KernelApprovalState.enc' : Pt.droppass_profile4.KernelApprovalState → Val
  | Pt.droppass_profile4.KernelApprovalState.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => .ctor "Pt.droppass_profile4.KernelApprovalState" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2, Codec.encode a3, Codec.encode a4, Codec.encode a5, Codec.encode a6, Codec.encode a7, Codec.encode a8]

def Pt.droppass_profile4.KernelApprovalState.dec' : Val → Option (Pt.droppass_profile4.KernelApprovalState)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Str) fs => dField fs fun (a2 : Str) fs => dField fs fun (a3 : Bool) fs => dField fs fun (a4 : Str) fs => dField fs fun (a5 : U64) fs => dField fs fun (a6 : U64) fs => dField fs fun (a7 : Pt.droppass_profile4.KernelApprovalStatus) fs => dField fs fun (a8 : Str) fs => some (Pt.droppass_profile4.KernelApprovalState.mk a0 a1 a2 a3 a4 a5 a6 a7 a8)
  | _ => none

theorem Pt.droppass_profile4.KernelApprovalState.law' : ∀ x : Pt.droppass_profile4.KernelApprovalState, Pt.droppass_profile4.KernelApprovalState.dec' (Pt.droppass_profile4.KernelApprovalState.enc' x) = some x
  | Pt.droppass_profile4.KernelApprovalState.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.KernelApprovalState.enc', Pt.droppass_profile4.KernelApprovalState.dec', dField_cons]

instance Pt.droppass_profile4.KernelApprovalState.codec' : Codec (Pt.droppass_profile4.KernelApprovalState) := ⟨Pt.droppass_profile4.KernelApprovalState.enc', Pt.droppass_profile4.KernelApprovalState.dec', Pt.droppass_profile4.KernelApprovalState.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.PinnedMemberKey where
  sub : Str
  enc_pk_hash : Str
  sign_pk_hash : Str
  recovery_sign_pk_hash : Str

def Pt.droppass_profile4.PinnedMemberKey.enc' : Pt.droppass_profile4.PinnedMemberKey → Val
  | Pt.droppass_profile4.PinnedMemberKey.mk a0 a1 a2 a3 => .ctor "Pt.droppass_profile4.PinnedMemberKey" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2, Codec.encode a3]

def Pt.droppass_profile4.PinnedMemberKey.dec' : Val → Option (Pt.droppass_profile4.PinnedMemberKey)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Str) fs => dField fs fun (a2 : Str) fs => dField fs fun (a3 : Str) fs => some (Pt.droppass_profile4.PinnedMemberKey.mk a0 a1 a2 a3)
  | _ => none

theorem Pt.droppass_profile4.PinnedMemberKey.law' : ∀ x : Pt.droppass_profile4.PinnedMemberKey, Pt.droppass_profile4.PinnedMemberKey.dec' (Pt.droppass_profile4.PinnedMemberKey.enc' x) = some x
  | Pt.droppass_profile4.PinnedMemberKey.mk a0 a1 a2 a3 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.PinnedMemberKey.enc', Pt.droppass_profile4.PinnedMemberKey.dec', dField_cons]

instance Pt.droppass_profile4.PinnedMemberKey.codec' : Codec (Pt.droppass_profile4.PinnedMemberKey) := ⟨Pt.droppass_profile4.PinnedMemberKey.enc', Pt.droppass_profile4.PinnedMemberKey.dec', Pt.droppass_profile4.PinnedMemberKey.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.MemberRole where
  | Owner
  | Admin
  | Member

def Pt.droppass_profile4.MemberRole.enc' : Pt.droppass_profile4.MemberRole → Val
  | Pt.droppass_profile4.MemberRole.Owner => .ctor "Pt.droppass_profile4.MemberRole" 0 []
  | Pt.droppass_profile4.MemberRole.Admin => .ctor "Pt.droppass_profile4.MemberRole" 1 []
  | Pt.droppass_profile4.MemberRole.Member => .ctor "Pt.droppass_profile4.MemberRole" 2 []

def Pt.droppass_profile4.MemberRole.dec' : Val → Option (Pt.droppass_profile4.MemberRole)
  | .ctor _ k _ => ([Pt.droppass_profile4.MemberRole.Owner, Pt.droppass_profile4.MemberRole.Admin, Pt.droppass_profile4.MemberRole.Member] : List (Pt.droppass_profile4.MemberRole))[k]?
  | _ => none

theorem Pt.droppass_profile4.MemberRole.law' : ∀ x : Pt.droppass_profile4.MemberRole, Pt.droppass_profile4.MemberRole.dec' (Pt.droppass_profile4.MemberRole.enc' x) = some x
  | Pt.droppass_profile4.MemberRole.Owner => rfl
  | Pt.droppass_profile4.MemberRole.Admin => rfl
  | Pt.droppass_profile4.MemberRole.Member => rfl

instance Pt.droppass_profile4.MemberRole.codec' : Codec (Pt.droppass_profile4.MemberRole) := ⟨Pt.droppass_profile4.MemberRole.enc', Pt.droppass_profile4.MemberRole.dec', Pt.droppass_profile4.MemberRole.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.KernelMember where
  sub : Str
  role : Pt.droppass_profile4.MemberRole
  enc_pk_hash : Str
  sign_pk_hash : Str
  recovery_sign_pk_hash : Str

def Pt.droppass_profile4.KernelMember.enc' : Pt.droppass_profile4.KernelMember → Val
  | Pt.droppass_profile4.KernelMember.mk a0 a1 a2 a3 a4 => .ctor "Pt.droppass_profile4.KernelMember" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2, Codec.encode a3, Codec.encode a4]

def Pt.droppass_profile4.KernelMember.dec' : Val → Option (Pt.droppass_profile4.KernelMember)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Pt.droppass_profile4.MemberRole) fs => dField fs fun (a2 : Str) fs => dField fs fun (a3 : Str) fs => dField fs fun (a4 : Str) fs => some (Pt.droppass_profile4.KernelMember.mk a0 a1 a2 a3 a4)
  | _ => none

theorem Pt.droppass_profile4.KernelMember.law' : ∀ x : Pt.droppass_profile4.KernelMember, Pt.droppass_profile4.KernelMember.dec' (Pt.droppass_profile4.KernelMember.enc' x) = some x
  | Pt.droppass_profile4.KernelMember.mk a0 a1 a2 a3 a4 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.KernelMember.enc', Pt.droppass_profile4.KernelMember.dec', dField_cons]

instance Pt.droppass_profile4.KernelMember.codec' : Codec (Pt.droppass_profile4.KernelMember) := ⟨Pt.droppass_profile4.KernelMember.enc', Pt.droppass_profile4.KernelMember.dec', Pt.droppass_profile4.KernelMember.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.KernelEpochKeyRef where
  sub : Str
  epoch : U64

def Pt.droppass_profile4.KernelEpochKeyRef.enc' : Pt.droppass_profile4.KernelEpochKeyRef → Val
  | Pt.droppass_profile4.KernelEpochKeyRef.mk a0 a1 => .ctor "Pt.droppass_profile4.KernelEpochKeyRef" 0 [Codec.encode a0, Codec.encode a1]

def Pt.droppass_profile4.KernelEpochKeyRef.dec' : Val → Option (Pt.droppass_profile4.KernelEpochKeyRef)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : U64) fs => some (Pt.droppass_profile4.KernelEpochKeyRef.mk a0 a1)
  | _ => none

theorem Pt.droppass_profile4.KernelEpochKeyRef.law' : ∀ x : Pt.droppass_profile4.KernelEpochKeyRef, Pt.droppass_profile4.KernelEpochKeyRef.dec' (Pt.droppass_profile4.KernelEpochKeyRef.enc' x) = some x
  | Pt.droppass_profile4.KernelEpochKeyRef.mk a0 a1 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.KernelEpochKeyRef.enc', Pt.droppass_profile4.KernelEpochKeyRef.dec', dField_cons]

instance Pt.droppass_profile4.KernelEpochKeyRef.codec' : Codec (Pt.droppass_profile4.KernelEpochKeyRef) := ⟨Pt.droppass_profile4.KernelEpochKeyRef.enc', Pt.droppass_profile4.KernelEpochKeyRef.dec', Pt.droppass_profile4.KernelEpochKeyRef.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.KernelBatchRekeyPlan where
  next_epoch : U64
  next_manifest_rev : U64
  rekey_pending : Bool

def Pt.droppass_profile4.KernelBatchRekeyPlan.enc' : Pt.droppass_profile4.KernelBatchRekeyPlan → Val
  | Pt.droppass_profile4.KernelBatchRekeyPlan.mk a0 a1 a2 => .ctor "Pt.droppass_profile4.KernelBatchRekeyPlan" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2]

def Pt.droppass_profile4.KernelBatchRekeyPlan.dec' : Val → Option (Pt.droppass_profile4.KernelBatchRekeyPlan)
  | .ctor _ _ fs => dField fs fun (a0 : U64) fs => dField fs fun (a1 : U64) fs => dField fs fun (a2 : Bool) fs => some (Pt.droppass_profile4.KernelBatchRekeyPlan.mk a0 a1 a2)
  | _ => none

theorem Pt.droppass_profile4.KernelBatchRekeyPlan.law' : ∀ x : Pt.droppass_profile4.KernelBatchRekeyPlan, Pt.droppass_profile4.KernelBatchRekeyPlan.dec' (Pt.droppass_profile4.KernelBatchRekeyPlan.enc' x) = some x
  | Pt.droppass_profile4.KernelBatchRekeyPlan.mk a0 a1 a2 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.KernelBatchRekeyPlan.enc', Pt.droppass_profile4.KernelBatchRekeyPlan.dec', dField_cons]

instance Pt.droppass_profile4.KernelBatchRekeyPlan.codec' : Codec (Pt.droppass_profile4.KernelBatchRekeyPlan) := ⟨Pt.droppass_profile4.KernelBatchRekeyPlan.enc', Pt.droppass_profile4.KernelBatchRekeyPlan.dec', Pt.droppass_profile4.KernelBatchRekeyPlan.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.LegacyVaultKindP4 where
  | Personal
  | Workspace
  | Shared

def Pt.droppass_profile4.LegacyVaultKindP4.enc' : Pt.droppass_profile4.LegacyVaultKindP4 → Val
  | Pt.droppass_profile4.LegacyVaultKindP4.Personal => .ctor "Pt.droppass_profile4.LegacyVaultKindP4" 0 []
  | Pt.droppass_profile4.LegacyVaultKindP4.Workspace => .ctor "Pt.droppass_profile4.LegacyVaultKindP4" 1 []
  | Pt.droppass_profile4.LegacyVaultKindP4.Shared => .ctor "Pt.droppass_profile4.LegacyVaultKindP4" 2 []

def Pt.droppass_profile4.LegacyVaultKindP4.dec' : Val → Option (Pt.droppass_profile4.LegacyVaultKindP4)
  | .ctor _ k _ => ([Pt.droppass_profile4.LegacyVaultKindP4.Personal, Pt.droppass_profile4.LegacyVaultKindP4.Workspace, Pt.droppass_profile4.LegacyVaultKindP4.Shared] : List (Pt.droppass_profile4.LegacyVaultKindP4))[k]?
  | _ => none

theorem Pt.droppass_profile4.LegacyVaultKindP4.law' : ∀ x : Pt.droppass_profile4.LegacyVaultKindP4, Pt.droppass_profile4.LegacyVaultKindP4.dec' (Pt.droppass_profile4.LegacyVaultKindP4.enc' x) = some x
  | Pt.droppass_profile4.LegacyVaultKindP4.Personal => rfl
  | Pt.droppass_profile4.LegacyVaultKindP4.Workspace => rfl
  | Pt.droppass_profile4.LegacyVaultKindP4.Shared => rfl

instance Pt.droppass_profile4.LegacyVaultKindP4.codec' : Codec (Pt.droppass_profile4.LegacyVaultKindP4) := ⟨Pt.droppass_profile4.LegacyVaultKindP4.enc', Pt.droppass_profile4.LegacyVaultKindP4.dec', Pt.droppass_profile4.LegacyVaultKindP4.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.MigratedRecordState where
  item_id : Str
  ver : U64
  is_tombstone : Bool

def Pt.droppass_profile4.MigratedRecordState.enc' : Pt.droppass_profile4.MigratedRecordState → Val
  | Pt.droppass_profile4.MigratedRecordState.mk a0 a1 a2 => .ctor "Pt.droppass_profile4.MigratedRecordState" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2]

def Pt.droppass_profile4.MigratedRecordState.dec' : Val → Option (Pt.droppass_profile4.MigratedRecordState)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : U64) fs => dField fs fun (a2 : Bool) fs => some (Pt.droppass_profile4.MigratedRecordState.mk a0 a1 a2)
  | _ => none

theorem Pt.droppass_profile4.MigratedRecordState.law' : ∀ x : Pt.droppass_profile4.MigratedRecordState, Pt.droppass_profile4.MigratedRecordState.dec' (Pt.droppass_profile4.MigratedRecordState.enc' x) = some x
  | Pt.droppass_profile4.MigratedRecordState.mk a0 a1 a2 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.MigratedRecordState.enc', Pt.droppass_profile4.MigratedRecordState.dec', dField_cons]

instance Pt.droppass_profile4.MigratedRecordState.codec' : Codec (Pt.droppass_profile4.MigratedRecordState) := ⟨Pt.droppass_profile4.MigratedRecordState.enc', Pt.droppass_profile4.MigratedRecordState.dec', Pt.droppass_profile4.MigratedRecordState.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.MigrationStepP4 where
  | NotStarted
  | ShadowSnapshot
  | DeterministicIdMap
  | DualWriteShadow
  | ParityVerify
  | CutoverHead
  | Completed

def Pt.droppass_profile4.MigrationStepP4.enc' : Pt.droppass_profile4.MigrationStepP4 → Val
  | Pt.droppass_profile4.MigrationStepP4.NotStarted => .ctor "Pt.droppass_profile4.MigrationStepP4" 0 []
  | Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot => .ctor "Pt.droppass_profile4.MigrationStepP4" 1 []
  | Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap => .ctor "Pt.droppass_profile4.MigrationStepP4" 2 []
  | Pt.droppass_profile4.MigrationStepP4.DualWriteShadow => .ctor "Pt.droppass_profile4.MigrationStepP4" 3 []
  | Pt.droppass_profile4.MigrationStepP4.ParityVerify => .ctor "Pt.droppass_profile4.MigrationStepP4" 4 []
  | Pt.droppass_profile4.MigrationStepP4.CutoverHead => .ctor "Pt.droppass_profile4.MigrationStepP4" 5 []
  | Pt.droppass_profile4.MigrationStepP4.Completed => .ctor "Pt.droppass_profile4.MigrationStepP4" 6 []

def Pt.droppass_profile4.MigrationStepP4.dec' : Val → Option (Pt.droppass_profile4.MigrationStepP4)
  | .ctor _ k _ => ([Pt.droppass_profile4.MigrationStepP4.NotStarted, Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot, Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap, Pt.droppass_profile4.MigrationStepP4.DualWriteShadow, Pt.droppass_profile4.MigrationStepP4.ParityVerify, Pt.droppass_profile4.MigrationStepP4.CutoverHead, Pt.droppass_profile4.MigrationStepP4.Completed] : List (Pt.droppass_profile4.MigrationStepP4))[k]?
  | _ => none

theorem Pt.droppass_profile4.MigrationStepP4.law' : ∀ x : Pt.droppass_profile4.MigrationStepP4, Pt.droppass_profile4.MigrationStepP4.dec' (Pt.droppass_profile4.MigrationStepP4.enc' x) = some x
  | Pt.droppass_profile4.MigrationStepP4.NotStarted => rfl
  | Pt.droppass_profile4.MigrationStepP4.ShadowSnapshot => rfl
  | Pt.droppass_profile4.MigrationStepP4.DeterministicIdMap => rfl
  | Pt.droppass_profile4.MigrationStepP4.DualWriteShadow => rfl
  | Pt.droppass_profile4.MigrationStepP4.ParityVerify => rfl
  | Pt.droppass_profile4.MigrationStepP4.CutoverHead => rfl
  | Pt.droppass_profile4.MigrationStepP4.Completed => rfl

instance Pt.droppass_profile4.MigrationStepP4.codec' : Codec (Pt.droppass_profile4.MigrationStepP4) := ⟨Pt.droppass_profile4.MigrationStepP4.enc', Pt.droppass_profile4.MigrationStepP4.dec', Pt.droppass_profile4.MigrationStepP4.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.MigrationStateP4 where
  ws : Str
  vault_id : Str
  step : Pt.droppass_profile4.MigrationStepP4
  total_items : I32
  mapped_items : I32
  verified_items : I32
  mismatches : I32
  tombstones_preserved : I32

def Pt.droppass_profile4.MigrationStateP4.enc' : Pt.droppass_profile4.MigrationStateP4 → Val
  | Pt.droppass_profile4.MigrationStateP4.mk a0 a1 a2 a3 a4 a5 a6 a7 => .ctor "Pt.droppass_profile4.MigrationStateP4" 0 [Codec.encode a0, Codec.encode a1, Codec.encode a2, Codec.encode a3, Codec.encode a4, Codec.encode a5, Codec.encode a6, Codec.encode a7]

def Pt.droppass_profile4.MigrationStateP4.dec' : Val → Option (Pt.droppass_profile4.MigrationStateP4)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Str) fs => dField fs fun (a2 : Pt.droppass_profile4.MigrationStepP4) fs => dField fs fun (a3 : I32) fs => dField fs fun (a4 : I32) fs => dField fs fun (a5 : I32) fs => dField fs fun (a6 : I32) fs => dField fs fun (a7 : I32) fs => some (Pt.droppass_profile4.MigrationStateP4.mk a0 a1 a2 a3 a4 a5 a6 a7)
  | _ => none

theorem Pt.droppass_profile4.MigrationStateP4.law' : ∀ x : Pt.droppass_profile4.MigrationStateP4, Pt.droppass_profile4.MigrationStateP4.dec' (Pt.droppass_profile4.MigrationStateP4.enc' x) = some x
  | Pt.droppass_profile4.MigrationStateP4.mk a0 a1 a2 a3 a4 a5 a6 a7 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.MigrationStateP4.enc', Pt.droppass_profile4.MigrationStateP4.dec', dField_cons]

instance Pt.droppass_profile4.MigrationStateP4.codec' : Codec (Pt.droppass_profile4.MigrationStateP4) := ⟨Pt.droppass_profile4.MigrationStateP4.enc', Pt.droppass_profile4.MigrationStateP4.dec', Pt.droppass_profile4.MigrationStateP4.law', _, fun _ _ h => h⟩

inductive Pt.droppass_profile4.LegacyRoleP4 where
  | LegacyOwner
  | LegacyAdmin
  | LegacyEditor
  | LegacyViewer

def Pt.droppass_profile4.LegacyRoleP4.enc' : Pt.droppass_profile4.LegacyRoleP4 → Val
  | Pt.droppass_profile4.LegacyRoleP4.LegacyOwner => .ctor "Pt.droppass_profile4.LegacyRoleP4" 0 []
  | Pt.droppass_profile4.LegacyRoleP4.LegacyAdmin => .ctor "Pt.droppass_profile4.LegacyRoleP4" 1 []
  | Pt.droppass_profile4.LegacyRoleP4.LegacyEditor => .ctor "Pt.droppass_profile4.LegacyRoleP4" 2 []
  | Pt.droppass_profile4.LegacyRoleP4.LegacyViewer => .ctor "Pt.droppass_profile4.LegacyRoleP4" 3 []

def Pt.droppass_profile4.LegacyRoleP4.dec' : Val → Option (Pt.droppass_profile4.LegacyRoleP4)
  | .ctor _ k _ => ([Pt.droppass_profile4.LegacyRoleP4.LegacyOwner, Pt.droppass_profile4.LegacyRoleP4.LegacyAdmin, Pt.droppass_profile4.LegacyRoleP4.LegacyEditor, Pt.droppass_profile4.LegacyRoleP4.LegacyViewer] : List (Pt.droppass_profile4.LegacyRoleP4))[k]?
  | _ => none

theorem Pt.droppass_profile4.LegacyRoleP4.law' : ∀ x : Pt.droppass_profile4.LegacyRoleP4, Pt.droppass_profile4.LegacyRoleP4.dec' (Pt.droppass_profile4.LegacyRoleP4.enc' x) = some x
  | Pt.droppass_profile4.LegacyRoleP4.LegacyOwner => rfl
  | Pt.droppass_profile4.LegacyRoleP4.LegacyAdmin => rfl
  | Pt.droppass_profile4.LegacyRoleP4.LegacyEditor => rfl
  | Pt.droppass_profile4.LegacyRoleP4.LegacyViewer => rfl

instance Pt.droppass_profile4.LegacyRoleP4.codec' : Codec (Pt.droppass_profile4.LegacyRoleP4) := ⟨Pt.droppass_profile4.LegacyRoleP4.enc', Pt.droppass_profile4.LegacyRoleP4.dec', Pt.droppass_profile4.LegacyRoleP4.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.MigratedMemberP4 where
  sub : Str
  role : Pt.droppass_profile4.MemberRole

def Pt.droppass_profile4.MigratedMemberP4.enc' : Pt.droppass_profile4.MigratedMemberP4 → Val
  | Pt.droppass_profile4.MigratedMemberP4.mk a0 a1 => .ctor "Pt.droppass_profile4.MigratedMemberP4" 0 [Codec.encode a0, Codec.encode a1]

def Pt.droppass_profile4.MigratedMemberP4.dec' : Val → Option (Pt.droppass_profile4.MigratedMemberP4)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Pt.droppass_profile4.MemberRole) fs => some (Pt.droppass_profile4.MigratedMemberP4.mk a0 a1)
  | _ => none

theorem Pt.droppass_profile4.MigratedMemberP4.law' : ∀ x : Pt.droppass_profile4.MigratedMemberP4, Pt.droppass_profile4.MigratedMemberP4.dec' (Pt.droppass_profile4.MigratedMemberP4.enc' x) = some x
  | Pt.droppass_profile4.MigratedMemberP4.mk a0 a1 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.MigratedMemberP4.enc', Pt.droppass_profile4.MigratedMemberP4.dec', dField_cons]

instance Pt.droppass_profile4.MigratedMemberP4.codec' : Codec (Pt.droppass_profile4.MigratedMemberP4) := ⟨Pt.droppass_profile4.MigratedMemberP4.enc', Pt.droppass_profile4.MigratedMemberP4.dec', Pt.droppass_profile4.MigratedMemberP4.law', _, fun _ _ h => h⟩

structure Pt.droppass_profile4.LegacyMemberP4 where
  sub : Str
  legacy_role : Pt.droppass_profile4.LegacyRoleP4

def Pt.droppass_profile4.LegacyMemberP4.enc' : Pt.droppass_profile4.LegacyMemberP4 → Val
  | Pt.droppass_profile4.LegacyMemberP4.mk a0 a1 => .ctor "Pt.droppass_profile4.LegacyMemberP4" 0 [Codec.encode a0, Codec.encode a1]

def Pt.droppass_profile4.LegacyMemberP4.dec' : Val → Option (Pt.droppass_profile4.LegacyMemberP4)
  | .ctor _ _ fs => dField fs fun (a0 : Str) fs => dField fs fun (a1 : Pt.droppass_profile4.LegacyRoleP4) fs => some (Pt.droppass_profile4.LegacyMemberP4.mk a0 a1)
  | _ => none

theorem Pt.droppass_profile4.LegacyMemberP4.law' : ∀ x : Pt.droppass_profile4.LegacyMemberP4, Pt.droppass_profile4.LegacyMemberP4.dec' (Pt.droppass_profile4.LegacyMemberP4.enc' x) = some x
  | Pt.droppass_profile4.LegacyMemberP4.mk a0 a1 => by simp (maxSteps := 10000000) only [Pt.droppass_profile4.LegacyMemberP4.enc', Pt.droppass_profile4.LegacyMemberP4.dec', dField_cons]

instance Pt.droppass_profile4.LegacyMemberP4.codec' : Codec (Pt.droppass_profile4.LegacyMemberP4) := ⟨Pt.droppass_profile4.LegacyMemberP4.enc', Pt.droppass_profile4.LegacyMemberP4.dec', Pt.droppass_profile4.LegacyMemberP4.law', _, fun _ _ h => h⟩
