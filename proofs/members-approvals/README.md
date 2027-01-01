# Profile 4 members, approvals, and migration proofs

Run these checks from the DropPass root with Git, Python 3, elan,
a clean checkout of [Pion 0.4.2](https://github.com/AFK-surf/pion/tree/052cf6d59dfa2d7e75afd29a7776168c477fe9b7),
and the corresponding `pionc` binary. Keep the application CI compiler pin separate.

```sh
export PION_SRC=/absolute/path/to/pion
export PIONC=/absolute/path/to/pionc
./proofs/members-approvals/verify.sh
```

The script checks `pionc`, Aeneas (`2e3d4488280bb8a95411db81019a7854a784861f`),
and `PION_SRC` (`052cf6d59dfa2d7e75afd29a7776168c477fe9b7`). It restores
`PionLean/` from `PION_SRC/lean/PionLean` (or a sparse clone when `PION_SRC`
is unset), runs `pionc test packages/profile4 --json`, extracts the 28 pure
kernel items into `Pt/` and `Px/` via `pionc extract-lean --only`, checks for
forbidden proof terms (`sorry`, `admit`, `sorryAx`, `bv_decide`,
`native_decide`, `unsafe`, and custom `axiom` declarations including indented
forms), builds `Pt`, `Px`, `Models`, and `DropPassProofs`, and enforces a
strict `#print axioms` allowlist (`propext`, `Classical.choice`, `Quot.sound`)
on all 42 theorems listed in [CheckAxioms.lean](CheckAxioms.lean).
`PionLean/`, `Pt/`, `Px/`, `.lake/`, and `.deps/` are ignored by Git.

## What is checked

| Kernel area | Extracted items / proofs |
| --- | --- |
| Membership, pinning, role guards, and batch rekey | [MembersProofs.lean](DropPassProofs/MembersProofs.lean) and [MembersApprovalsProgram.lean](DropPassProofs/MembersApprovalsProgram.lean) verify pin mismatch rejection, strict pinning soundness/completeness, role change guards, `p4k_verify_self_rotation_transition` (member fields and roles only), batch rekey safety (`batch_rekey_master_safety_program` proves epoch/rev bump, `rekey_pending = false`, ≥ 1 Owner, exclusion of removed/unpinned members, current-epoch coverage, and survivor historical key retention; Member/Admin guards for `extra_removals` are proved in the model theorem `Members.batch_rekey_master_safety`), and succession liveness under `pending_removals`. |
| Approvals and standing plugin grants | [ApprovalsProofs.lean](DropPassProofs/ApprovalsProofs.lean) verifies `1 <= ttl_secs <= 86400`, overflow-safe expiry, terminal-state irreversibility (`p4k_decide_approval_cas`), memory-only non-disk ephemeral key checks, and revocation/boolean gating inside `p4k_submit_approval` and `p4k_decide_approval_cas`. |
| Lossless migration | [MigrationProofs.lean](DropPassProofs/MigrationProofs.lean) verifies injectivity of `p4k_legacy_vault_kind_tag` and `p4k_encode_tagged_id_preimage`, role rank monotonicity / no escalation, subset preservation with Owner presence, tombstone-dominating merge (`p4k_merge_migrated_record`), and strict 7-step transition order (`p4_advance_migration`). |
| Refinement (`prefine`) | [MembersApprovalsRefine.lean](DropPassProofs/MembersApprovalsRefine.lean) links the 28 extracted `Px.droppass_profile4.*` definitions to the pure Lean models in [MembersApprovals.lean](Models/MembersApprovals.lean). |

## Boundaries and prerequisites before enabling `/v4/`

These are proofs of pure decision kernels with explicit boolean/hash inputs.
They do **not** prove wrapper argument wiring, cryptographic primitives,
transport/storage CAS behavior, or the Pion-to-Lean extractor / `PionLean`
semantics. Key gaps that must be closed before enabling `/v4/` in production:

* **Approval wrapper wiring**: `p4_decide_approval_cas` in
  `packages/profile4/src/approvals_p4.pion` currently checks only signature
  length and passes hardcoded `true` for `caller_registered`,
  `caller_sig_valid`, and `approver_sig_valid`, plus `""` for
  `caller_disk_pk_hash`. `p4_seal_approval_response` does not yet accept server
  time, revocation lists, or plugin grant authority. `p4k_submit_approval` also
  takes no clock parameter to reject far-future `created_at` timestamps.
* **Uncalled extracted items**: 8 of the 28 extracted items currently have no
  production caller in `packages/profile4` (`p4k_mark_member_departed`,
  `p4k_migrate_members`, `p4k_map_legacy_role`, `p4k_migrated_member_exists`,
  `p4k_legacy_role_rank`, `p4k_member_role_rank`,
  `p4k_is_terminal_approval_status`, `migration_step_index`).
* **Manifest transition wrapper & key list**: removal, succession, and role
  checks in `p4_verify_manifest_transition` lie outside the extracted proof,
  and `p4k_verify_self_rotation_transition` checks member fields/roles only
  (not `epoch_keys`). `p4_remove_member_and_rekey` recomputes `next_keys`
  instead of using the kernel's returned list.
* **Liveness preconditions & history pruning**: `batch_rekey_liveness_no_permanent_freeze`
  requires every member in `members` (including departing ones) to match `pins`
  and at least one pinned survivor. Manifest epoch-key history currently grows
  unboundedly; pruning before hitting the manifest size limit requires updating
  both the implementation and the historical-key retention theorem clause.
* **Member key-version persistence**: `MemberKeyRotationProof.key_version` is
  not yet persisted in pins or manifest member records to block replaying an
  older endorsed keyset version.
* **Verification script scope**: `verify.sh` checks exact theorem coverage
  for the 42 `#print axioms` targets in `CheckAxioms.lean`. It does not run
  a caller-edge check like `proofs/keyset-vault/verify.py`.
