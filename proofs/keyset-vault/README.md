# Profile 4 keyset and vault proofs

Run these checks from the DropPass root on Linux with Git, Python 3, elan,
the Pion native toolchain, and access to the locked package dependencies.
Use a clean checkout of [Pion 0.4.2](https://github.com/AFK-surf/pion/tree/052cf6d59dfa2d7e75afd29a7776168c477fe9b7)
and the corresponding compiler. Keep the application CI compiler pin separate.

```sh
export PION_SRC=/absolute/path/to/pion
export PIONC=/absolute/path/to/pionc
"$PIONC" test --locked packages/profile4
"$PIONC" check --locked --target wasm32 --include-tests packages/profile4
python3 proofs/keyset-vault/verify.py
```

The script uses Lean 4.36.0 and the Pion Lake manifest. It checks out the
Aeneas revision pinned in [verify.py](verify.py) on first use. Set `AENEAS_DIR`
to an existing checkout's `backends/lean` directory to reuse it. For Pion's
Linux dependency bundles, point `AENEAS_DIR` at the corresponding seeded
backend, `LEAN_PACKAGES_SEED` at the prepared Lake packages, and
`LEAN_SEED_OVERRIDES` at their matching `package-overrides.json`. Only use
trusted seeds.

Each run checks production edges with `pionc query callers`, then uses
`pionc extract-lean --locked --only droppass_profile4::<name>` for each root
in a single invocation. Inspect the unmodified output via `.deps/generated`.
The project builds the extracted `Pt` and `Px` modules, PionLean and the
proofs with `lake build DropPass`. It generates `.deps/CheckAxioms.lean`
and checks the output of `#print axioms` for every theorem against
`propext`, `Classical.choice` and `Quot.sound`. For proof-only edits, run
`lake build DropPass` here after the first extraction. Rerun the script for
any Pion change and for the final axiom report.

## What is checked

| Production path | Lean result |
| --- | --- |
| `encode_account_keyset` and `p4_keyset_body_bytes` | [Upload](DropPass/Upload.lean) fixes every field of the extracted account, recovery, device and box constructors. The signed body has eight fields. The upload adds only its signature. No password, salt or local KDF parameters are part of the schema. |
| `activate_keyset_cas`, `verify_account_keyset` and `validate_keyset_update` | [Keyset](DropPass/Keyset.lean) characterizes successful decisions in both directions. [Authority](DropPass/Authority.lean) proves single activation at version one, strict version growth, signature requirements, replay rejection, and the previous signer's authorization for each changed key or skipped version. |
| `p4_verify_recovery_endorsement` | [Endorsement](DropPass/Endorsement.lean) proves byte-level binding to the subject, endorsed version, user signing and encryption keys, recovery public key and recovery signing key. It resolves byte handles by contents across heaps. |
| `open_recovery_envelope` | [Authority](DropPass/Authority.lean) requires the locally expected signing key, the self-endorsement at the sealed version and both public keys derived from the recovered root. A carried envelope still opens with the original kit. |
| `p4_read_committed` | [Committed](DropPass/Committed.lean) follows the extracted head check and Pion map load. A successful read returns the supplied buffer and the accepted watermark. Its digest must occur at the requested in-range index in the correct reference map. An unreferenced candidate cannot be returned. |
| `p4_accept_head`, `p4_apply_commit` and `p4_accept_record` | [Vault](DropPass/Vault.lean) proves monotone head counters over interleaved histories, same-sequence pinning (with monotonic pinning of `log_refs_hash` once set past empty or `P4_EMPTY_REFS_HASH`, covering both `log_refs` and `manifest_refs`), exact base and nonwrapping successor, and retention of deletion versions. Neither an old write nor a live value or blob at the deleted version can revive a field. |
| `p4_seal_record` and `p4_open_record` | [Aad](DropPass/Aad.lean) and [Cbor](DropPass/Cbor.lean) prove injectivity in the domain, vault, epoch, item, field and version. The authenticated domain must agree with the encrypted kind. |

## Wire and state rules

* The original four recovery fields encode a current endorsement. A fifth
  field records an earlier `endorsed_key_version` for an unchanged envelope.
  Only an adjacent, same-key device edit can carry it. Decryption and
  verification use that original version. A fresh endorsement covers the
  candidate version, so an offline client can accept an arbitrarily large
  forward jump when its trusted signer approves that exact candidate.
* A signer transfer uses six fields. The new signer self-endorses the same
  tuple authorized by the old signer's `transfer_authorization`. Both
  signatures are preserved on subsequent routine edits. For a membership
  rotation requiring approval by the prior signer, use the transfer
  signature on signer change and the ordinary endorsement otherwise.
  Several successive signer changes can require intermediate authorizations.
  An earlier receipt alone cannot authorize a jump.
* `max_manifest_rev = 0` denotes an unpinned watermark. The first accepted
  head pins the manifest hash and generation even at sequence zero. An empty or
  genesis `P4_EMPTY_REFS_HASH` refs digest may be replaced once at the same
  sequence by the canonical digest of both `log_refs` and `manifest_refs`
  (`droppass/p4-refs/v4`); once pinned, conflicting digests or reverting to
  `P4_EMPTY_REFS_HASH` are rejected. Historical records may use earlier epochs
  without lowering the head pin, while per-field `seen_epochs` blocks accepting
  an older epoch for a field after a newer epoch was already accepted.
  The encrypted record version is per `(vault_id, item_id, field_key)`.
  A deliberate new write based on the current deletion version remains possible.
* Live values and blob references retain the six-element CBOR AAD
  `[4, vault_id, epoch, item_id, field_key, ver]`. Encrypted deletions append
  the text `"tombstone"`. The kind stays encrypted. Pre-release tombstones
  using the live domain are rejected. Old account records that lack a valid
  self-endorsement or omit a required carried version must be reissued.

## Boundaries

These are decision and representation proofs. The schema claim concerns
field selection. It gives no secrecy guarantee for arbitrary field contents.
The signature oracle, decryption, root derivation and digest computation
abstract the external operations. A device signature alone cannot satisfy
a missing recovery approval. No assumption about breaking or constructing
a cryptographic primitive enters the proofs.

The CBOR proof covers definite arrays, unsigned 64-bit integers, byte strings
and text with representable byte lengths. It proves the encoding properties
from first principles. The general codec implementation, byte lookup and
per-field array indexing remain runtime boundaries. The native tests cover
integer widths, UTF-8 lengths, a shared recovery wire vector and cross-field
updates. The caller check detects missing edges. It does not prove argument
wiring or the implementations of these adapters.

`VaultReadHeadP4` describes one decoded snapshot. The digest is over the
immutable storage entry, including its metadata. A manifest HTTP body alone
is insufficient. The Gleam HTTP service uses the same head for membership
and object selection. Its implementation, storage CAS and network behavior
are outside this package and tested separately with the server routes. Lean checks the Pion decisions.
