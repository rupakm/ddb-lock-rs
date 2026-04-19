import Lake
open Lake DSL

/-!
Lean bridge package for `ddb-lock-rs`.

Depends on Leslie (at a sibling path on disk) for the abstract `MsgLeaseLock`
model. Consumes the Verus-verified `ddb-lock-core-verify` crate's contracts
as axioms in `VerusContracts.lean`, then builds a refinement proof to Leslie.

The `generated/` subdirectory is emit-lean output from the Verus bridge and
is NOT part of this library target yet (see `lean-bridge/README.md`).
Phase 2 scope: `VerusContracts`, `SimRel`, `Refinement`. Sorries allowed
in proofs only; every definition must type-check.
-/

require leslie from ".." / ".." / "leslie"

package «ddbLockBridge» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

@[default_target]
lean_lib «DdbLockBridge» where
  -- Library modules live under `DdbLockBridge/`.
