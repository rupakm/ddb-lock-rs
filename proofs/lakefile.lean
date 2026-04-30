import Lake
open Lake DSL

/-!
Lean bridge package for `ddb-lock-rs`.

Depends on Leslie (at a sibling path on disk) for the abstract `MsgLeaseLock`
model. Consumes the Verus-verified `ddb-lock-core-verify` crate's contracts
as axioms in `VerusContracts.lean`, then builds a refinement proof to Leslie.

The `generated/` subdirectory is emit-lean output from the Verus bridge and
is NOT part of this library target yet (see `proofs/README.md`).
Phase 2 scope: `VerusContracts`, `SimRel`, `Refinement`. Sorries allowed
in proofs only; every definition must type-check.
-/

-- Track leslie's `main` from GitHub. The actual rev is locked in
-- `lake-manifest.json` and bumped via `lake update leslie`.
require leslie from git "https://github.com/rupakm/leslie" @ "main"

package «ddbLockBridge» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

@[default_target]
lean_lib «DdbLockBridge» where
  -- Library modules live under `DdbLockBridge/`.

/-- Verus-emitted Lean bridge infrastructure. The `generated/` directory
contains `GeneratedBridge.lean` (opaque `VerusTy`, `verusField`, etc. —
the shape translation primitives used by `DdbLockBridge.VerusTranslation`)
plus the raw per-function contract stubs `GeneratedStandalone.lean` /
`GeneratedVCs.lean`. Only `GeneratedBridge` is compiled here; the
standalone/VCs files use typeclass features (Inhabited on `VerusTy`,
Decidable equality, Set/Ghost wrapping) that haven't been taught to the
emit-lean backend yet — see `docs/retrospective-scaling.md` §1.

For §12 D3.5 (Flavor A — eliminate hand-transcribed Lean contract axioms),
we import `GeneratedBridge` into `DdbLockBridge.VerusTranslation` and
restate the three protocol theorems (`acquire_nonblock` / `heartbeat` /
`release`) in that file as per-conjunct generated-side axioms. Those
axioms are the translation-layer trust edges that the domain-typed
contract theorems in `VerusContracts.lean` derive from. -/
lean_lib «VerusGenerated» where
  srcDir := "generated"
  roots := #[`GeneratedBridge, `GeneratedStandalone]
