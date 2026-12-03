import Lake
open Lake DSL

package «open_theory» where
  -- Lean / Mathlib 4.35.0. Blueprint lives in blueprint/ (leanblueprint).

-- formal/: the mathematics, the claim templates and the soundness of every check.
-- `OpenTheory` is the root module (formal/OpenTheory.lean); `Core` owns formal/core/<Layer>/:
-- Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs, each importing only the layers
-- before it (tests/regression/check_layers.py).
@[default_target]
lean_lib «OpenTheory» where
  srcDir := "formal"

lean_lib «Core» where
  srcDir := "formal/core"
  globs := #[`Checks, `Foundations, `Models, `Assumptions, `Properties, `Theory, `Bridge, `Scopes, `Specs].map .andSubmodules

-- formal/certificates/: kernel-checked certificate instances (generated data + one theorem each),
-- written by the producers of open-theory-org/open-theory-methods.
@[default_target]
lean_lib «CertifiedDigits» where
  srcDir := "formal/certificates"

require TorchLean from git
  "https://github.com/lean-dojo/TorchLean.git" @ "1c08e752b722e3fd331bb487253ec5880ca0703c"

-- Resolution's Hironaka formalization, tag `v4.35.0` (same Mathlib commit as ours).
-- Only `Hironaka.Resolution.Standard.Analytic` is imported (`Theory/Training/Singular/Resolution.lean`).
require hironaka from git
  "https://github.com/resolutionorg/hironaka.git" @ "044d89c9455859446fc5e986667319f910e15f4b"

-- Lean-MoDS StatsMLlib on the same Mathlib commit as ours: Rademacher complexity, Dudley's entropy
-- integral, uniform deviation with confidence, ERM generalization. Statements reused through
-- wrappers in `Theory/Learning/` (docs/architecture/dependency-status.md).
require StatsMLlib from git
  "https://github.com/Lean-MoDS/StatsMLlib.git" @ "edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f"

-- Keep Mathlib last: its support-package revisions take precedence.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_exe audit_axioms where
  root := `verifier.backends.formal.audit_axioms

-- Certificate decision procedures as compiled code (core Lean only, no Mathlib).
lean_exe ot_check where
  root := `verifier.backends.formal.ot_check

-- Narrow, provenance-recorded StatLean port for finite-class PAC bounds.
lean_lib StatLean where
  srcDir := "formal/vendors/StatLean"

-- Narrow, provenance-recorded SLT port: matrix perturbation infrastructure
-- (Courant–Fischer, Eckart–Young–Mirsky, Weyl, Davis–Kahan).
lean_lib SLT where
  srcDir := "formal/vendors/SLT"

-- The kernel lane of the fast verifier: certificate checks from `Checks.Registry`, evaluated by
-- the kernel in a core-only environment.
lean_exe ot_kernel where
  root := `verifier.backends.formal.kernel_check
