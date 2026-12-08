import Problems.Taxonomy
import Problems.Dominance
import Theorems.Frontiers.OpenClaims
import Theorems.Frontiers.Core
import Theorems.Frontiers.Bridge

/-! # Unified Pareto Frontier, Cross-Family Dominance DAG & Open-Claim Synthesis (`Theorems.Frontiers`)

Layer 5 (`Theorems.Frontiers`) is the single canonical synthesis entry point over the entire
Stage 3 `formal/core/Theorems/` library — with **zero legacy imports** and **zero `sorry`**.

It unites three cleanly separated modules:
1. **`Theorems.Frontiers.OpenClaims`**: all **11** first-class zero-`sorry` `Problems.OpenClaim`
   targets across General DL (3 relocated & re-grounded from legacy `PredictiveTheoryMaster`),
   Singular Learning Theory (2), Sparse Parity (1), and Modular Arithmetic (5), each carrying a
   kernel-proved Tier-A non-vacuity witness (`all_11_openClaims_nonvacuous`), plus the
   kernel-proved exact `c = 1` resolution of unconstrained Wasserstein-1 stability-transfer
   tightness (`wasserstein1_unconstrained_tightness_theoremFamily`).
2. **`Theorems.Frontiers.Core`**: the curated Pareto-maximal `Problems.TheoremFamily` catalog and
   kernel-checked cross-module dominance DAG (`Problems.Dominates` / `StrictlyDominates` /
   `DominatesVia` / `DomEquiv`) across Problem Families 1–8 (`Identifiability`, `Approximation`,
   `Landscape`, `Optimization`, `Representation`, `Generalization`, `Robustness`, `Limits`) and
   both research instance labs (`Instances.ModArith`, `Instances.SparseParity`), including 16 new
   kernel-proved cross-family and transitive-closure dominance edges.
3. **`Theorems.Frontiers.Bridge`**: the curated Systematic Quantitative Bridge frontier catalog
   (Family 9 + `ModArith.Bridge` + `SparseParity.Bridge`) covering all 6 Bridge certificate types
   (`WhiteBoxCert`, `LocalToGlobalCert`, `BlackBoxTesterCert`, `NearTransferContract`,
   `CoupledEmpiricalBridgeContract`, `UntestableCert`) and the cross-module Bridge dominance DAG
   (including `generalChain_dominates_sparseParity_singletonAdaptive`).
-/

noncomputable section

open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems

namespace OpenTheory.Theorems.Frontiers

/-! ## Complete 9-Family Problem Taxonomy Coverage -/

/-- The complete list of all 9 canonical `Problems.ProblemFamily` pillars covered by the
`Theorems.Frontiers` Pareto catalog (`Core` covers Families 1–8; `Bridge` covers Family 9). -/
def allProblemFamilies : List ProblemFamily :=
  [ .identifiability,
    .approximation,
    .landscape,
    .optimization,
    .representation,
    .generalization,
    .robustness,
    .limits,
    .bridge ]

/-- Every `Problems.ProblemFamily` appears exactly once in `allProblemFamilies` (length 9, nodup). -/
theorem allProblemFamilies_complete :
    allProblemFamilies.length = 9 ∧
    allProblemFamilies.Nodup ∧
    ∀ F : ProblemFamily, F ∈ allProblemFamilies := by
  refine ⟨rfl, by decide, fun F => ?_⟩
  cases F <;> simp [allProblemFamilies]

/-! ## Unified 11-Target Zero-`sorry` `OpenClaim` Frontier Entry Points -/

/-- Re-exported enumeration of all 11 canonical zero-`sorry` `Problems.OpenClaim` targets. -/
abbrev OpenClaimId := OpenClaims.OpenClaimId

/-- Re-exported indexed lookup of all 11 first-class `Problems.OpenClaim` records. -/
abbrev openClaimAt := @OpenClaims.openClaimAt

/-- Re-exported Tier-A non-vacuity theorem covering all 11 open claims uniformly. -/
abbrev all_openClaims_nonvacuous := @OpenClaims.all_11_openClaims_nonvacuous

/-- Re-exported completeness of the 11-target open-claim index list. -/
abbrev allOpenClaimIds_complete := @OpenClaims.allOpenClaimIds_complete

/-- Re-exported kernel-proved resolution of unconstrained `c = 1` Wasserstein-1 transfer tightness. -/
abbrev wasserstein1_unconstrained_tightness :=
  @OpenClaims.wasserstein1_unconstrained_tightness_theoremFamily

/-! ## Finite Pareto Completeness & Antichain Soundness for Frontier Registries -/

/-- Any finite collection `ℱ` of `TheoremFamily` records registered in `Theorems.Frontiers`
admits a Pareto-maximal dominating representative in `ParetoFrontier` whose proof entails every
dominated member's guarantee via `Problems.Dominates.implies_holds`. -/
theorem exists_pareto_dominating_theoremFamily {S : Type*}
    (ℱ : Finset (TheoremFamily S)) {T : TheoremFamily S} (hT : T ∈ ℱ) :
    ∃ Tstar ∈ ℱ,
      Tstar.toClaimSpec ∈ ParetoFrontier (TheoremFamily.toClaimSpec '' (ℱ : Set (TheoremFamily S))) ∧
      Dominates Tstar.toClaimSpec T.toClaimSpec ∧
      Holds T.region T.conclusion := by
  classical
  have hmem : T.toClaimSpec ∈ ℱ.image TheoremFamily.toClaimSpec := Finset.mem_image_of_mem _ hT
  obtain ⟨Cstar, hCstar_pf, hCstar_dom⟩ :=
    exists_pareto_dominating_of_finite (ℱ.image TheoremFamily.toClaimSpec) hmem
  have hCstar_in : Cstar ∈ ℱ.image TheoremFamily.toClaimSpec := paretoFrontier_subset _ hCstar_pf
  obtain ⟨Tstar, hTstar_in, hTstar_eq⟩ := Finset.mem_image.mp hCstar_in
  rw [Finset.coe_image] at hCstar_pf
  rw [← hTstar_eq] at hCstar_pf hCstar_dom
  exact ⟨Tstar, hTstar_in, hCstar_pf, hCstar_dom, hCstar_dom.implies_holds Tstar.proved⟩

/-- Resolving any open target `idx : OpenClaimId` via a dominating proved `TheoremFamily`
automatically certifies both the open claim's guarantee (`TheoremFamily`) and non-vacuity of the
dominating theorem's admissible region (`Assumptions.Lattice.Witnessed`). -/
theorem openClaim_subsumption_transfers_witness
    (C_mlp C_mi c_w1 C_wor : ℝ) (α_mi C_w C_T C_n p_w : ℕ) (idx : OpenClaimId)
    (T : TheoremFamily (OpenClaims.openClaimCarrier idx))
    (hsub : (openClaimAt C_mlp C_mi c_w1 C_wor α_mi C_w C_T C_n p_w idx).isSubsumedBy T) :
    Witnessed T.region ∧
    Holds (openClaimAt C_mlp C_mi c_w1 C_wor α_mi C_w C_T C_n p_w idx).region
      (openClaimAt C_mlp C_mi c_w1 C_wor α_mi C_w C_T C_n p_w idx).conclusion :=
  ⟨OpenClaim.witnessed_of_subsumed hsub,
   (OpenClaim.resolveOfSubsumed _ T hsub).proved⟩

end OpenTheory.Theorems.Frontiers
