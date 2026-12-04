import Bridge.Generative.Registry
import Bridge.Instances.ModArith.GroupLawTester
import Bridge.Instances.ModArith.FoldedModTester
import Bridge.Instances.ModArith.ModArithTransferAndEmpirical

/-! # Layer-3 Modular-Addition Quantitative Bridge Registry (`Bridge/Instances/ModArith/Registry.lean`)

Kernel-verified Bridge registry extension indexing all 4 Layer-3 Modular-Addition Bridge modules
(`GroupLawTester`, `FoldedModTester`, `ModArithTransferAndEmpirical`, `Registry`) without introducing
any ModArith dependencies into Layer-1 `Bridge/Generative/Registry.lean`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Bridge
open OpenTheory.Bridge.Generative
open scoped ENNReal

namespace OpenTheory.Bridge.Instances.ModArith

def modArithBridgeCatalog : List BridgeRegistryEntry :=
  [
    { entryId := "bridge-relabel-group-law"
      bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["relabel-group-law"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "p ^ 3"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroupCheck_localToGlobal_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_near_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.groupLawTester_relabel_invariant_summary" ]
      notes := "π-invariant abelian group-law tester (commutativity, associativity, left cancellation) for Task 1" },
    { entryId := "bridge-relabel-comm-sharp"
      bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["commutative"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1/2 (O(1), independent of p)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_half",
          "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_const",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp_query_complexity" ]
      notes := "Dimension-free O(1/ε² log(1/δ)) commutativity tester with sharp constant 1/2 independent of p" },
    { entryId := "bridge-folded-mod-tester"
      bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["folded-mod-add"]
      againstPrimitives := ["relabel-group-law"]
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "p ^ 3 (counting constant; full-table verifier: p² queries & O(p!) permutation search per check, NOT O(1)-query local)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.groupLawTester_rejects_foldedModAdd",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedStructuralCheck_relabel_invariant",
          "OpenTheory.Bridge.Generative.FoldedModTester.mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedModTester_localToGlobal",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_prime",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_near_prime" ]
      notes := "Full-table (π_in, π_out)-invariant structural verifier for Task 2 folded modular addition (primes q < p): evaluates p² queries & O(p!) permutation search per check with counting LocalToGlobal constant p³, NOT an O(1)-query local property tester (contrast bridge-folded-comm-sharp & bridge-relabel-comm-sharp: genuine 2-query local testers with dimension-free constant 1/2 and O(1/ε² log(1/δ)) query complexity)" },
    { entryId := "bridge-folded-comm-sharp"
      bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["commutative"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1/2 (O(1), independent of p, q; 2 queries/check, O(1/ε² log(1/δ)) query complexity)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_relabel_invariant",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_localToGlobal_half",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_comm" ]
      notes := "Genuine 2-query (π_in, π_out)-invariant local commutativity tester for ZMod p × ZMod p → ZMod q with dimension-free constant 1/2 and O(1/ε² log(1/δ)) query complexity (matching GroupLawTester.locate_comm_sharp; contrast full-table verifier bridge-folded-mod-tester)" },
    { entryId := "wb-folded-composed-arch"
      bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["depth-le", "width-le", "num-params-le", "sgd-step", "bounded-01"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable" ]
      notes := "Exact white-box checkability for sequentially composed Grammar.Arch budgets, TorchLean SGD step, and Task-2 loss" },
    { entryId := "bridge-limit-folded-mixture"
      bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
      cardId := none
      axis := "sampling"
      targetPrimitives := ["iid", "folded-mod-add"]
      againstPrimitives := ["mixture-of-iid"]
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_iid_vs_mixture_untestable",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_whitebox_and_untestable_boundaries" ]
      notes := "Sample-access no-go on foldedModAddSetting: IID cannot be separated from MixtureOfIID" },
    { entryId := "wb-adversarial-robustness-task1"
      bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["relabel-group-law", "adversarial-robustness"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "l2 / linf perturbation"
      localToGlobalConst := some "l2 bracket [1 / (50 * sqrt p), sqrt 2]; linf bracket [1 / (50 * p), 1]"
      leanDecls :=
        [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_adversarial_robustness_cert_task1" ]
      notes := "White-box certified l2 and linf perturbation robustness bracket [1/(50 sqrt p), sqrt 2] for Task 1 Fourier QuadMLP" },
    { entryId := "wb-adversarial-robustness-task2"
      bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["folded-mod-add", "adversarial-robustness"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "l2 / linf perturbation"
      localToGlobalConst := some "l2 bracket [1 / (50 * (p / q + 1) * sqrt p), sqrt 2]; linf bracket [1 / (50 * (p / q + 1) * p), 1]"
      leanDecls :=
        [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_adversarial_robustness_cert_task2" ]
      notes := "White-box certified l2 and linf perturbation robustness bracket [1/(50 (p/q + 1) sqrt p), sqrt 2] for Task 2 foldModHead ∘ fourierQuadMLP" },
    { entryId := "bridge-perturbed-mod17-empirical-cert"
      bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
      cardId := none
      axis := "sampling"
      targetPrimitives := ["perturbed-mod-add-17", "relabel-group-law"]
      againstPrimitives := ["naive-dataset-tv"]
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist / McDiarmid"
      localToGlobalConst := some "n-independent coupled transfer (p = 17, eps <= 1/100)"
      leanDecls :=
        [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17_end_to_end_cert",
          "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17_comm_sharp_end_to_end_cert" ]
      notes := "Concrete coupled product-space empirical Bridge certificate on 2-entry perturbed ZMod 17 addition" },
    { entryId := "bridge-modarith-registry-index"
      bridgeModule := "Bridge.Instances.ModArith.Registry"
      cardId := none
      axis := "task"
      targetPrimitives := ["relabel-group-law", "folded-mod-add"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Instances.ModArith.indexedModArithBridgeModules_all_covered" ]
      notes := "Kernel-verified Layer-3 ModArith Bridge module coverage index" } ]

def modArithTransferCatalog : List BridgeTransferEntry :=
  [
    { transferId := "transfer-relabel-group-near"
      bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
      cardId := none
      axis := "task"
      scope := .fixedParam
      distanceMetric := "taskDist"
      degradationRate := "B * ε (with ε = p^3 * (τ + t) from GroupLawTester)"
      residualAssumptions :=
        [ "Fixed parameter θ (NOT trained on task-dependent sample)",
          "Loss in [0, B]",
          "Finite uniform population on ZMod p × ZMod p",
          "Finite ε ≠ ⊤" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroup_near_risk_transfer" ] },
    { transferId := "transfer-folded-mod-near"
      bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
      cardId := none
      axis := "task"
      scope := .fixedParam
      distanceMetric := "taskDist"
      degradationRate := "B * ε (when localized via locate_foldedMod_prime: ε = p^3 * (τ + t) from full-table structural verifier with p² queries & O(p!) permutation search per check, NOT an O(1)-query local tester)"
      residualAssumptions :=
        [ "Fixed parameter θ (NOT trained on task-dependent sample)",
          "Loss in [0, B]",
          "Finite uniform population on ZMod p × ZMod p with primes q < p",
          "Finite ε ≠ ⊤",
          "When ε is supplied by locate_foldedMod_prime, localization uses the full-table (π_in, π_out)-invariant structural verifier (p² queries & O(p!) permutation search per check; counting LocalToGlobal constant p³), NOT an O(1)-query local property tester (contrast locate_foldedMod_comm / GroupLawTester.locate_comm_sharp: genuine 2-query local tester with constant 1/2 and O(1/ε² log(1/δ)) query complexity)" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_near_risk_transfer",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_risk_le_of_near" ] },
    { transferId := "transfer-fourier-ridge-n-independent"
      bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
      cardId := none
      axis := "algorithm"
      scope := .trainedStability
      distanceMetric := "TV"
      degradationRate := "n-independent O(p^2 / wd^2) * eps (Task 1 & Task 2 Fourier features)"
      residualAssumptions :=
        [ "Weight decay wd > 0",
          "Fixed Fourier feature map (||Phi(x)||^2 = p)",
          "One-hot labels (B_y = 1)" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task1",
          "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task2" ] } ]

def verifiedModArithBridgeBindings : List BridgeKernelBinding :=
  [     BridgeKernelBinding.ofProof "bridge-relabel-group-law"
      (fun (p : ℕ) [Fact (Nat.Prime p)] (f : ZMod p × ZMod p → ZMod p)
        (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        GroupLawTester.locate_relabelGroup_prime (τ := τ) f ht m),
    BridgeKernelBinding.ofProof "bridge-relabel-comm-sharp"
      (fun (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ZMod p)
        (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ)
        (hm : Real.log (1 / δ) / (8 * ε ^ 2) ≤ (m : ℝ)) =>
        GroupLawTester.locate_comm_sharp_query_complexity f hε hδ hm),
    BridgeKernelBinding.ofProof "bridge-folded-mod-tester"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
        (f : ZMod p × ZMod p → ZMod q) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        FoldedModTester.locate_foldedMod_prime (τ := τ) hp hq hqp f ht m),
    BridgeKernelBinding.ofProof "bridge-folded-comm-sharp"
      (fun (p qMod : ℕ) [NeZero p] (f : ZMod p × ZMod p → ZMod qMod)
        (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        FoldedModTester.locate_foldedMod_comm (τ := τ) f ht m),
    BridgeKernelBinding.ofProof "wb-folded-composed-arch"
      (fun (p q n : ℕ) [NeZero p] [NeZero q]
        (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        (Θ : Type) (ps₁ ps₂ : List TorchLean.Shape) (σ τ ρ s : TorchLean.Shape)
        (t₁ : OpenTheory.Grammar.Arch ps₁ [σ] [τ])
        (t₂ : OpenTheory.Grammar.Arch ps₂ [τ] [ρ])
        (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ ρ)
        (harch : Architecture.ArchitectureIs (OpenTheory.Grammar.Arch.seq t₁ t₂) model)
        (k w B₁ B₂ : ℕ)
        (hchk :
          (decide ((OpenTheory.Grammar.Arch.seq t₁ t₂).depth ≤ k) &&
           decide (t₁.width ≤ w) &&
           decide (t₂.width ≤ w) &&
           decide (OpenTheory.Grammar.Arch.numParams ps₁ ≤ B₁) &&
           decide (OpenTheory.Grammar.Arch.numParams ps₂ ≤ B₂)) = true)
        (state : Optim.SGD.State ℝ s) (parameters gradients : TorchLean.Tensor ℝ s) =>
        FoldedModTester.foldedMod_composed_arch_whitebox_checkable
          (n := n) π_in π_out t₁ t₂ model harch k w B₁ B₂ hchk state parameters gradients),
    BridgeKernelBinding.ofProof "bridge-limit-folded-mixture"
      (fun (p q n : ℕ) [NeZero p] [NeZero q]
        (M : Measure (Measure ((ZMod p × ZMod p) × ZMod q))) [IsProbabilityMeasure M]
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q))
        (hM : ∀ᵐ ρ ∂M, ρ ∈ FoldedModTester.foldedSettingDataLaws p q n)
        (hS : Sampling.MixtureOfIID M S)
        (φ : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞)
        (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1) (α : ℝ≥0∞)
        (hLevel : ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
            (Assumptions.Instances.FoldedModularAddition.foldedModAddSetting p q π_in π_out n).law
            n) ≤ α) =>
        FoldedModTester.foldedMod_iid_vs_mixture_untestable hM hS hφ hφ_one hLevel),
    BridgeKernelBinding.ofProof "wb-adversarial-robustness-task1"
      (fun (p : ℕ) [NeZero p] (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) (a b : ZMod p) =>
        TransferAndEmpirical.bridge_adversarial_robustness_cert_task1 hp π a b),
    BridgeKernelBinding.ofProof "wb-adversarial-robustness-task2"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (hq : 2 ≤ q) (hqp : q ≤ p)
        (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) =>
        TransferAndEmpirical.bridge_adversarial_robustness_cert_task2 hq hqp π_in π_out a b),
    BridgeKernelBinding.ofProof "bridge-perturbed-mod17-empirical-cert"
      (fun (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) =>
        And.intro
          (TransferAndEmpirical.perturbedModAdd17_end_to_end_cert π f_emp)
          (TransferAndEmpirical.perturbedModAdd17_comm_sharp_end_to_end_cert π f_emp)) ]

def verifiedModArithTransferBindings : List BridgeKernelBinding :=
  [     BridgeKernelBinding.ofProof "transfer-relabel-group-near"
      (fun (p : ℕ) [NeZero p] (O Θ U : Type) [MeasurableSpace U] (n : ℕ)
        (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
        (s : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n)
        (hs : s ∈ Near ε (Assumptions.Instances.RelabelledModularAddition.hypothesisClass p))
        (hreg : s ∈ RiskRegular B θ)
        (h : s ∈ RetaskBound (Assumptions.Instances.RelabelledModularAddition.hypothesisClass p) θ b) =>
        GroupLawTester.relabelGroup_near_risk_transfer hB0 hε hs hreg h),
    BridgeKernelBinding.ofProof "transfer-folded-mod-near"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (O Θ U : Type) [MeasurableSpace U] (n : ℕ)
        (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) =>
        FoldedModTester.foldedMod_near_risk_transfer (p := p) (q := q)
          (O := O) (U := U) (n := n) (θ := θ) (b := b) hB0 hε),
    BridgeKernelBinding.ofProof "transfer-fourier-ridge-n-independent"
      (And.intro
        (fun (p n : ℕ) [NeZero p] (hn : 1 ≤ n) (π : Equiv.Perm (ZMod p))
          (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod p))
          [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
          (wd ε : ℝ) (hwd : 0 < wd) (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
          TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task1
            hn π ρ ρ' hwd htv)
        (fun (p q n : ℕ) [NeZero p] [NeZero q] (hn : 1 ≤ n) (π_in : Equiv.Perm (ZMod p))
          (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod q))
          [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
          (wd ε : ℝ) (hwd : 0 < wd) (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
          TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task2
            hn π_in ρ ρ' hwd htv)) ]

def indexedModArithBridgeModules : List String :=
  [ "Bridge.Instances.ModArith.GroupLawTester",
    "Bridge.Instances.ModArith.FoldedModTester",
    "Bridge.Instances.ModArith.ModArithTransferAndEmpirical",
    "Bridge.Instances.ModArith.Registry" ]

/-- Kernel-checked completeness of Layer-3 ModArith Bridge module indexing. -/
theorem indexedModArithBridgeModules_all_covered :
    ∀ m ∈ indexedModArithBridgeModules,
      m ∈ (modArithBridgeCatalog.map (·.bridgeModule) ++
        modArithTransferCatalog.map (·.bridgeModule)) := by
  intro m hm
  simp only [indexedModArithBridgeModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp [modArithBridgeCatalog, modArithTransferCatalog]

end OpenTheory.Bridge.Instances.ModArith
