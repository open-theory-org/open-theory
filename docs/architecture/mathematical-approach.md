# Mathematical Approach & Ground-Up Architecture

This document defines the **from-first-principles mathematical architecture** of OpenTheory: how learning problems, compositional assumption grammars, derived dynamical/geometric objects, semantic claim algebras, and the four mechanical open-theorem frontiers fit together strictly from the ground up, and the invariants that prevent structural drift.

For repository layout see [repository.md](repository.md). For the Atlas / Specs / Catalog 3-way governance boundary see [../proposals/systematic-atlas-and-specs.md](../proposals/systematic-atlas-and-specs.md).

---

## 1. The 6-Layer Ground-Up Stack

Every directory in OpenTheory owns **exactly one** mathematical layer, respecting the strict 9-layer Lean import DAG (`Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs`, enforced by `tests/regression/check_layers.py`):

```text
Layer 0 · Base Universe & Structural Extension DAG (Γ ◁ Δ)     [Foundations/]
   ↓  explicit structure only (never smuggled)
Layer 1 · Compositional Assumption Grammars & Generators       [Models/Grammar/, Assumptions/]
   ↓  conjunction + Moore closure Cl(A) → Assumption Lattice (R₂ ⊆ R₁)
Layer 2 · 4-Stage × 5-Operator Semantic Claim Algebra          [Foundations/Generative/ClaimAlgebra.lean, Properties/]
   ↓  Lean proofs, countermodels & kernel DAG composition
Layer 3 · Theorem Space & 4 Mechanical Open Frontiers          [Theory/, tools/generative/, atlas/]
   ↓  checkability, sample/query testing, no-go limits & Near_ε transfer
Layer 4 · Quantitative Bridge                                  [Bridge/, atlas/bridge/]
   ↓  checkable standards & runnable artifacts
Layer 5 · Specs (Claims & Certificates) → Catalog (Methods)    [Specs/, specs/, catalog/]
```

---

## 2. Layer 0 — Base Universe & Explicit Structural Extension DAG

OpenTheory formalizes learning theory directly in **Lean 4 + Mathlib** (`v4.35.0`) using **strictly the three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `native_decide`, and zero `unsafe`/`partial`/`@[implemented_by]`/`@[extern]` inside `formal/core/`.

- **Zero silent structure injection:** Base types (`X`, `Y`, `O`, `Θ`, `U`) carry no topology, metric, $\sigma$-algebra, Borel compatibility, `Nonempty`, differentiability, or computational cost semantics unless explicitly introduced along the structural extension DAG $\Gamma \triangleleft \Delta$ (including explicit joins such as $\Gamma_{\mathrm{top}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{meas}}$).
- **Zero junk-value hiding:** Because Mathlib assigns `0` to Bochner integrals of non-measurable or unintegrable functions, core risk definitions (`WellPosedSetting`, extended-real `ennRisk` in $[0, \infty]$) make joint measurability and probability-measure conditions explicit hypotheses.

---

## 3. Layer 1 — The 6+1 Axes: Two Distinct Mathematical Forms

A concrete learning problem is a point $s = (P_X, \kappa, \mathcal{P}, f, \mathcal{A}, \mathcal{L})$ across six orthogonal axes (plus cross-axis **Joint / Scaling Regime** predicates).

Crucially, **not all axes take the same mathematical form**: constructed neural-network components require **closed compositional grammars**, whereas ambient world distributions and target functions require **open semantic types with parametric generators**.

### 3.1 Constructed Axes — Closed Compositional Grammars (`Atom + Combinator ──eval──▶ Semantics`)

An opaque function `model : Θ → X → O` or opaque kernel `step : ℕ → D → U → Measure U` hides depth, attention, skip connections, weight decay, and initialization scaling inside a black box. For the three axes that humans engineer out of discrete parts, OpenTheory uses **closed compositional grammars**:

| Axis | Lean Grammar | Atoms | Combinators / Slots | Structural Induction Payoff |
| --- | --- | --- | --- | --- |
| **Architecture** (`θ ↦ f_θ`) | `Models.Grammar.Arch` (`formal/core/Models/Grammar/Syntax.lean`) | TorchLean ops (`linear`, `conv`, `selfAttention`, `crossAttention`, `ssmStep`, `gruCell`, `lstmCell`, `layerNorm`, activations, pooling) | Cartesian monoidal category (`seq`, `par`, `id`, `copy`, `drop`, `swap`) + parameter reindexing (`reparam`: dup, replicate, select → weight tying) + unrolled recurrence (`scan`) → derived `residual`, `stack`, `tie` | Prove continuity, `PiecewiseAffine`, `PositivelyHomogeneous`, `InputLipschitz`, `UsesAttention`, `DepthLE`, `numParams` *once per atom and combinator*; holds for all composed architectures automatically. |
| **Algorithm** (NN Optimizer $\mathcal{A}$) | `Assumptions.Grammar.OptimizerSpec` (`formal/core/Assumptions/Grammar/Optimizer.lean`) | TorchLean neural-net optimizers (`GD`, `SGD`, `MomentumSGD`, `Adam`, `AdamW`, `RMSProp`, `AdaGrad`, `Adadelta`, `Muon`, `GaLore`, plus `GradientFlow`) | `InitSpec` × `BatchSpec` × `UpdateAtom` × `ScheduleSpec` × `ParamModifier` × `HorizonSpec` | Directly connects real NN training recipes (e.g., `MuP + IIDMiniBatch + AdamW + WeightDecay + StoppingRule`) to `Assumptions.Algorithm` (`stateLaw`, `paramLaw`) and `Assumptions.Generative.Optimizers`. |
| **Objective** (NN Loss $\mathcal{L}$) | `Assumptions.Grammar.ObjectiveExpr` (`formal/core/Assumptions/Grammar/Objective.lean`) | TorchLean NN losses (`MSE`, `MAE`, `Huber`, `CrossEntropy`, `CrossEntropyLogits`, `BinaryCrossEntropy`, `Hinge`, `CosineSimilarity`, `Poisson`, `LogCosh`) + theoretical `ZeroOne`, `LogLoss` | 5 combinators: `expected`/`empirical`, `addReg(λ, R)`, `variationalELBO(β)`, `scoreMatch`, `contrastiveInfoNCE`, `worstGroup(K)` (DRO), `saddle` (minimax) | Proves `Nonneg`, `Bounded01`, `ConvexInOutput`, `Smooth`, `Minimax`, `Variational` structurally and maps scalar atoms directly to `Assumptions.Objective.*`. |

### 3.2 Ambient World Axes — Open Mathlib Types + Parametric Generators

Ambient probability laws and real-world targets cannot be reduced to a finite syntactic AST without throwing away most of analysis and measure theory. Accordingly:

- **Population ($P_X \in \mathcal{M}_1(X)$) & Task ($\kappa : X \rightsquigarrow Y$):** Open Mathlib `Measure`s and `Kernel`s. By Mathlib disintegration (`exists_population_task` in `Assumptions/Basic.lean`), every finite joint law on $X \times Y$ (with $Y$ standard Borel) factors as $P_X \otimes_m \kappa$, losing zero generality (covering supervised learning, conditional generation, and unconditional generation via $X = \mathrm{Unit}$).
  - Task assumptions are generated by **4 Mathlib-parametric generators** (`Assumptions/Task.lean`): morphisms `IsHom F f`, quotients `Respects s f`, sparse dictionaries `Sparse R D k f`, and hierarchical composition `ComposedOf P Q f` ($f = g \circ h$), plus regularity and noise kernels.
- **Sampling / Protocol ($\mathcal{P}$):** Unified across fixed-$n$ datasets (`Assumptions.Setting`), design-based pools, two-law shift ($d(P, Q) \le \varepsilon$), multi-distribution families, infinite Ionescu–Tulcea streams (`StreamSampling`), random-size / stopping-time protocols (`RandomSizeSampling`), and interactive feedback (`AdaptiveProtocol` in `Assumptions/Extensions.lean`), unified with `ScalingRegime` in `Assumptions/Grammar/ProblemSetting.lean`.

### 3.3 Regions, Nesting vs. Composition, and Hereditary Non-Vacuity

- **Region:** A set of learning problems $R = \{s \mid P_1(s) \land \dots \land P_k(s)\}$.
- **Strict separation of Logical Nesting vs. Structural Composition:**
  1. *Logical nesting ($R_2 \subseteq R_1$):* Adding assumptions shrinks the region. Proved implications ($A \implies B$) generate a **Moore closure** $\mathrm{Cl}(\mathcal{A})$; equivalent assumption sets collapse to one equivalence class in the Hasse DAG.
  2. *Structural composition (`seq`, `par`, `scan`, `reparam`, `ComposedOf`, `addReg`):* Constructs a *new* object from parts and propagates properties across the construction.
- **Hereditary Non-Vacuity:** Every region tracks Lean-verified consistency (`witnessed` via Tier-A proof $\exists s \in R$, `refuted-inconsistent` via $\forall s, s \notin R$, or `unknown`). Consistency is strictly monotone (`witnessed` upward-closed, `refuted-inconsistent` downward-closed). A theorem on an unwitnessed or empty region is never stamped `proved-nonvacuous`.

---

## 4. The 3-Level Derived Object Tower (Why $R$ Already Contains Trajectories & Landscapes)

We **never** add "SGD trajectory", "loss landscape", "zero-loss manifold", "Hessian", or "NTK" as extra independent axes of $R$. Once a point $s = (P_X, \kappa, \mathcal{P}, f, \mathcal{A}, \mathcal{L}) \in R$ is fixed, **every dynamical and geometric object is uniquely determined by $s$**:

```text
s = (Population P_X, Task κ, Sampling P, Architecture f, Optimizer A, Objective L)
 │
 ├── Level 1 · Static Network & Loss Landscape on Θ = TensorPack ℝ ps
 │     • Empirical & population objectives:  L̂_S(θ), R(θ)
 │     • Zero-loss / global-min variety:     M_S = {θ ∈ Θ | L̂_S(θ) = inf L̂_S}
 │     • Singular geometry of M_S:           RLCT λ, multiplicity (Hironaka)
 │     • Local geometry & kernels:           ∇L̂_S(θ), Hessian ∇²L̂_S(θ), NTK K_θ
 │     • Internal layer wires:               activations h_ℓ(θ, x)
 │
 ├── Level 2 · Optimizer Trajectory on That Landscape (adds Optimizer A)
 │     • Stochastic process / ODE curve:     (U_t(S), θ_t(S))_{t ≥ 0}
 │     • Trajectory geometry & endpoint:     implicit bias θ_∞, path length ‖θ_t - θ_0‖,
 │                                           sharpness λ_max(∇²L̂_S(θ_t)), invariant manifolds
 │     • Internal representation dynamics:   feature shift h_ℓ(θ_t) - h_ℓ(θ_0), NTK drift,
 │                                           subnetwork/circuit specialization, adaptation drift
 │
 └── Level 3 · Inference, Statistical & Bridge Evaluation (adds World ρ, Shift Q, Access O)
       • Generalization gap, excess risk, calibration, rollout horizon, law discrepancy,
         regret, stability/privacy, memorization, adversarial robustness, Bridge testability
```

**Why this does not cause a combinatorial explosion in the Claim Space:**
1. **Proof machinery vs. headline claims:** Most derived geometric invariants (e.g., balancedness $W_{\ell+1}^\top W_{\ell+1} - W_\ell W_\ell^\top = 0$, Hironaka charts, algebraic norm bounds) are *internal lemmas* inside proofs (`sequent_role = supporting-lemma`) — compiled and axiom-audited, never polluting the claim grid or `[L_R, U_R]` brackets.
2. **Stratification (Tier 1 Core Grid vs. Tier 2 Derived Geometric Observables):** Headline theorems about landscape geometry, trajectory sharpness, implicit bias, and internal circuits sit on the **exact same 6+1 Assumption Lattice $R$** (inheriting `Holds.mono`, drop-one minimality, and countermodels) cleanly separated by lifecycle stage rather than multiplying arbitrary tags.

---

## 5. Layer 2 — The 4-Stage × 5-Operator Semantic Claim Algebra

Every mathematical claim about a learning problem $s$ decomposes into **4 orthogonal semantic pieces** built strictly out of the objects of $s$:

$$\text{Claim} \;=\; \underbrace{\text{Subject } E(s)}_{\text{4 Lifecycle Stages}} \;\times\; \underbrace{\text{Operator } \mathrm{Op}}_{\text{5 Claim Operators}} \;\times\; \underbrace{\text{Quantifier } Q}_{\forall,\;\exists,\;\mathbb{E},\;\mathbb{P},\;\lim,\;\inf\sup} \;\times\; \underbrace{\text{Modality } M}_{\text{upper, lower, exact, univ, sep, nogo}}$$

### 5.1 The 5 Claim Operators (`ClaimOperator` in `ClaimAlgebra.lean`)

1. **`value-bound`**: direct scalar/functional evaluation or gap ($R(\theta_t) - R^*$, $\hat R_S(\theta_t)$, $d_{\mathrm{TV}}$, regret).
2. **`limit-endpoint`**: convergence, asymptotic limit, or implicit-bias solution selector ($\theta_t \to \theta_\infty$, stopping time $\tau$, scaling-law limit).
3. **`sensitivity-shift`**: response $d(E(s), E(s'))$ to a bounded perturbation on input $x$ (robustness), dataset $S$ (stability / DP / memorization), parameters $\theta$ (sharpness / fine-tuning), or population $P_X \to Q_X$ (distribution shift / Bridge near-transfer).
4. **`paired-separation`**: comparing two architectures, optimizers, or regimes at matched resource budget $c$ (depth separation, CNN vs. MLP, Attention vs. SSM, μP vs. NTK, ERM vs. DRO).
5. **`testability-nogo`**: recoverability (`Identifiable`) or existence/non-existence of a sound finite-sample/query tester (`Bridge`).

### 5.2 Complete 4-Stage Lifecycle Decomposition (`ObservableV2`: 21 Observables)

Formalized in pure `Init`-only Lean in [ClaimAlgebra.lean](../../formal/core/Foundations/Generative/ClaimAlgebra.lean) (`6 SettingKinds × 21 Observables × 6 Modalities = 756` claim forms, kernel-proved exhaustive partition into admissible + `n/a` with explicit mathematical justifications):

| Lifecycle Stage | Observable (`ObservableV2`) | Primary Operator | What It Captures |
| --- | --- | --- | --- |
| **1. World & Data** | `identifiability` | `testability-nogo` | Uniqueness of target / latent law up to equivalence from observations |
| | `bridge-testability` | `testability-nogo` | White-box / black-box sample-query testing and no-go untestability |
| **2. Static Network & Landscape** | `approximation` | `value-bound` | Best-in-class approximation error $R(\mathcal{F}) - R^*$ & depth/arch separation |
| | `landscape-geometry` | `value-bound` | Zero-loss manifold $\mathcal{M}_S$, RLCT $\lambda$, mode connectivity, spurious minima |
| | `resource-tradeoff` | `paired-separation` | Parameter / depth / width / compute frontiers and covering ratios |
| **3. Training & Inner Representation** | `optimization` | `value-bound` | Empirical loss / gradient-norm convergence rate along $\theta_t$ |
| | `implicit-bias` | `limit-endpoint` | Trajectory limit $\theta_\infty$, solution selection, plateau stopping rules |
| | `trajectory-sharpness` | `sensitivity-shift` | Edge of stability $\lambda_{\max}(\nabla^2 \hat L_S(\theta_t))$, step-size stability thresholds |
| | `representation` | `sensitivity-shift` | Feature displacement $h_\ell(\theta_t) - h_\ell(\theta_0)$, NTK drift, μP vs. lazy scaling |
| | `circuit-structure` | `value-bound` | Subnetwork / head specialization, superposition, grokking phase transitions |
| | `adaptation-forgetting` | `sensitivity-shift` | Fine-tuning / LoRA adaptation risk, continual-learning forgetting drift |
| **4. Inference & Deployment** | `generalization` | `value-bound` | Generalization gap $R(\theta_T) - \hat R_S(\theta_T)$, uniform deviation, held-out laws |
| | `population-risk` | `value-bound` | Deployment / excess risk $R(\theta_T) - R^*$ and worst-group DRO risk |
| | `sample-query-complexity` | `value-bound` | Sample / query complexity $n(\varepsilon, \delta)$ and CSQ/SQ lower bounds |
| | `calibration` | `value-bound` | Confidence calibration error (ECE / proper scoring / bin validation) |
| | `inference-horizon` | `limit-endpoint` | Autoregressive rollout drift, length generalization, test-time compute scaling |
| | `stability-privacy` | `sensitivity-shift` | Algorithmic replace-one stability, differential privacy (`PureDP`), coupled bounds |
| | `memorization-leakage` | `sensitivity-shift` | Training-example memorization, membership inference, data extraction bounds |
| | `perturbation-robustness` | `sensitivity-shift` | Adversarial / input-perturbation sensitivity, logit-margin stability, Lipschitz bounds |
| | `distribution-discrepancy` | `value-bound` | Generative law discrepancy ($d_{\mathrm{TV}}, D_{\mathrm{KL}}, W_1$), ELBO, score/diffusion error |
| | `regret` | `value-bound` | Sequential online and interactive adaptive cumulative pseudo-regret |

### 5.3 Modality Transfer Laws Across $R_2 \subseteq R_1$

- **`upper`, `exact`, `universal`** propagate **downward** via `Holds.mono` (proved on weak $R_1 \implies$ proved on every stronger $R_2 \subseteq R_1$).
- **`lower`, `nogo`** propagate **upward** (hard on narrow $R_2 \implies$ at least as hard on wider $R_1 \supseteq R_2$).
- **`separation`** is **paired** (`upper` on $R_1$ + `lower` on $R_2$ at matched budget $c$).

---

## 6. Layer 3 — How the Complete Map of Proved & Open Theorems Is Generated

Because syntax is infinite and semantic truth is undecidable ($\mathcal{T}_\infty(\mathcal{D}) \subsetneq \mathcal{T}^{\mathrm{Lean}} \subsetneq \mathcal{T}^{\mathrm{sem}}$), a systematic Open-Theorem Atlas is **never** an unquotiented flat list. Instead, monotone propagation collapses the space onto **4 mechanically generated mathematical frontiers**:

1. **Frontier 1 — Assumption-Minimality Frontier (Drop-One Open Theorems):** For every proved theorem $A_1 \land \dots \land A_k \vdash C$, drop one primitive $A_i$. Either prove the stronger generalization without $A_i$, or prove a formal countermodel sealing $A_i$ (`proved_subset_minimal = true`). Tracked in `missing_minimality_queue[]`.
2. **Frontier 2 — Sharp Rate-Bracket Frontier (`[L_R(Q), U_R(Q)]`):** For every witnessed region $R$ and quantitative observable $Q$, pair the tightest downward-inherited upper bound $U_R(Q)$ against the tightest upward-inherited minimax lower bound $L_R(Q)$. Every unsealed bracket ($L_R \ll U_R$ or missing side) is a concrete quantitative open problem. Tracked in `sharp_brackets[]`.
3. **Frontier 3 — Admissible Witnessed Grid Frontier (`(Region × ClaimFormV2)`):** Every admissible cell on a witnessed region not already covered by `true_ceiling`, `false_floor`, kernel DAG composition (`Approx + Opt + GenGap`, `Bridge.Transfer`), or a proved `n/a` exclusion. Tracked in `systematic_open_grid_v2` and `atlas/views/open-claims.{json,md}`.
4. **Frontier 4 — Bridge / Testability Frontier:** For every region $R$ carrying theorems, classify its checkability (`white-box-checkable`, `black-box-testable` with complexity, `provably-untestable`, or `bridge-open`) and trained-learner `Near_ε(R)` transfer. Tracked in `bridge_regions[]` and `bridge-overlay.{json,md}`.

**Top-Down Meets Bottom-Up Completeness Loop:**
- *Top-down* (Frontiers 1–4) guarantees zero structural blind spots within the declared primitives and budget.
- *Bottom-up* (real open problems from COLT, Telgarsky, and modern DL practice mapped onto Frontiers 1–4) stress-tests the primitives: whenever a genuine open problem cannot be stated using Layer-1 primitives, that reveals a missing primitive or combinator to add in Layer 1 rather than pasting prose on top.

---

## 7. Mathematical Solidity Standards & Anti-Drift Guardrails

To guarantee we **always build from the steps up** and never regress into ad-hoc local structs or untrusted claims:

1. **Zero-Python TCB:** Python (`deduce.py`, `views.py`, `project_6axis.py`) never stamps truth or axioms. Only Lean's kernel (`tools/generative/CertifyGraph.lean` via `env.addDeclCore` + Tarjan SCC axiom audit + `lake comparator --paranoid`) certifies `atlas/graph.json`.
2. **Statement Lock & Zero-`sorry` Two-PR Comparator:** Existing theorem statements are immutable (`tests/regression/check_statement_lock.py`); credited proofs are replayed against `base` in a sandbox.
3. **Zero Task Hardcoding in Layer 2:** `tools/generative/` is 100% task-agnostic (`check_task_agnostic_tools()`), and task-instance labs (`Instances/<Task>/`) are separated from general DL counts.
4. **Pairwise-Disjoint Region Fallbacks & Zero Bracket Plumbing:** `tests/regression/check_generative.py` rejects any shared fallback context across regions and rejects any algebraic/measure plumbing head in `sharp_brackets[]`.
5. **CI 6+1 Grounding Ratchet:** `check_generative.py` enforces a non-decreasing floor on `core_general_assumptions_grounding_pct` (`open-claims.json`), preventing drift toward ungrounded bespoke structs.
6. **Mandatory Bottom-Up PR Rule:** Before writing any new general-DL theorem in `formal/core/Theory/`:
   - *(a) Assumptions first:* Express hypotheses via `Assumptions.<Axis>`, `Models.Grammar.Arch`, `Assumptions.Grammar.OptimizerSpec`, `Assumptions.Grammar.ObjectiveExpr`, or `Assumptions.Grammar.ProblemDescriptor` (extending Layer 1 first if a primitive is missing).
   - *(b) Claims second:* Target a canonical `ObservableV2` + `ClaimModality` (never dump helper lemmas into claim templates).
   - *(c) Witness, minimality & Bridge third:* Pair with a Tier-A non-vacuity witness, check `missing_minimality_queue`, and classify Bridge testability.

---

## 8. Phased Ground-Up Execution Roadmap

| Milestone | Scope | Concrete Deliverables | Status |
| --- | --- | --- | --- |
| **M0 (PR #29)** | Clean plumbing, v1 `ClaimGrammar` & Specs v0.1/v0.2 | `ClaimGrammar.lean` (`468` forms), `sharp_brackets` `1,748 → 265` (`0` plumbing), zero-leakage open grid, `9/9` `specs/claims/` at `region_lean = "statement"`, finite-sample impossibility proofs. | **Merged (`a4466a1`)** |
| **Milestone A** | Compositional NN `Optimizer` & `Objective` Grammars + Unified `ProblemDescriptor` | `Assumptions/Grammar/Optimizer.lean` (over TorchLean `Optim.*`), `Assumptions/Grammar/Objective.lean` (over TorchLean losses + combinators), `Assumptions/Grammar/ProblemSetting.lean` (unifying `Setting` + `Extensions` + `ScalingRegime`). | **Implemented** |
| **Milestone B** | Full 4-Stage × 5-Operator Lifecycle `ClaimAlgebra` + CI Grounding Ratchet | `Foundations/Generative/ClaimAlgebra.lean` (`756` forms across all 4 stages & 21 observables, kernel-proved partition), Engine `claim_algebra_v2` + `systematic_open_grid_v2` (`1,638` cells), 4-stage `open-claims.md`, CI grounding ratchet in `check_generative.py`. | **Implemented** |
| **Milestone C** | Ground Existing General-DL Theory Modules onto 6+1 Primitives | Adapter & native theorems bridging `DepthSeparation`, `FeatureLearning`, `Attention`, `CNN`, `GD/AdamW`, `DRO`, `Generative`, `Plateau` onto `ProblemDescriptor` + `Models.Grammar` + `OptimizerSpec` + `ObjectiveExpr` (raising grounding rate `10.3% → >80%` and unlocking cross-module `Holds.mono` & DAG chaining). | **Next PR series** |
| **Milestone D** | Populated Typed Open-Theorem Atlas & Specs v0.2 Rules | Upgrade high-value prose targets & major DL open problems into typed Lean `OpenConjecture` declarations on the 6+1 lattice across all 4 lifecycle stages, plus Specs v0.2 `quantity` rules (`R9`, `R10`, `R8`, `R6`, `UnderShift`, `ProcedureSpec`). | **Follow-up PR series** |
