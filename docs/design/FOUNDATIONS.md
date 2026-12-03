# OpenTheory Mathematical Foundations (`FOUNDATIONS.md`)

**Status:** Specification v1.0 (Approved & Active) · **Date:** 2026-12-02  
**Companion documents:** [`SPEC.md`](SPEC.md), [`AUDIT.md`](AUDIT.md), [`ROADMAP.md`](ROADMAP.md), [`AGENTS.reconciled.md`](AGENTS.reconciled.md), [`RECONCILIATION.md`](RECONCILIATION.md).  
**Controlling principle:** No manually imposed mathematical taxonomy — including the six pillars (`T1`–`T6`) or the four legacy atlas quantities (`T1`–`T4`) — may define, partition, restrict, or serve as a completeness criterion for the formal theorem space. Every assumption, expression, proposition, conjecture, and theorem must emerge systematically from explicit formal definitions, a declared signature, well-formed contexts, explicit structural extensions, and formal rules of deduction.

---

## 1. Foundational Architecture: Six Formal Layers

OpenTheory builds on Lean 4's dependent type theory (Calculus of Inductive Constructions with universe hierarchy, quotient types, classical choice, and propositional extensionality — the exact three axioms permitted by `verifier/backends/formal/audit_axioms.lean:5–9`).

| Level | Mathematical Object | Source / Ownership in OpenTheory |
| --- | --- | --- |
| **L0 — Foundational Logic** | Dependent type theory, kernel checking, allowed axioms `{propext, Classical.choice, Quot.sound}` | Lean 4 (`v4.35.0`) + `lake comparator` |
| **L1 — Mathematical Primitives** | Types, functions, relations, orders, sets, structures, inductives | Lean `Init`/`Std` + Mathlib |
| **L2 — Mathematical Constructions** | Algebra, topology, metric spaces, measure theory, probability kernels, KL divergence (`InformationTheory.klDiv`), analysis, linear algebra, resolution of singularities | Mathlib (`56a00585`), TorchLean (`1c08e752`), Hironaka (`044d89c9`), vendored `StatLean` & `SLT` |
| **L3 — Learning-System Objects & Context DAG** | Formal base contexts $\Gamma$ and explicit structural extension DAG $\Gamma \triangleleft \Delta$ (with compatibility joins) | Existing `Assumptions.{Basic,Canonical,Extensions}`, `Models.Grammar`, plus additive context families & extensions (§2) |
| **L4 — Bounded & Native-Template Proposition Spaces** | **M1 (frozen foundation):** finite signature $\Sigma_0$, stratified deep-embedded AST $\mathrm{Form}_{\mathcal{G}}(\Sigma_0, \Gamma)$ with $G_{k,b} = \mathcal{P}_{k,b}$ (`Foundations/Generative/`). **M2–M5 (active Native Lean + Systematic Templates):** predefined native Lean assumption predicates on each learning axis + systematic Lean claim templates over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.{Testable,Untestable,NearTransfer}`), inspected directly as Lean `Expr` via `MetaM` (`tools/generative/SpecializeSig.lean`) | Frozen M1 `Foundations/Generative/` + active native Lean `Assumptions/Generative/`, `tools/generative/SpecializeSig.lean` (§3–§4) |
| **L5 — Conjecture, Deduction & Verified Theorem Spaces** | Candidate sequents $\mathcal{C}_{k,b,m}$, complete Tier-1 calculus $\mathcal{D}$, reusable Tier-2 mathematical rules, hereditary non-vacuity checks, Lean-certified registry $\mathcal{R}_{\text{ver}}$ | New `Theory/Generative/`, `Bridge/Generative/`, `Specs/Generative/`, `CertifyGraph.lean` (§5–§6) |
| **L6 — Derived Navigational Views** | Linked assumption and theorem treemaps (canonical Hasse-cover spanning tree), Moore-closure lattice DAG, proof DAG, theorem cards, optional descriptive tag overlays | Generated strictly from the Lean-certified `atlas/graph.json` (§7) |

---

## 2. Formal Learning-System Objects, Junk-Value Fencing & Context Families (L3)

### 2.1 Preserving the Existing Canonical Core: `Assumptions.Setting`

OpenTheory preserves and locks the six-axis fixed-sample supervised/conditional learning system in `formal/core/Assumptions/Basic.lean:46–76`:

$$\mathfrak{L}_{\mathrm{sup}} = \mathrm{Setting}(X, Y, O, \Theta, U, n) = (P_X, K, D_n, f, \mathcal{A}, \ell)$$

where:
- $P_X : \mathrm{Measure}\ X$ is the evaluation input population,
- $K : \mathrm{Kernel}\ X\ Y$ is the conditional task law, forming one-example law $P = P_X \otimes_m K$ (`Assumptions.dataLaw`),
- $D_n : \mathrm{Measure}\ (\mathrm{Fin}\ n \to X \times Y)$ is the dataset acquisition/sampling law (distinct from $P^{\otimes n}$ and from a realized dataset $S$),
- $f : \Theta \to X \to O$ is the parameterized model class (with closed syntactic models supplied by `Models.Grammar.Arch : Type 1`),
- $\mathcal{A} = (\mu_0, (\mathrm{step}_t)_{t \in \mathbb{N}}, \pi) : \mathrm{Algorithm}\ (\mathrm{Fin}\ n \to X \times Y)\ U\ \Theta$ has initial state law $\mu_0 : \mathrm{Measure}\ U$, **raw transition map** $\mathrm{step} : \mathbb{N} \to (\mathrm{Fin}\ n \to X \times Y) \to U \to \mathrm{Measure}\ U$ (note: in locked `Basic.lean:46–49`, `step` is currently an unbundled map rather than a `Kernel`, and `params : U → Θ` carries no measurability field), and parameter readout $\pi : U \to \Theta$,
- $\ell : O \to Y \to \mathbb{R}$ is the pointwise loss function, inducing `s.risk`, `s.empRisk`, `s.classRisk`, and `s.bayesRisk` (`Basic.lean:115–134`).

**Exact disintegration & canonical noise guarantees (already proved, with exact hypotheses):**
- On standard Borel nonempty $Y$ and finite $\rho : \mathrm{Measure}\ (X \times Y)$, $\exists P_X, K,\ \mathrm{IsMarkovKernel}\ K \wedge P_X \otimes_m K = \rho$ (`OpenTheory.Assumptions.exists_population_task`, `Basic.lean:85–88`). Disintegration does *not* identify a unique causal or algebraic mechanism; $P_X$-almost-everywhere uniqueness of $K$ additionally requires `[MeasurableSpace.CountableOrCountablyGenerated X Y]` (`OpenTheory.Regions.task_ae_eq_of_sampling_eq`, `Theory/Regions/Identifiability.lean:80–94`).
- On standard Borel nonempty spaces, every probability measure, Markov kernel, and probability dataset law (`[IsProbabilityMeasure S]`) admits a proved measurable representation from uniform noise on $[0, 1]$ (`Assumptions/Canonical.lean:48–193`).

**Mandatory Measure-Theoretic & `sInf` Junk-Value Fencing (Critical Invariant):**
Locked `Assumptions.Setting` relies on `ℝ`-valued Bochner integrals (`∫ z, ... ∂s.law` = `0` when non-integrable or non-`AEStronglyMeasurable`), `ℝ`-valued `sInf` (`sInf ∅ = 0` and unbounded-below `sInf = 0`), unguarded `Measure.map` (which returns `Measure.dirac Classical.ofNonempty` — a probability measure! — when `¬ AEMeasurable`), `dataLaw` returning `0` if not `SFinite`, and `Objective.LogLoss` using `Real.log` (`Real.log 0 = 0`). Therefore, without mutating locked `Basic.lean`, OpenTheory enforces two additive rules in `Assumptions/Generative/`:
1. **Explicit `WellPosedSetting` / `MeasurableAlgorithm` / `IntegrableLoss` bundle:** Every probabilistic theorem over `Setting` in the generative engine requires explicit premises for `IsProbabilityMeasure s.population`, `IsMarkovKernel s.task`, `IsProbabilityMeasure s.sampling`, `IsProbabilityMeasure A.init`, joint measurability + Markov fibers of `A.step t`, `Measurable A.params`, `Nonempty Θ`, and `Integrable` / `Bounded01` point loss (and guards lifted primitives such as `WithoutReplacement` with `1 ≤ n ≤ Nat.card X` & `[MeasurableSingletonClass X]`, `Contaminated`/`SymmetricLabelNoise` with `ε, η ≤ 1`, and `SelectionBiased` with `∫⁻ sel ∂ρ ∉ {0, ⊤}`).
2. **`ℝ≥0∞`-valued Lebesgue risks for nonnegative losses:** For nonnegative losses (including `Squared`, `ZeroOne`, and properly typed `PMF`/density cross-entropy where $-\log 0 = +\infty$), define additive `ennRisk := ∫⁻ z, ENNReal.ofReal (s.pointLoss θ z) ∂s.law` (or directly for `loss : O → Y → ℝ≥0∞`) and `ℝ≥0∞`/`EReal`-valued `ennClassRisk`, `ennBayesRisk`, `ennOptError`, where non-integrability is $+\infty$ (never `0`) and `sInf ∅ = ⊤`.

### 2.2 Complete L3 Context Families & Structural Extensions (Reconciling `Setting`, `atlas/programme/`, COLT Misfits & `Theory/Training/Singular/`)

The repo's literature census (`atlas/literature/colt-open-problems.toml`, `needs.toml`) proved that fixed-$n$ single-population pointwise `Setting` fails to fit 33/41 COLT open problems, while `atlas/programme/scope.toml` identified 11 facets / 11 profiles / 24 capabilities, and `formal/core/Theory/Training/Singular/` already formalizes a 19-file continuous-time Singular Learning Theory & RRR plateau tower. Rather than mutating locked `Setting`, OpenTheory organizes L3 into **(a) additive orthogonal structural extensions $\Delta$** and **(b) sibling base context families $\Gamma$**, reusing pinned Mathlib `InformationTheory.klDiv` (which already provides `ℝ≥0∞`-valued KL divergence, Gibbs' inequality, the chain rule, and the data-processing inequality in Mathlib `56a00585`) and `SignedMeasure.totalVariation` / `Assumptions.Near.ipmDist`.

#### A. Orthogonal Structural Extensions $\Delta$ on Learning Contexts

| Extension | Formal Structure Added to $\Gamma$ | Deep-Learning / Mathematical Phenomena Unlocked |
| --- | --- | --- |
| $\Delta_{\mathrm{top}}$, $\Delta_{\mathrm{metric}}$ | `[TopologicalSpace X]` $\triangleleft$ `[PseudoEMetricSpace X]` | Continuity, Lipschitzness, covering numbers, metric perturbation |
| $\Delta_{\mathrm{meas}}$, $\Delta_{\mathrm{prob}}$ | `[MeasurableSpace X]` $\triangleleft$ probability `Measure`, `Kernel` | Risk, concentration, KL/TV divergences (`InformationTheory.klDiv`) |
| $\Delta_{\mathrm{Borel}}$ | Compatibility mixin `[BorelSpace X]` joining $\Delta_{\mathrm{top}/\mathrm{metric}}$ and $\Delta_{\mathrm{meas}}$ | `Continuous → Measurable`, Wasserstein $W_2$ optimal couplings |
| $\Delta_{\mathrm{cost}}$, $\Delta_{\mathrm{oracle}}$ | Multi-resource vector `CostModel` (params, FLOPs, memory, latency, queries) with explicit additivity/multiplicativity axioms + SQ/CSQ/memory oracle classes | Parameter/compute scaling laws, Pareto frontiers, SQ/CSQ lower bounds (`computation`) |
| $\Delta_{\mathrm{group}}$ | Group/action structure (`Group`, `MulAction`, `Equiv.Perm`) | Symmetry, invariance/equivariance, relabelled modular addition (M3) |
| $\Delta_{\mathrm{param}}$ | Explicit parameterization/decoding/scaling map $\phi_{\text{scale}} : \Theta \to (X \to O)$ (reconciling `atlas/programme` Architecture vs. Parameterization) | NTK vs. $\mu$P vs. Mean-Field scaling, residual $1/L$ scaling, LoRA factorizations |
| $\Delta_{\mathrm{init}}$ | Explicit initialization distribution & signal-propagation invariants (separate from optimizer update rule) | Variance preservation, LoRA $(0,0)$ vs. $(0, V_0)$ asymmetry, init-scale regimes |
| $\Delta_{\mathrm{eval}}$ | Decoupled training surrogate objective $\ell_{\text{train}}$ vs. deployment evaluation metric $\mathcal{M}_{\text{eval}}$ | Cross-entropy + weight decay vs. 0-1 error, calibration (ECE), rollout accuracy |
| $\Delta_{\mathrm{flow}}$ | Continuous-time ODE / Clarke differential inclusion / SDE trajectories $\theta : \mathbb{R}_{\ge 0} \to \Theta$, `WithTop ℕ` / real stopping times $\tau$, and optimization observables beyond `TrainsTo` (directional margin, stationarity, plateau stopping) | Gradient flow, RRR plateau stopping rule (`Theory/Training/Singular/StoppingRule`), continuous-time implicit bias |
| $\Delta_{\mathrm{singular}}$ | Prior $\varphi(\theta)$, real-analytic KL/loss $K(\theta)$, Gibbs posterior at inverse temperature $\beta$, zeta function $\zeta(z)$, RLCT $\lambda$ | Resolution of singularities & Watanabe's rational RLCT theorem (`Theory/Training/Singular/AnalyticRLCT`, `PlateauEndToEnd`) |
| $\Delta_{\mathrm{rep}}$ | White-box factored representations $h^{(\ell)}_\theta : X \to H_\ell$, evolving tangent kernels $K_\theta$, attention weights, and localized mechanistic interventions $\mathcal{I}$ | Feature learning (`FeatureLearningAdvantage`), spectral bias (`MultiStepSpectralBias`), head ablation (`AttentionAblation`), safety intervention bounds |
| $\Delta_{\mathrm{pacbayes/cmi}}$ | Data-independent prior $P$ vs. data-dependent posterior $Q(S)$ on $\Theta$, and supersample $\tilde{Z}$ with membership mask $U$ | Catoni PAC-Bayes (`PACBayes.catoni_pacBayes`), conditional mutual information (CMI) generalization |

#### B. Sibling Base Context Families & Complete Reconciliation Matrix

| Context Family | Formal Objects in $\Gamma$ | Existing Lean Anchor | COLT Misfits & `atlas/programme` Profiles Covered |
| --- | --- | --- | --- |
| $\Gamma_{\mathrm{bare}}$ | Bare typed carriers $(X, Y, \dots)$ and maps with **zero** ambient structure | Standard Lean types | Pure functional/combinatorial foundations; Milestone 1 root |
| $\Gamma_{\mathrm{sup}}$ | `Setting X Y O Θ U n` + `WellPosedSetting` bundle | `Assumptions.Basic` (locked) | Fixed-$n$ supervised classification/regression (`finite-mlp`, `linear-kernel`) |
| $\Gamma_{\mathrm{stream}}$ | `StreamSampling X Y` + stochastic online learner & regret comparator | `Assumptions.Extensions.StreamSampling` | Stochastic streaming / asymptotic $n \to \infty$ (`online-stream`) |
| $\Gamma_{\mathrm{adv\text{-}online}}$ | Deterministic/adaptive-adversary sequence protocol + minimax regret $\inf_{\mathcal{A}} \sup_{z_{1:T}} \mathrm{Reg}_T$ | Additive | Adversarial online learning (`online-stream` adversarial cases) |
| $\Gamma_{\mathrm{randsize}}$ | `RandomSizeSampling X Y` + `WithTop ℕ` a.s.-finite stopping time $\tau$ | `Assumptions.Extensions.RandomSizeSampling` | Sequential/stopping-time designs, Poissonized sampling |
| $\Gamma_{\mathrm{adaptive}}$ | Factored learner `(Mem, Action)` & environment `Action → Measure Obs` + reward/regret comparator (fixing monolith coupling in `AdaptiveProtocol`) | Additive refinement of `Assumptions.Extensions.AdaptiveProtocol` | Active learning, bandits, RL, adaptive holdout, DP (`adaptive-data`) |
| $\Gamma_{\mathrm{coupled}}$ | Coupled dataset pairs $(S, S')$ (neighboring/one-replacement/intervened) sharing algorithmic randomness $\omega$ | Additive | Algorithmic stability, differential privacy, trajectory generalization (`TrajectoryGeneralization`) |
| $\Gamma_{\mathrm{seq}}$ (+ $\Delta_{\mathrm{icl}}$) | Token alphabet $V$, context length $L$, rollout horizon $H$, teacher-forcing vs. closed-loop decoding; $\Delta_{\mathrm{icl}}$ adds two-level meta-task prompt distribution | Additive (connects `TransformerGeneralization`, `InContextRetrieval`) | Autoregressive sequence models, transformers, in-context learning (`autoregressive`, `in-context`) |
| $\Gamma_{\mathrm{gen,meas}}$ / $\Gamma_{\mathrm{gen,metric}}$ / $\Gamma_{\mathrm{gen,diff}}$ / $\Gamma_{\mathrm{gen,latent}}$ | Split along structural DAG: (1) measurable TV/KL via `InformationTheory.klDiv`; (2) metric+Borel $W_2$; (3) Euclidean forward semigroup + score network + reverse error (Fisher divergence); (4) latent $Z$, prior $p(z)$, decoder $p_\theta(x\mid z)$, encoder $q_\phi(z\mid x)$ (ELBO) | Mathlib `InformationTheory.klDiv` + `SignedMeasure.totalVariation` + additive | Generative modeling, VAEs, score/diffusion models (`generative-diffusion`, `latent-vae`) |
| $\Gamma_{\mathrm{multidist}}$ | Indexed deployment laws $\{P_g\}_{g \in \mathcal{G}}$, group-sampling access, worst-group DRO & passive-shift objectives | Additive | Distribution shift, group-robust DRO, multi-distribution learning (`multi-distribution`) |
| $\Gamma_{\mathrm{adapt}}$ | Two-stage pretrain/adapt protocol $(\theta_{\mathrm{pre}}, \Delta\theta)$ with budget/rank constraints | Additive | Pretrained adaptation, fine-tuning, LoRA (`pretrained-adaptation`) |
| $\Gamma_{\mathrm{saddle}}$ | Coupled players $(\Theta_1, \Theta_2)$, payoff $\ell$, and explicit minimax vs. maximin equilibrium comparator | Additive | Minimax/adversarial training, GANs (`minimax-objective`) |
| $\Gamma_{\mathrm{paired}}$ | Two learning systems with **distinct** $(U_1, \Theta_1)$ and $(U_2, \Theta_2)$ sharing $(X, Y, O, P_X, K, \ell)$ (generalizing fixed-$(U,\Theta)$ `Setting.withAlgorithm`) | Additive (generalizes `Basic.lean:136`) | Architecture/optimizer separation (e.g., GD vs. Adam, MLP vs. Transformer), oracle reductions (`relative-claim`) |
| $\Gamma_{\mathrm{scale}}(\mathcal{I}, \mathcal{F})$ | Multi-parameter family indexed by directed/product Mathlib `Filter`s $\mathcal{F}$ (width $m$, depth $L$, data $n$, time $t$, regularization $\varepsilon$) with explicit iterated-limit order | Mathlib `Filter.Tendsto` + additive | Neural scaling laws, double descent, proportional $n/d \to \gamma$, RRR iterated limits (`learning-curve`, `init-scale`, `calibration`) |

**Reconciliation with `atlas/programme/`'s 11 facets:** `population`, `task`, `sampling`, `architecture`, `algorithm`, `objective` (the 6 locked `Setting` axes) plus `parameterization` ($\Delta_{\mathrm{param}}$), `initialization` ($\Delta_{\mathrm{init}}$), `evaluation` ($\Delta_{\mathrm{eval}}$), `dynamics/scaling` ($\Delta_{\mathrm{flow}}, \Gamma_{\mathrm{scale}}$), and `representation/cost/oracle` ($\Delta_{\mathrm{rep}}, \Delta_{\mathrm{cost}}, \Delta_{\mathrm{oracle}}$). Every comparator, probability space, scaling filter, and parameter domain MUST be explicitly declared in $\Gamma$.

---

## 3. Formal Universe: Signature $\Sigma$, Context DAG $\Gamma \triangleleft \Delta$, and Unified Proposition Space

### 3.1 Contexts Are Ordered Telescopes; Structural Extensions Form a DAG

In dependent type theory, later declarations can depend on earlier types and values. Therefore:
- A **context** $\Gamma$ consists of an **ordered free-variable telescope** $\Gamma_{\mathrm{free}} = [x_0 : \tau_0, \dots, x_{m-1} : \tau_{m-1}]$ paired with a finite set of **sort-indexed structural capability declarations** $\Gamma.\mathrm{structs}$ (e.g., `Metric [X]`, `Measurable [X]`, `Borel [X]`, `CostModel [X, Y]`, `Nonempty [X]`).
- **Structural extensions form a DAG (join-semilattice with compatibility mixins), NOT a linear chain:**
  - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{top}} \triangleleft \Gamma_{\mathrm{metric}}$ (topology $\to$ metric),
  - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{meas}} \triangleleft \Gamma_{\mathrm{prob}}$ (measurable $\to$ probability/risk — NO metric required!),
  - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{cost}}$ (computational cost — NO metric or probability required!),
  - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{group}}$ (algebraic structure — NO metric required!),
  - Explicit **amalgamated / compatibility joins** such as $\Gamma_{\mathrm{metric}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{prob}}$ (adding `[BorelSpace X]` so `Continuous → Measurable` becomes derivable; without `[BorelSpace]`, metric and $\sigma$-algebra remain independent to avoid Nedoma's product-Borel pathology!).
- **Strict explicitness & semantic isolation invariant:** Every operator/predicate in $\Sigma$ declares its exact required sort-indexed structures `reqStructs`. Prior to adding $\Delta$, symbols requiring $\Delta$ are syntactically unformable (`¬ FormWF`), and semantically every bare formula in $\Gamma_{\mathrm{bare}}$ is **bijection-invariant** (invariant under arbitrary carrier bijections $e_X : X \simeq X', e_Y : Y \simeq Y'$, proving that continuity, Lipschitzness, and measurability are *semantically undefinable* in $\Gamma_{\mathrm{bare}}$).
- **Many-sorted possibly-empty domain discipline:** Base sorts in $\Gamma$ may be empty (`Empty`) unless `Nonempty τ` is explicitly declared in $\Gamma.\mathrm{structs}$ or assumed in $A$. Consequently, `(∀ x : τ, P x) ⊢ (∃ x : τ, P x)`, vacuous `∀`-elimination, and context strengthening (dropping an unused variable of type $\tau$ from $\Gamma$) all strictly require an explicit `Nonempty τ` witness/premise.

### 3.2 Objects, Assumed Propositions, and Derived Properties

OpenTheory strictly distinguishes three categories inside a formal context:
1. **Declared objects & data-carrying structures** (typed inhabitants of $\Gamma$ and data-carrying instances in `CtxModels Γ`, living in `Type u` — e.g., $X$, $f$, $P_X$, `[PseudoEMetricSpace X]`, `[MeasurableSpace X]`, `CostModel`).
2. **Assumed propositions** (finite collections $A \subseteq_{\mathrm{fin}} \mathcal{P}_{\mathcal{G}}(\Sigma,\Gamma)$, living in `Prop` — including `Prop`-valued typeclasses such as `IsProbabilityMeasure P`, `IsMarkovKernel K`, `NeZero p`, `Nonempty X`, as well as domain properties like `LipschitzWith L f`).
3. **Derived properties / theorems** (proved judgments $\Sigma; \Gamma, A \vdash p$ witnessed by a kernel-checked Lean proof term or verified reflective derivation).

### 3.3 Frozen M1 Deep Syntax vs. Active M2–M5 Native Lean + Systematic Templates, and Four Nested Theorem Spaces

OpenTheory separates two clean layers without conflating them:
1. **Frozen Milestone 1 Deep-Embedded Foundation (`RawNode`, $\mathcal{G}_0$):** Kept intact in `Foundations/Generative/` and `Assumptions/Generative/{Semantics,Isolation,Tier1Sound,InitialSig}.lean` as the self-contained formal-logic and bijection-invariance isolation foundation:
   $$\mathcal{E}_{\mathcal{G}}(\Sigma, \Gamma) = \{ t \in \mathrm{RawTerm} \mid \exists \tau,\ \mathrm{HasType}(\Sigma, \Gamma, t, \tau) \}, \qquad \mathcal{P}_{\mathcal{G}}(\Sigma, \Gamma) = \{ \varphi \in \mathrm{RawForm} \mid \mathrm{FormWF}(\Sigma, \Gamma, \varphi) \}$$
   linked by denotation $\llbracket \cdot \rrbracket : \mathcal{P}_{\mathcal{G}}(\Sigma, \Gamma) \to \mathcal{P}_{\mathrm{Lean}}(\Gamma)$. **Do NOT translate M2–M5 deep learning concepts into `RawNode` de Bruijn ASTs.**
2. **Active M2–M5 Native Lean + Systematic Templates (`SpecializeSig.lean` + `CertifyGraph.lean`):** For deep learning and statistical learning theory, Lean 4 + Mathlib *is* the proposition language directly:
   - **Predefined formal building blocks:** Real native Lean predicates on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`), `WellPosedSetting` / `ennRisk`, sibling L3 contexts (§2.2), and existing Mathlib / TorchLean / `StatLean` / `SLT` / Hironaka / OpenTheory theorems.
   - **Systematic claim templates:** Predefined native Lean claim schemas over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`) crossed systematically with assumption regions.
   - **Exact structural & typeclass isolation via Lean `MetaM`:** `SpecializeSig.lean` inspects real Lean `Expr` telescopes (`forallMetaTelescope`, `isDefEq`, `synthInstance?`, `Meta.check`) so every required typeclass (`[PseudoMetricSpace]`, `[BorelSpace]`, `[IsProbabilityMeasure]`) and hypothesis guard is captured mechanically without silent injection (fixing `B1` permanently).

**Unified proposition space (core unification principle):** Assumptions and conclusions are elements of the **same** canonical proposition registry (either frozen M1 `RawNode` propositions or canonical native Lean `Prop` declarations/templates). The exact same canonical proposition $p$ can serve as the conclusion of one theorem $(\Gamma, A_1 \vdash p)$ and as an assumption in another $(\Gamma, \{p\} \cup A_2 \vdash q)$ with preserved canonical identity across structural extensions $\Gamma \triangleleft \Delta$.

**Four strictly nested theorem spaces (never conflated):**

$$\mathcal{R}_{\text{ver}} \;\subseteq\; \mathcal{T}_\infty(\mathcal{D}) \;\subsetneq\; \mathcal{T}_{\Sigma,\Gamma}^{\mathrm{Lean}} \;\subsetneq\; \mathcal{T}_{\Sigma,\Gamma}^{\mathrm{sem}}$$

where:
- $\mathcal{R}_{\text{ver}}$ is the **realized finite Lean-certified registry** verified in a concrete run;
- $\mathcal{T}_\infty(\mathcal{D}) = \bigcup_{n \ge 0} \mathcal{T}_n^{(k(n), b(n))}$ is the ideal deductive closure of the explicitly specified effective calculus $\mathcal{D}$ (Tier-1 logical rules + registered Tier-2 rules + seed theory $\mathcal{T}_0$) under a fair dovetailing schedule with **growing** intermediate size/boolean budgets $k(n), b(n) \to \infty$ (strictly larger than any fixed-budget closure $\mathcal{T}_n^{(k,b)}$ because cut-elimination fails with non-logical axioms!);
- $\mathcal{T}_{\Sigma,\Gamma}^{\mathrm{Lean}} = \{ (A, p) \mid \Sigma; \Gamma, A \vdash_{\mathrm{Lean}} \llbracket p \rrbracket \}$ is full Lean 4 provability under `{propext, Classical.choice, Quot.sound}`;
- $\mathcal{T}_{\Sigma,\Gamma}^{\mathrm{sem}}$ is full semantic validity across all Lean models `M : CtxModels Γ` (non-recursively-enumerable in higher-order semantics).

---

## 4. Bounded Enumeration (M1 Frozen), Systematic Native Templates (M2–M5), & Separation of Four Claims

> **Scope note (2026-12-02 Pivot):** Sections 4.1–4.2 govern the **frozen Milestone 1 formal-logic/isolation foundation** ($G_{k,b} = \mathcal{P}_{k,b}$ over `RawNode`, kept intact and certified). For **Milestones 2–5 (Deep Learning)**, OpenTheory uses **Native Lean + Systematic Templates** (§3.3): real Lean assumption predicates + predefined claim templates + `MetaM` `Expr` guard extraction (`SpecializeSig.lean`) + direct kernel certification (`env.addDeclCore` in `CertifyGraph.lean`), retaining all four honesty boundaries in §4.3, the exact same Moore-closure lattice (§5.1), hereditary non-vacuity (§5.2), zero-Python TCB, and single-source views (§7).

### 4.1 Stratified Bounded Grammar $\mathcal{G}$ and Exact-Size Enumeration ($G_{k,b} = \mathcal{P}_{k,b}$)

Because raw Lean `Expr` is infinite at depth $\le 2$, exhaustiveness holds strictly relative to an explicit effective formal grammar $\mathcal{G}$, finite budgeted signature $\Sigma$, explicit context $\Gamma$, canonical two-sided de Bruijn encoding, strictly positive `size ≥ 1`, and explicit boolean/quantifier connective budget $b \in \mathbb{N}$:

$$\mathcal{P}_{k,b}(\Sigma, \Gamma) = \{ \varphi \in \mathrm{RawForm}(\Sigma) \mid \mathrm{FormWF}(\Sigma, \Gamma, \varphi) \wedge \mathrm{size}(\varphi) \le k \wedge \mathrm{boolDepth}(\varphi) \le b \}$$

Stratifying by $b$ prevents boolean tautology explosion (`b = 0` enumerates pure atomic/relational domain propositions $\mathcal{P}_k^{\mathrm{atom}}$, letting sequents $(A \vdash C)$ carry conjunction and implication, while $b \ge 1$ smoothly recovers full bounded first-order logic with zero loss of formal honesty!).

A computable exact-size enumerator `enumFormExact` aggregated into $G_{k,b}(\Sigma, \Gamma) = \mathrm{enumForm}\ \Sigma\ \Gamma\ k\ b$ MUST satisfy five kernel-checked Lean 4 theorems (zero `sorry`s):
1. **Generation soundness:** $\forall \varphi \in G_{k,b}(\Sigma, \Gamma),\ \varphi \in \mathcal{P}_{k,b}(\Sigma, \Gamma)$.
2. **Generation completeness:** $\forall \varphi \in \mathcal{P}_{k,b}(\Sigma, \Gamma),\ \varphi \in G_{k,b}(\Sigma, \Gamma)$.
3. **Canonical uniqueness:** $\mathrm{Nodup}(G_{k,b}(\Sigma, \Gamma))$ (proved cleanly via disjoint exact-size/exact-boolean-budget buckets).
4. **Prefix-preserving monotone budget coverage:** $k_1 \le k_2 \implies G_{k_1, b}(\Sigma, \Gamma) <+: G_{k_2, b}(\Sigma, \Gamma)$ (list prefix, implying subset inclusion AND $k$-stable canonical ordering).
5. **Semantic typing soundness (`denote_sound`):** Every $\varphi$ with `FormWF` denotes cleanly to a Lean `Prop` across all models `M : CtxModels Γ` with zero hidden assumptions and zero junk fallbacks.

**Signature & context monotonicity:** Formal morphisms `SubSig sig₀ sig₁` (`liftNode`) and context extension (`weakenNode` along `Γ_free ++ Δ`) are proved injective, size-preserving, enumeration-preserving, and semantics-preserving.

**Equivalence policy:** Equality in $G_{k,b} = \mathcal{P}_{k,b}$ is exact structural equality on canonical de Bruijn ASTs. Semantic equivalence ($\llbracket \varphi \rrbracket \leftrightarrow \llbracket \psi \rrbracket$) is undecidable in general and NEVER silently conflated with syntactic identity.

### 4.2 Polymorphic Structural Validity vs. Fibered Validity (Exact Quantifier Polarities)

For a polymorphic structural context $\Gamma$ (e.g., $\Gamma_{\mathrm{bare}}, \Gamma_{\mathrm{metric}}, \Gamma_{\mathrm{prob}}$), let `CtxModels Γ : Type (u + 1)` denote the family of all admissible Lean interpretations `(I : Interp.{u} sig)` carrying the exact structure instances of `Γ.structs`. (For a fixed-domain / fibered context such as fixed `X Y O Θ U n` in `Assumptions.Region` or `ZMod p` parameterized by $p$, `CtxModels Γ` restricts explicitly to that fiber!) The four semantic judgments carry **exact dual quantifier polarities**:

| Judgment | Exact Formal Semantics | Classical Dual |
| --- | --- | --- |
| **`proved`** (Valid sequent) | $\forall M : \mathrm{CtxModels}\ \Gamma,\ \forall \rho : \mathrm{Env}\ M\ \Gamma,\ (\forall a \in A, \llbracket a \rrbracket_{M,\rho}) \to \llbracket C \rrbracket_{M,\rho}$ | Negation of `disproved` |
| **`disproved`** (Formal countermodel) | $\exists M : \mathrm{CtxModels}\ \Gamma,\ \exists \rho : \mathrm{Env}\ M\ \Gamma,\ (\forall a \in A, \llbracket a \rrbracket_{M,\rho}) \wedge \neg \llbracket C \rrbracket_{M,\rho}$ | Negation of `proved` |
| **`witnessed`** (Satisfiable premises) | $\exists M : \mathrm{CtxModels}\ \Gamma,\ \exists \rho : \mathrm{Env}\ M\ \Gamma,\ \forall a \in A, \llbracket a \rrbracket_{M,\rho}$ | Negation of `refuted-inconsistent` |
| **`refuted-inconsistent`** | $\forall M : \mathrm{CtxModels}\ \Gamma,\ \forall \rho : \mathrm{Env}\ M\ \Gamma,\ \neg(\forall a \in A, \llbracket a \rrbracket_{M,\rho})$ | Negation of `witnessed` |

### 4.3 Separation of Four Independent Claims (Non-Negotiable Honesty Boundary)

| Claim | What It Establishes | Decidable / Achievable? |
| --- | --- | --- |
| **1. Typing / Admissibility** | `FormWF sig Γ φ` $\implies$ $\forall M : \mathrm{CtxModels}\ \Gamma,\ \forall \rho,\ \llbracket \varphi \rrbracket_{M,\rho} : \mathrm{Prop}$ | Yes (`checkForm` decidable + proved `iff FormWF` + `denote_sound`) |
| **2. Bounded Syntactic Coverage** | $G_{k,b}(\Sigma, \Gamma) = \mathcal{P}_{k,b}(\Sigma, \Gamma)$ for finite $\Sigma$, fixed $\Gamma$, positive `size`, finite `(k, b)` | Yes (proved once in Lean 4 with `Nodup` and prefix monotonicity) |
| **3. Proof Validity** | Every `proved-*` / `disproved` / `witnessed` / `refuted-inconsistent` entry is kernel-certified by Lean (`CertifyGraph.lean` + `audit_axioms` + `lake comparator`) under `{propext, Classical.choice, Quot.sound}` and zero `sorryAx` | Yes (Python is 100% outside the TCB!) |
| **4. Ideal Calculus Completeness** | Fair dovetailing enumeration of the explicit calculus $\mathcal{D}$ with growing intermediate budgets $k(n), b(n) \to \infty$ reaches $\mathcal{T}_\infty(\mathcal{D})$ | Semi-decidable in principle for $\mathcal{T}_\infty(\mathcal{D})$ with **no finite completion bound**; does NOT imply fixed-budget completeness, full Lean completeness, or decidability of $\mathcal{T}^{\mathrm{sem}}$ |

---

## 5. Moore-Closure Lattice, Hereditary Non-Vacuity & Compositional Deduction

### 5.1 Assumption Regions, Horn-Closure Preorder & Finite Complete Lattice

For a fixed fiber $M \in \mathrm{CtxModels}\ \Gamma$, each proposition $p$ cuts out the region $\mathfrak{C}_{M,p} = \{ \rho \in \mathrm{Env}\ M\ \Gamma \mid \llbracket p \rrbracket_{M,\rho} \}$, with $\mathfrak{C}_{M,A} = \bigcap_{a \in A} \mathfrak{C}_{M,a}$. (In the 1-variable fiber $\Gamma = [s : \mathrm{Setting}\ X\ Y\ O\ \Theta\ U\ n]$ with fixed carriers, $\mathfrak{C}_{M,A}$ coincides with `OpenTheory.Assumptions.Region X Y O Θ U n` via `OpenTheory.Assumptions.Region.satisfies`.)

**Exact Moore / Horn-closure lattice specification:**
- Given any realized finite verified registry $\mathcal{R}_{\text{ver}}$, define the **Horn closure operator** $\mathrm{Cl}_{\mathcal{R}} : \wp(\mathcal{P}_{k,b}) \to \wp(\mathcal{P}_{k,b})$ as the least fixed point containing $A$ and closed under every verified sequent $(\Gamma, P, c) \in \mathcal{R}_{\text{ver}}$ ($P \subseteq X \implies c \in X$), computable in polynomial time via forward chaining.
- Define the **proved-entailment preorder** on $\wp(\mathcal{P}_{k,b})$:
  $$A \preceq_{\mathcal{R}}^* B \iff B \subseteq \mathrm{Cl}_{\mathcal{R}}(A) \iff \mathrm{Cl}_{\mathcal{R}}(B) \subseteq \mathrm{Cl}_{\mathcal{R}}(A)$$
  (meaning $A$ is at least as strong as $B$, hence $\mathfrak{C}_{M,A} \subseteq \mathfrak{C}_{M,B}$ for every $M$). Adding assumptions moves **downward / inward** (stronger premises, smaller region); dropping assumptions moves **upward / outward** (weaker premises, broader generalization). Specialization ($A \preceq^* B$ and $B \vdash C \implies A \vdash C$) preserves $C$ automatically, but does *not* automatically yield a sharper quantitative bound $C'$; removing premises always requires a new proof.
- Because $\mathrm{Cl}_{\mathcal{R}}$ is a **Moore closure operator** on a finite set, the quotient by proved mutual entailment $A \equiv_{\mathcal{R}} B \iff \mathrm{Cl}_{\mathcal{R}}(A) = \mathrm{Cl}_{\mathcal{R}}(B)$ is provably a **finite complete lattice**:
  $$\mathcal{L}_{\mathcal{R}}(\Gamma, k, b) \;\cong\; (\{\mathrm{Cl}_{\mathcal{R}}(A) \mid A \subseteq \mathcal{P}_{k,b}\},\ \supseteq)$$
  with:
  - Top $\top = \mathrm{Cl}_{\mathcal{R}}(\emptyset)$ and bottom $\bot = \mathcal{P}_{k,b}$,
  - **Meet:** $[A] \sqcap_{\mathcal{R}} [B] = \mathrm{Cl}_{\mathcal{R}}(A \cup B)$ (exact semantic intersection $\mathfrak{C}_{M,A} \cap \mathfrak{C}_{M,B}$),
  - **Join:** $[A] \sqcup_{\mathcal{R}} [B] = \mathrm{Cl}_{\mathcal{R}}(A) \cap \mathrm{Cl}_{\mathcal{R}}(B)$ (the exact set of common $\mathcal{R}$-consequences of $A$ and $B$ in $\mathcal{P}_{k,b}$; semantically $\mathfrak{C}_{M, [A] \sqcup [B]} \supseteq \mathfrak{C}_{M,A} \cup \mathfrak{C}_{M,B}$ is the $\mathcal{P}_{k,b}$-definable hull — note that $[A \vee B]$ generally exceeds size $k$ and is NOT the join formula!).
- **Exact monotonicity under growing $\mathcal{R} \subseteq \mathcal{R}'$:** Equivalence classes **coarsen** (merge) via a surjective meet-semilattice homomorphism $\mathcal{L}_{\mathcal{R}} \twoheadrightarrow \mathcal{L}_{\mathcal{R}'}$ that does *not* preserve joins; instead, joins **tighten downward** ($\mathrm{Cl}_{\mathcal{R}}(A) \cap \mathrm{Cl}_{\mathcal{R}}(B) \subseteq \mathrm{Cl}_{\mathcal{R}'}(A) \cap \mathrm{Cl}_{\mathcal{R}'}(B)$, shrinking the outer region $\mathfrak{C}_{M, [A] \sqcup [B]}$ monotonically toward $\mathfrak{C}_{M,A} \cup \mathfrak{C}_{M,B}$).
- **Bounded-cardinality slice:** The $m$-premise slice $\{[A] \mid |A| \le m\}$ used for bounded conjecture enumeration $\mathcal{C}_{k,b,m}$ is an induced **finite poset** (NOT closed under meets or joins).
- **Conditional hyperedges & context deltas never collapsed:** Any implication $(\Gamma, A \cup S \vdash b)$ requiring extra propositional side conditions $S$ or extra typeclass/structural binders $\Delta_{\text{edge}}$ MUST be stored as a **guarded hyperedge** $(A \cup S) \xrightarrow{\Delta_{\text{edge}}} b$, NEVER collapsed into an unconditional edge $A \to b$ (fixing expanded bug B1).
- **Frontier compression, quantitative `[L_R, U_R]` sharp brackets & composition recipes:** To cover the full declared assumption hierarchy without flat combinatorial explosion, every claim $C$ partitions $\mathcal{L}_{\mathcal{R}}$ into (i) **True Ceiling** (minimal proved assumption regions covering everything stronger below), (ii) **False Floor** (maximal countermodels/lower bounds covering everything weaker above), and (iii) **Open Frontier** (the exact unsolved boundary between them). For quantitative observables $Q$ (risk, approxError, optError, genGap, sample/compute complexity), each region $R$ tracks a Lean-certified bracket $L_R \le Q^*(R) \le U_R$ where upper bounds propagate downward, lower bounds propagate upward, $L_R \asymp U_R$ seals tightness, and a subregion $R' \subset R$ only tightens when it forbids the hard instance witnessing $L_R$. Structural composition (`Models.Grammar.Arch` combinators `seq`/`par`/`scan`/`reparam`, task composition $h_2 \circ h_1$) is separated from logical nesting ($R_2 \subset R_1$): proved preservation laws automatically place composed objects into their behavioral boxes while exposing clickable composition recipes. Derived views (`views.py`) project **Assumption Space**, **Theorem Space** (Frontier + `[L_R, U_R]` brackets), and **Bridge Overlay**, plus an **Audit toggle** separating substantive frontier claims from `tier1-logical` helpers and vacuity checks.

### 5.2 Hereditary Non-Vacuity & Satisfiability Discipline

Flat premise-only non-vacuity is bypassable via `rule_imp_intro` (discharging an inconsistent premise $A$ into $\emptyset \vdash A \to C$). OpenTheory therefore mandates **hereditary outer-horn unpacking**:
- Define $\mathrm{unpack}(\Gamma, A, C)$ recursively:
  - $\mathrm{unpack}(\Gamma, A, \forall x : \tau, \psi) = \mathrm{unpack}(\Gamma \mathbin{+\!\!+} [x : \tau], A, \psi)$;
  - $\mathrm{unpack}(\Gamma, A, P \to Q) = \mathrm{unpack}(\Gamma, A \cup \{P\}, Q)$ **when $Q \neq \bot$ and $Q$ is not a syntactic negation**; if $Q = \bot$ (i.e., genuine negation $\neg P$), **stop unpacking** so genuine impossibility theorems $A \vdash \neg P$ remain non-vacuous;
  - $\mathrm{unpack}(\Gamma, A, \psi_1 \wedge \psi_2) = \mathrm{unpack}(\Gamma, A, \psi_1) \cup \mathrm{unpack}(\Gamma, A, \psi_2)$.
- Every unpacked branch $(\Gamma^*, A^*)$ must be witnessed (`∃ M ρ, ⋀ A*`, recording non-degeneracy tags such as `Nonempty`/`Nontrivial`/`IsProbabilityMeasure`) for a sequent to receive **`proved-nonvacuous`**.
- **Rule prohibition:** `rule_imp_intro` MUST NEVER promote a `proved-vacuous` sequent to `proved-nonvacuous`.

| Sequent / Assumption Status | Formal Requirement | Meaning & Coverage Policy |
| --- | --- | --- |
| `proved-nonvacuous` | Proved AND every branch of $\mathrm{unpack}(\Gamma, A, C)$ is `witnessed` | Eligible for meaningful theorem coverage & leverage metrics (if `tier2-substantive`) |
| `proved-antecedent-vacuous` | Proved AND $(\Gamma, A)$ is `witnessed`, but some positive unpacked branch $(\Gamma^*, A^*)$ in $C$ is `refuted-inconsistent` | Flagged: honest theorem is $(\Gamma, A \vdash \neg P)$, not vacuous $P \to Q$; excluded from meaningful coverage |
| `proved-vacuous` | Proved AND $(\Gamma, A)$ is `refuted-inconsistent` | Excluded from meaningful coverage |
| `proved-unwitnessed` | Proved, not refuted-inconsistent, but some unpacked branch has `consistency = unknown` | Tracked separately; never silently counted as non-vacuous |
| `disproved` | Kernel-checked Lean countermodel $\exists M\ \rho,\ (\bigwedge A) \wedge \neg C$ | Formal refutation (also automatically witnesses $A$ and propagates upward to weaker $B$) |
| `counterexample-candidate` | Untrusted empirical / `plausible` falsification (`model_fidelity: "exact-submodel" \| "surrogate"`) | Advisory only; NEVER suppresses proof search or enters formal propagation |
| `unresolved` | Attempted under explicit `(calculus, budget)` with neither proof nor countermodel | Budget-scoped only — **never** implies formal independence |
| `uninvestigated` | No proof or counterexample attempt recorded | Default initial state in $\mathcal{C}_{k,b,m}$ |
| `informal-target` | Unformalized prose target (e.g., from `atlas/programme/`) | Clearly fenced outside formal coverage |

### 5.3 Three Tiers of Composition Rules & Anti-Tautology Accounting

| Tier | Nature | Status & Leverage Policy |
| --- | --- | --- |
| **1. Logical Composition ($\mathcal{D}_{\mathrm{logic}}$)** | Complete classical many-sorted natural-deduction/sequent rules over possibly-empty domains (with explicit `Nonempty` guards), equality rules, de Bruijn `rename`/`subst0`, plus `OpenTheory.Assumptions.Holds.*` | Verified via computable syntactic checker `checkDeriv` + locked `checkDeriv_sound`; derived corollaries tagged `tier1-logical` and **excluded** from Compositional Leverage Metric 4 |
| **2. Mathematical Composition ($\mathcal{D}_{\mathrm{math}}$)** | Reusable domain lemmas with **every** side condition explicit: `LipschitzWith.comp`, `Continuous.comp`, `LipschitzWith.continuous`, `measure_union_le` (shared measure; `NullMeasurableSet` for good-event form), `OpenTheory.Bridge.Holds.near` (fixed-parameter deterministic-task only), `OpenTheory.Grammar.Arch.numParams_append` (untied + `SubadditiveCost`), `OpenTheory.Regions.uniformDeviation_le`, `OpenTheory.Regions.minimaxExcess_ge_of_sampling_eq` ($\mathrm{TV}=0$), PLUS non-exploding deep-learning rules (residual $1/L$ scaling, contractive recurrences, `InformationTheory.klDiv` chain rule/DPI + Pinsker/TV telescoping, Rademacher contraction, Catoni PAC-Bayes, stability-to-generalization, surrogate-to-eval transfer) | Kernel-checked Lean rules generating `tier2-substantive` non-vacuous minimal corollaries (counted in Compositional Leverage Metric 4) |
| **3. Structural Composition** | Learnability of composed tasks ($g \circ h$), cross-axis compatibility (task $\times$ sampling $\times$ architecture $\times$ training $\times$ objective), transfer across structural families | **Research frontier** — explicitly marked `conjecture` / `open` until proved in Lean |

### 5.4 Systematic Quantitative Bridge Layer (Tight Empirical Localization → Proved End-to-End Guarantees)

The ultimate purpose of OpenTheory's **Bridge** is to locate a real empirical learning task $s_{\mathrm{emp}}$ as **tightly and precisely as mathematically possible** inside the formal Assumption Lattice $\mathcal{L}_{\mathcal{R}}(\Gamma, k, b)$ so that kernel-proved theorems on nearby formal regions transfer into **kernel-proved, quantitative end-to-end guarantees** on $s_{\mathrm{emp}}$ (while explicitly surfacing any residual unverified or provably untestable assumptions):

$$s_{\mathrm{emp}} \;\xrightarrow{\text{White-box exact checks } (\varepsilon=0) \;+\; \text{Black-box Bridge testers } (\vec{\varepsilon}, \delta_{\mathrm{loc}})}\; s_{\mathrm{emp}} \in \mathrm{Near}_{\vec{\varepsilon}}(A^*) \;\xrightarrow{\text{Proved Quantitative Transfer}}\; C(\vec{\varepsilon}, \delta_{\mathrm{loc}} + \delta_{\mathrm{train}})$$

To make the Bridge itself **fully systematic and mathematically sound** across every assumption equivalence class $[A] \in \mathcal{L}_{\mathcal{R}}(\Gamma, k, b)$:

1. **White-Box vs. Black-Box Classification by Axis/Structure:**
   - **White-box checkable** (exact $\varepsilon = 0, \delta = 0$): Assumptions on architecture (`Models.Grammar.Arch`), parameterization, initialization, optimizer, loss, and cost are verified directly on the model/training artifact via kernel-checked certificates (`ot_kernel`, `Specs/`) with zero statistical error.
   - **Black-box testable vs. provably untestable** (population, task, sampling): Assessed under an explicit **access model** $\mathcal{M} \in \{\mathrm{Samples}, \mathrm{Queries}, \mathrm{Adaptive}, \mathrm{Coupled}\}$ and explicit **distance** $d \in \{\mathrm{taskDist}, \mathrm{TV}, \mathrm{IPM}, W_2, \mathrm{KL}\}$ (`InformationTheory.klDiv`).
2. **Four Systematic Bridge Predicates Per Region $[A]$:**
   - `WhiteBoxCheckable(A)` — decidable/certificate-checkable without data samples;
   - `Testable(A, ℳ, d, ε, δ, m)` — proved tester accepting $\mathfrak{C}_A$ and rejecting $d(\cdot, \mathfrak{C}_A) > \varepsilon$ with failure probability $\le \delta$ and explicit sample/query complexity $m(\varepsilon, \delta)$ (extending `Bridge.Tester.locate`, `Bridge.Sampling`, `Bridge.Linearity`, `Bridge.Lipschitz`, `Bridge.Junta`, `Bridge.Invariance`, and M3's $\pi$-invariant `GroupLawTester`);
   - `Untestable(A, ℳ, d)` — proved impossibility/no-go boundary under access model $\mathcal{M}$ (extending `Bridge/Limits.lean`: `mixtureOfIID_undetectable'`, `untestable_of_ae_eq`), preventing any false claim of statistical certification where testing is mathematically impossible;
   - `NearTransfer(A, C, d, η)` — proved quantitative stability theorem lifting $A \vdash C$ to $\mathrm{Near}_\varepsilon(A) \vdash C_{\eta(\varepsilon)}$ with explicit degradation rate $\eta(\varepsilon)$.
3. **Exact Soundness Rules for Tight Localization & Quantitative Transfer (Zero Unsound Shortcuts):**
   - **Lattice inheritance:** If $A \preceq_{\mathcal{R}}^* B$ and $d$ is monotone, then $\mathrm{Near}_\varepsilon(A) \subseteq \mathrm{Near}_\varepsilon(B)$ — locating $s_{\mathrm{emp}}$ tightly near a stronger region $A$ automatically certifies every weaker region $B$ and inherits its transferred guarantees.
   - **Conjunction precision (never conflating intersection of balls with ball of intersection):** Testing $s \in \mathrm{Near}_{\varepsilon_1}(A_1)$ ($\delta_1$) and $s \in \mathrm{Near}_{\varepsilon_2}(A_2)$ ($\delta_2$) on a **single coupled probability space** certifies $s \in \mathrm{Near}_{\varepsilon_1}(A_1) \cap \mathrm{Near}_{\varepsilon_2}(A_2)$ with failure probability $\le \delta_1 + \delta_2$. Upgrading to $s \in \mathrm{Near}_\varepsilon(A_1 \cap A_2)$ requires an explicit **proved metric-regularity / Hoffman-type compatibility theorem** and is NEVER silently assumed!
   - **Tight Transfer Channels (fixed-parameter vs. trained-learner discipline):**
     - *Fixed-parameter deterministic-task transfer* (`OpenTheory.Bridge.Holds.near`): tight $O(B\varepsilon)$ risk penalty under `taskDist` (`ε ≠ ⊤`, `RiskRegular B θ`).
     - *Trained-learner transfer*: Naive `taskDist = ε` induces $n$-sample dataset TV distance $1 - (1-\varepsilon)^n = \Theta(n\varepsilon)$; tight trained-learner transfer therefore uses either (a) **algorithmic stability / Lipschitzness of training** in $\Gamma_{\mathrm{coupled}}$ (yielding $O(\varepsilon)$ degradation under $\varepsilon$-fraction shift), (b) **direct distribution/dataset-level distances** (`Bridge.Sampling` IPM / TV / $W_2$ / `InformationTheory.klDiv` + Pinsker), or (c) **post-training held-out certification** (`Specs/Regions.lean` `heldOut_sound_setting` + `ot_kernel`) paired with white-box architecture certificates.
   - **Coupled End-to-End Soundness & Residual Transparency:** End-to-end task guarantees combine localization (on independent sample $S_{\mathrm{loc}}$, failure $\delta_{\mathrm{loc}}$) + training/evaluation (on $S_{\mathrm{train}}$, failure $\delta_{\mathrm{train}}$) on an explicit product/coupled probability space (total failure $\le \delta_{\mathrm{loc}} + \delta_{\mathrm{train}}$), returning the **Pareto frontier** of tightest certified $(A^*, \vec{\varepsilon}^*, C_{\eta(\vec{\varepsilon}^*)})$ together with an explicit list of any **untestable residual assumptions** required by $A^*$.

---

## 6. Explicit Mathematical Limitations

1. **No universal exhaustiveness over Lean or mathematics:** Bounded completeness $G_{k,b} = \mathcal{P}_{k,b}$ holds ONLY for the declared finite grammar $\mathcal{G}$, finite signature $\Sigma$, explicit context $\Gamma$, and budgets $(k, b)$.
2. **Undecidability boundaries:** Semantic truth $\mathcal{T}^{\mathrm{sem}}$, semantic equivalence of propositions, arbitrary assumption-set consistency, and universal proof existence are undecidable in general.
3. **Vocabulary & relevance are not uniquely determined by definitions:** Formal object definitions do not uniquely select which derived definitions (e.g., Rademacher complexity, RLCT, leap complexity) are scientifically fruitful; vocabulary expansion $\Sigma_0 \subset \Sigma_1 \subset \dots$ remains an explicit mathematical design activity.
4. **Empirical counterexamples are not formal refutations:** Numerical/Plausible falsification yields `counterexample-candidate`, never `disproved`.
5. **Descriptive tags never define the space:** Six pillars (`T1`–`T6`), legacy atlas quantities (`T1`–`T4`), and `atlas/programme/` areas are strictly optional navigational overlays.

---

## 7. Relationship to Existing Repository Subsystems

- **`formal/core/Assumptions/` & `Models/Grammar/`:** Preserved unchanged (zero statement-lock breaks) as L3 definitions; wrapped with `WellPosedSetting` / `ennRisk` / `InterpretedSig.{u}` adapters in `Assumptions/Generative/`.
- **`formal/core/Theory/`, `Bridge/`, `Specs/`, `CertifiedDigits/`:** Preserved unchanged; mirrored cleanly across the 9-layer DAG (`Foundations/Generative/`, `Assumptions/Generative/`, `Theory/Generative/`, `Bridge/Generative/`, `Specs/Generative/SeedTheory.lean`).
- **`tools/atlas/Enumerate.lean` vs. `tools/generative/SpecializeSig.lean`:** `Enumerate.lean` remains strictly for legacy generated-atlas maintenance; a new context-directed `MetaM` specializer (`SpecializeSig.lean`) operates directly on Lean `Expr` across Mathlib, TorchLean, `StatLean`, `SLT`, and `OpenTheory` to populate versioned signatures $\Sigma_i$ and multi-premise Tier-2 rules with exact typeclass deltas.
- **`atlas/` & `atlas/programme/`:** Unified downstream of the Lean-certified `atlas/graph.json`; legacy `T1`–`T4` tables and mandatory `check_atlas.py` fit gates are demoted to secondary descriptive projections on the scheduled migration path (`ROADMAP.md` M2/M4).
- **`blueprint/` & `verifier/`:** All new Lean theorems obey `audit_axioms.lean` (hardened to audit by defining module), `check_layers.py` (with transitive-import reachability), `check_statement_lock.py`, and the **zero-`sorry` two-PR `lake comparator` workflow**.
