# Independent Review: Deep Learning Theory Perspective (`DL-1`–`DL-12`)

**Reviewer role:** Independent Deep Learning Theorist (read-only audit against repository commit `bd30030`)
**Audited documents:** `docs/design/FOUNDATIONS.md`, `docs/design/SPEC.md`, `docs/design/AUDIT.md`, `docs/design/ROADMAP.md`, `docs/design/AGENTS.reconciled.md`
**Cross-checked repository sources:** `atlas/programme/{scope,assumptions,claims}.toml`, `atlas/literature/{needs,colt-open-problems,telgarsky-dlt}.toml`, `atlas/theorems/*`, `formal/core/Assumptions/{Basic,Task,Population,Sampling,Architecture,Algorithm,Objective,Near,Extensions,Instances/ModularAddition}.lean`, `formal/core/Theory/{Pillars,Regions/*,Representation/FeatureLearningAdvantage,Training/Parameterization/{MuP,NTK},Training/Optimization/GradientFlow,Training/Dynamics/{MLPTrajectory,InContextRetrieval,MultiStepSpectralBias},Training/Singular/{AnalyticRLCT,BalancedPlateau,StoppingRule,PlateauEndToEnd},Learning/{PACBayes,TrajectoryGeneralization,TransformerGeneralization}}.lean`, `formal/core/Bridge/{Transfer,Demo/{Chain,ModularAddition,GroupLaw}}.lean`, `formal/core/Foundations/Optimization/Optimizers.lean`, `formal/core/Models/Grammar/Syntax.lean`.

---

## Executive Verdict

The draft v0.1 specification makes two genuinely strong architectural moves: (1) rejecting a fixed manual pillar partition (`T1`–`T6` / `T1`–`T4`) in favor of a single unified proposition/sequent registry with explicit non-vacuity tracking, and (2) preserving the repository's 4,682 proved theorems rather than rewriting from scratch.

However, judged as a **foundation for deep learning theory**, draft v0.1 currently suffers from **four Critical and five High structural flaws** that will cause it to either (a) drown in tens of thousands of trivial propositional/Lipschitz tautologies in Milestone 1 while failing to bridge structurally to Milestone 3, or (b) remain incapable of expressing the defining phenomena of modern deep learning theory — including the repository's *own* deepest proved mathematics (the 19-file Singular Learning Theory / RRR gradient-flow plateau tower in `Theory/Training/Singular/`).

**Summary of findings:** 4 `Critical`, 5 `High`, 3 `Medium` (`DL-1` through `DL-12`).
**Freeze recommendation:** **Do NOT freeze Specification v1** until at least `DL-1` through `DL-7` and `DL-10` are resolved.

---

## Detailed Findings

### DL-1 — Combinatorial Tautology Explosion in $\mathcal{G}_0$ and Structural Dead-End Between Milestone 1 and Milestone 3
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.1–2.2 (lines 51–80), §2.4–2.5 (lines 101–173), §3.1–3.2 (lines 214–228), §8 (lines 317–327); `docs/design/ROADMAP.md` M1 & M3.3 (lines 25–38, 64).
- **Precise objection:**
  The Milestone 1 grammar $\mathcal{G}_0$ fails as a stepping stone to Milestone 3 for two independent mathematical reasons:
  1. **Gratuitous super-exponential tautology blowup:** `Form` includes full propositional connectives (`top`, `bot`, `not`, `and`, `or`, `imp`, `iff`), unrestricted `eq`, and unnormalized `lam`/`app`/`pair`/`fst`/`snd` redexes, and then forms $\mathcal{C}_{k,m} = \{(A, C) \mid A \subseteq G_k, |A| \le m, C \in G_k\}$. Putting `and`, `imp`, `iff`, `top`, `bot` *inside* `Form` when sequents $(A, C)$ already encode $\bigwedge A \to C$ causes massive syntactic redundancy (`⊤ ∧ ⊤`, `¬¬φ`, `φ → (ψ → φ)`, `x = x`, `fst (x, y) = x`). Meanwhile, a minimal real deep-learning proposition (e.g. Milestone 3's without-replacement bound) has `Form.size` $\ge 30\text{–}45$, where $|G_k|$ exceeds $10^{20}$ and >99.9999% of enumerated items are boolean/$\beta$-redex noise. Under `SPEC.md:224` and `ROADMAP.md:64`, Milestone 1's enumerator will produce huge syntactic counts with near-zero scientific signal and cannot reach a single Milestone 3 statement within any tractable budget $k$.
  2. **Monomorphic non-dependent `Ty`/`Form` cannot express dimension-indexed learning theorems:** `SPEC.md:66, 74–80` restricts $\mathcal{G}_0$ to non-dependent `Type 0` sorts and finite quantifier pools `Sig.quantTys : List Ty`. In deep learning theory, dimensions (`p`, `n`, `m`, `L`, `d`, `H`, `r`) index types (`ZMod p`, `Fin n → X × Y`, `TwoLayerNet d m`, `Matrix (Fin N) (Fin M) ℝ`, `Tensor ℝ [H, d]`). You cannot state Milestone 3's theorems universally over `p` and `n` in $\mathcal{G}_0$ without freezing a single numerical instance in $\Gamma$.
- **Concrete deep-learning counterexample or missing phenomenon:**
  Even the simplest universal theorem of Milestone 3 — `∀ (p : ℕ) [NeZero p] (n : ℕ), ...` over `ZMod p` and `Fin n → (ZMod p × ZMod p) × ZMod p` — is unexpressible in `SPEC.md §2.4`'s non-dependent `Form`. Likewise, $L$-layer depth propagation (`∀ L : ℕ, ...`, `TransformerGeneralization.lean:137`) and width scaling (`∀ m : ℕ, ...`) cannot be universally quantified in $\mathcal{G}_0$.
- **Proposed correction with theoretical justification:**
  1. **Stratify $\mathcal{G}$ explicitly (keeping $G_k = \mathcal{P}_k$ 100% honest):** Define the primary enumerated fragment $\mathcal{P}^{\text{atom}}_k$ over canonical $\beta$-normal terms (or first-order + explicit combinators without arbitrary $\beta$-redexes) and atomic/relational domain formulas (predicates, quantitative inequalities, tail/probability bounds, limits), letting sequents $(A \vdash C)$ carry conjunction and implication rather than duplicating boolean logic inside `Form`. Add boolean/quantifier combinators as an explicit outer grammar layer $\mathcal{G}_{\text{fol}}$ with separate connective budget $b_{\text{bool}}$ (e.g. $b_{\text{bool}} \le 1$).
  2. **Add telescopic index parameters (`p, n, m, L, d : ℕ`) and indexed type constructors (`Fin`, `ZMod`, `Vec`, `Mat`) to `CtxSpec`/`Ty` in the spec now** so M1 $\to$ M3 is an additive extension, not a rewrite.
  3. **Anti-tautology accounting in `atlas/graph.json`:** Classify every proved sequent into `tier1-logical` vs `tier2-substantive` (non-vacuous, minimal premises, uses $\ge 1$ mathematical rule, conclusion not in premises), and exclude `tier1-logical` sequents and non-minimal weakenings from "compositional leverage" metrics.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-2 — Milestone 3's Finite-Class Without-Replacement Bound Is Asymptotically Vacuous for Exact Recovery and Fails to Illuminate Overparameterization or Grokking
- **Severity:** `Critical`
- **Source location:** `docs/design/ROADMAP.md` Milestone 3 (lines 54–65); cross-checked with `formal/core/Assumptions/Instances/ModularAddition.lean:24–39` and `formal/core/Bridge/Demo/ModularAddition.lean:48–119`.
- **Precise objection:**
  1. **Vacuity for exact recovery:** For $p \ge 5$, let $\pi = (1\;2) \in S_p$ be a single transposition. Then $f^*_\pi(a, b) = \pi(\pi(a) + \pi(b))$ equals $a + b$ whenever $a, b, a+b \notin \{1, 2\}$ (and also when $a=0$ or $b=0$ or $\{a,b\}=\{1,2\}$). Hence $f^*_\pi \neq f^*_{\mathrm{id}}$, yet its population 0-1 risk is strictly less than $6/p$ (for $p=97$, $564/9409 \approx 0.0599 < 6/97$). Exact class size is $|\mathcal{H}| = p!/\varphi(p)$ (since $\mathrm{Aut}(\mathbb{Z}/p\mathbb{Z}) \cong (\mathbb{Z}/p\mathbb{Z})^\times$ leaves $f^*_\pi$ unchanged). To reject transpositions ($\varepsilon < 6/p$), M3.2's naive uniform union bound demands $n \ge (\log(p!/\varphi(p)) + \log(1/\delta))/(6/p) \sim \frac{1}{6} p^2 \log p$, exceeding the entire domain size $p^2$ for all $p \gtrsim 1100$ (and for all $p \ge 2$ at $\varepsilon = 1/p^2$). By contrast, a **distance-stratified union bound** recovers $\pi$ up to automorphism at $n = \Theta(p \log p)$.
  2. **Overparameterization & grokking untouched:** M3.2 assumes an oracle ERM restricted to $\mathcal{H} = \{f^*_\pi\}$. Neural networks trained on modular addition are overparameterized and memorize first ($\theta_{\text{mem}} \notin \mathcal{H}$, $\widehat{R}_S = 0$, $R_P \approx 1 - 1/p$); M3.2 says nothing about delayed grokking via weight decay / margin maximization.
  3. **Unspecified input representation obscures gauge symmetry:** Under one-hot embeddings + isotropic init + GD/AdamW, permuting tokens by $\pi$ is a **gauge symmetry** of training dynamics; under integer/binary encodings, $\pi$ destroys smoothness.
  4. **Existing BLR additivity bridge breaks under unknown $\pi$:** `Bridge/Demo/ModularAddition.lean` tests $f(x)+f(y)=f(x+y)$, which requires knowing $+$. Under unknown $\pi$, property testing must test $\pi$-invariant group axioms (associativity, commutativity, cancellativity).
- **Proposed correction with theoretical justification:**
  Restructure Milestone 3 into three explicitly separated tiers: **M3-A** (combinatorial/information-theoretic: exact $|\mathcal{H}| = p!/\varphi(p)$, distance-stratified without-replacement exact recovery at $n = \Theta(p \log p)$ + comparison with naive union bound, coupon-collector lower bound $\Omega(p\log p)$, $\pi$-invariant associativity/commutativity/cancellativity bridge tester); **M3-B** (neural expressivity, explicit input encoding + one-hot $\pi$-gauge equivariance, Fourier width-$O(p)$ MLP representation, NTK/lazy failure vs min-$L_2$/max-margin Fourier bias); **M3-C** (grokking two-phase dynamics, critical fraction $\alpha_c(p)$, AdamW weight decay, Fourier vs coset circuits, non-abelian extensions — explicitly `open`/`conjecture`).
- **Recommended disposition:** `Must fix before freeze`

---

### DL-3 — Conflation of Architecture, Parameterization, Initialization, and Evaluation Loss Regresses Behind `atlas/programme/`'s 11-Facet Schema
- **Severity:** `Critical`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.1–2.2 (lines 26–61); `docs/design/SPEC.md` §1, §2.3 (lines 15, 87–99); cross-checked with `atlas/programme/scope.toml:8–73`, `atlas/programme/assumptions.toml:198–366`, `formal/core/Assumptions/Architecture.lean:39–49`.
- **Precise objection:**
  `atlas/programme/` deliberately separated Architecture vs Parameterization, Initialization vs Optimizer, and Training Objective vs Evaluation Metric; draft v0.1 collapses them back into 6-axis `Setting`.
- **Concrete deep-learning counterexample or missing phenomenon:**
  NTK vs $\mu$P/Mean-Field (same architecture, opposite limits from parameterization/init scaling); LoRA $(U_0, V_0) = (0,0)$ vs $(0, V_0)$ stationary-point asymmetry (`claims.toml:773`); surrogate training loss (cross-entropy + weight decay, negative ELBO, teacher-forced CE) vs deployment metric (0-1 error, ECE calibration, TV/$W_2$, autoregressive rollout accuracy).
- **Proposed correction with theoretical justification:**
  Add first-class L3 structural extensions $\Delta_{\mathrm{param}}$, $\Delta_{\mathrm{init}}$, and $\Delta_{\mathrm{eval}}$ alongside locked `Setting`, with a complete 11-facet reconciliation table in `FOUNDATIONS.md §2.2`.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-4 — Missing Continuous-Time Dynamics, Stopping-Time Plateaus, Multi-Scale Ordered Limits, and Singular Learning Theory / RLCT Observables
- **Severity:** `Critical`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.1–2.2 (lines 37, 59–61), §3.3 (line 89); `docs/design/SPEC.md` §1, §4.1; `docs/design/ROADMAP.md` M2.3; cross-checked with `formal/core/Theory/Training/Singular/{AnalyticRLCT,BalancedPlateau,StoppingRule,PlateauEndToEnd}.lean`.
- **Precise objection:**
  The repository's own deepest 19-file Singular Learning Theory & RRR plateau tower (`Theory/Training/Singular/`) cannot be represented: `Setting.algorithm` is discrete `ℕ`-only (excluding ODE gradient flow, Clarke inclusions, SDE/mean-field Langevin); $\Gamma_{\mathrm{indexed}}$ uses a single `m : ℕ` (excluding iterated continuous/discrete limits $\lim_{n\to\infty}\lim_{\varepsilon\to 0^+}$ at data-driven stopping time $t(\varepsilon) = \Theta(\log(1/\varepsilon))$ and proportional double-descent regimes); Bayesian/Gibbs posteriors and RLCT $\lambda$ are missing; `TrainsTo` (`optError → 0`) misses directional margin convergence and actively destroys optimal plateau stopping.
- **Proposed correction with theoretical justification:**
  Add $\Delta_{\mathrm{flow}}$ (continuous-time ODE/inclusion/SDE trajectories + stopping-time functionals), generalize $\Gamma_{\mathrm{indexed}}$ to Mathlib `Filter`-indexed multi-scale $\Gamma_{\mathrm{scale}}(\mathcal{I}, \mathcal{F})$ with ordered iterated limits, add $\Delta_{\mathrm{singular}}$ (prior, analytic KL/loss, Gibbs posterior, zeta function, RLCT $\lambda$), and broaden optimization observables beyond `TrainsTo`.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-5 — Black-Box Model Abstraction (`Θ → X → O`) Excludes Internal Representations, Evolving Kernels ($K_t$), Attention/Hidden States, and Mechanistic Interventions
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.1–2.2; `docs/design/SPEC.md` §1, §2.3; cross-checked with `FeatureLearningAdvantage.lean`, `MultiStepSpectralBias.lean`, `AttentionAblation.lean`, `TransformerGeneralization.lean:54–65`, `atlas/programme/claims.toml:55–61, 612–618, 659–665`.
- **Precise objection:**
  Opaque `model : Θ → X → O` cannot express feature displacement $\|h_t - h_0\|$, evolving tangent kernels $K_t$, attention weights, or localized head-ablation / circuit interventions (`safety_intervention_tradeoff_bound`).
- **Proposed correction:**
  Add white-box / factored representation extension $\Delta_{\mathrm{rep}}$ exposing intermediate representations $h^{(\ell)}_\theta$, tangent kernels $K_\theta$, and localized intervention operators $\mathcal{I}$.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-6 — Over-Reliance on Uniform Convergence and Missing Data-Dependent Generalization Contexts (Algorithmic Stability, Coupled Neighboring Datasets, PAC-Bayes, CMI)
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.2; `docs/design/SPEC.md` §4.1; `docs/design/ROADMAP.md` M3.2; cross-checked with `PACBayes.lean`, `TrajectoryGeneralization.lean`, `atlas/programme/claims.toml:711–750`, `2020-steinke20b`.
- **Precise objection:**
  Uniform convergence is vacuous for interpolating deep networks (Nagarajan–Kolter 2019). Draft v0.1 lacks coupled neighboring-dataset contexts ($S \simeq S'$ sharing randomness for algorithmic stability & DP) and prior-posterior/supersample contexts (PAC-Bayes, CMI).
- **Proposed correction:**
  Add $\Gamma_{\mathrm{coupled}}$ (neighboring-dataset / clean-vs-intervened / shared-seed couplings) and $\Delta_{\mathrm{pacbayes/cmi}}$, registering `PACBayes.catoni_pacBayes`, stability $\to$ generalization, and `TrajectoryGeneralization` as Tier-2 rules.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-7 — Missing Autoregressive / Sequence / In-Context Learning Context Family, and Severely Underspecified Generative Modeling ($\Gamma_{\mathrm{gen}}$)
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.2 (lines 55, 59); `docs/design/ROADMAP.md` M4.1; cross-checked with `atlas/programme/scope.toml:174–213`, `claims.toml:326–418, 464–520`, `Near.lean:18`.
- **Precise objection:**
  No sequence/autoregressive/ICL context family (context length $L$ vs rollout horizon $H$, teacher-forcing vs closed-loop decoding, two-level meta-task ICL); $\Gamma_{\mathrm{gen}}$ lacks VAE encoder-decoder/ELBO/latent-symmetry structure and Diffusion forward semigroup + score network + reverse-sampler error decomposition; measure-theoretic TV/KL/$W_p$ prerequisites need explicit scoping.
- **Proposed correction:**
  Add $\Gamma_{\mathrm{seq}}$ (+ $\Delta_{\mathrm{icl}}$) and structured extensions $\Gamma_{\mathrm{gen}} \triangleleft \Delta_{\mathrm{latent}}$ and $\Gamma_{\mathrm{gen}} \triangleleft \Delta_{\mathrm{diff}}$, with general TV/KL/$W_p$ scoped as a Milestone 4.0 prerequisite.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-8 — Additive `CostModel` Misses Multiplicative Scaling Laws, Pareto Frontiers, and Statistical-Computational Oracle Gaps (SQ/CSQ/Memory)
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §3.1, §5.3; `docs/design/SPEC.md` §2.3, §4.1; cross-checked with `atlas/literature/needs.toml:52–68`, `sgd-leap-complexity.md`, `claims.toml:366–374, 406–411`.
- **Precise objection:**
  Scalar additive `Cost f ≤ B` misses multiplicative compute ($C = cND$), quadratic attention FLOPs $O(H^2 d)$ / KV-cache memory $O(LHd)$, multi-observable Pareto frontiers, and SQ/CSQ/bounded-memory oracle lower bounds.
- **Proposed correction:**
  Upgrade `CostModel` to a multi-resource vector with additive + multiplicative/horizon composition rules, add Pareto-frontier proposition forms, and add oracle/resource-class extension $\Delta_{\mathrm{oracle}}$.
- **Recommended disposition:** `Clarify in v1`

---

### DL-9 — Incomplete Reconciliation with the 7 COLT Misfits (`needs.toml`) and `atlas/programme/`'s 11 Profiles & 24 Capabilities
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §2.2; `docs/design/ROADMAP.md` M4.1–4.2; cross-checked with `atlas/literature/{needs,colt-open-problems}.toml`, `Extensions.lean`, `atlas/programme/*`.
- **Precise objection:**
  Six concrete gaps remain: deterministic/adversarial online learning (`StreamSampling` is stochastic-only), explicit action/MDP/adaptive-holdout/DP structure in `AdaptiveProtocol`, two-stage pretrained adaptation / LoRA (`pretrained-adaptation`), confidence calibration (`calibration`) and init signal propagation (`init-scale`), passive shift vs active multi-distribution DRO, and black-box oracle reductions / non-monotone learning curves.
- **Proposed correction:**
  Add an explicit 7-misfit & 11-profile/24-capability reconciliation matrix in `FOUNDATIONS.md §2.2` introducing $\Gamma_{\mathrm{adv\text{-}online}}$, $\Gamma_{\mathrm{adapt}}$, and structured $\Gamma_{\mathrm{adaptive}}$ specializations.
- **Recommended disposition:** `Clarify in v1`

---

### DL-10 — Legacy `T1`–`T4` and 4-Modality Taxonomy Still Leaks Into `ROADMAP.md` and `AGENTS.reconciled.md` Without an Explicit Retirement Deliverable
- **Severity:** `Medium`
- **Source location:** `docs/design/ROADMAP.md` M0.3 (line 18), M3.3 (line 64); `docs/design/SPEC.md` §8 criterion 7 (line 327); `docs/design/AGENTS.reconciled.md` lines 16, 46.
- **Precise objection:**
  M0.3 standardizes "4 modalities" (contradicting `atlas/programme`'s 7 modes); no milestone demotes `check_atlas.py`/`export_blueprint.py`'s mandatory `T1`–`T4` partition gate; M3.3 lists targets in `T1`–`T5` order.
- **Proposed correction:**
  Mark `T1`–`T4`/4-modality docs in M0.3 as *legacy descriptive projection*, schedule explicit demotion of `check_atlas.py`'s mandatory T1–T4 gate in M2/M4, and de-pillar M3.3.
- **Recommended disposition:** `Must fix before freeze`

---

### DL-11 — Uncritical Indexing of Narrow 1-Step / 1D-Proxy Theorems in Existing `Theory/` (and `MuPScaling.standard` Naming Trap) Risks Hollow Leverage in Milestone 2
- **Severity:** `Medium`
- **Source location:** `docs/design/AUDIT.md` §1.1, §3 Gap 5; `docs/design/ROADMAP.md` M2.2–M2.3; cross-checked with `MuP.lean:6–28`, `FeatureLearningAdvantage.lean`, `GradientFlow.lean`, `InContextRetrieval.lean`, `Foundations/Optimization/Optimizers.lean`.
- **Precise objection:**
  Several existing `Theory/` files have very narrow hypotheses (`MuPScaling.standard` is actually a $O(1/m)$ kernel step, `FeatureLearningAdvantage` is 1-step/1-input/1D-ridge, `GradientFlow` assumes `derivL ≤ 0`, `InContextRetrieval` assumes per-step logit separation); also `Foundations/Optimization/Optimizers.lean` already wraps TorchLean SGD/Momentum/Adam/AdamW.
- **Proposed correction:**
  Require M2.3 (`SeedTheory`) to expose exact restrictive hypotheses mechanically in premise sets $A$, and update `AUDIT.md` / M2.2 to lift `Foundations/Optimization/Optimizers.lean` directly.
- **Recommended disposition:** `Clarify in v1`

---

### DL-12 — Tier-2 Compositional Deduction Rules Rely Overwhelmingly on Worst-Case Product/Sum Propagation That Explodes in Deep Networks
- **Severity:** `Medium`
- **Source location:** `docs/design/FOUNDATIONS.md` §5.3; `docs/design/SPEC.md` §4.1; `docs/design/ROADMAP.md` M1.4 & M5.
- **Precise objection:**
  Naive $\prod L_i$ and uniform union bounds explode exponentially with depth/width.
- **Proposed correction:**
  Expand Tier-2 rule registry to include residual $1/L$ scaling (`DeepResidualScaling`, `TransformerGeneralization`), contractive-recurrence propagation, divergence chain rules / DPI / Pinsker / TV telescoping, Ledoux–Talagrand Rademacher contraction & Dudley chaining, PAC-Bayes / stability-to-generalization, and surrogate-to-evaluation excess-risk transfer.
- **Recommended disposition:** `Clarify in v1`
