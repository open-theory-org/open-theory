# Adversarial Mathematical Audit Report: OpenTheory Draft v0.1 Specification

**Reviewer Role:** Independent Mathematician (Structures, Probability, Algebra & Composition)  
**Audited Documents:** `docs/design/FOUNDATIONS.md`, `docs/design/SPEC.md`, `docs/design/AUDIT.md`, `docs/design/ROADMAP.md`, `docs/design/AGENTS.reconciled.md`  
**Cross-Checked Codebase:** `formal/core/Assumptions/*`, `formal/core/Theory/Pillars.lean`, `formal/core/Theory/Regions/*`, `formal/core/Bridge/*`, `formal/core/Assumptions/Instances/*`, `formal/core/Models/Grammar/Syntax.lean`, `formal/vendors/StatLean/*`, `tests/regression/check_atlas.py`, and pinned Mathlib (`56a00585`).

---

## Executive Summary

The draft v0.1 architecture makes the right high-level pivot away from a hard-coded `T1`–`T4`/`T1`–`T6` taxonomy toward bounded formal grammars, explicit structural contexts, and kernel-checked composition. However, **the current draft cannot be frozen**: it contains **5 Critical** and **3 High** mathematical defects (plus **1 Medium** audit/hygiene finding) spanning structural context geometry, group-theoretic identifiability, without-replacement concentration hypotheses, measure-theoretic junk values in `Setting`/`Algorithm`/`LogLoss`, polymorphic vs. single-structure semantics, order theory of the assumption preorder/lattice, and missing side conditions across Tier-2 composition rules.

Summary by disposition:
- **Must fix before freeze (6 findings):** `MS-1`, `MS-2`, `MS-3`, `MS-4`, `MS-5`, `MS-6`
- **Clarify in v1 (3 findings):** `MS-7`, `MS-8`, `MS-9`

---

## Detailed Findings

### MS-1 — Structural Context Extensions Form a DAG, Not the Proposed Linear Chain $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{metric}} \triangleleft \Gamma_{\mathrm{prob}} \triangleleft \Gamma_{\mathrm{cost}}$; Isolation Theorem Is Broken by `SPEC.md §2.4`
- **Severity:** `Critical`
- **Source locations:**
  - `docs/design/SPEC.md §8` (line 322)
  - `docs/design/ROADMAP.md M1.3` (line 33)
  - `docs/design/SPEC.md §2.3–§2.4` (lines 84–121)
  - `docs/design/FOUNDATIONS.md §3.1` (line 72)
- **Precise objection:**
  1. **False linearity of structural extensions:** Both `SPEC.md §8` (#2) and `ROADMAP.md M1.3` mandate a linear extension chain $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{metric}} \triangleleft \Gamma_{\mathrm{prob}} \triangleleft \Gamma_{\mathrm{cost}}$. This is mathematically false and directly violates `FOUNDATIONS.md §3.1`'s Strict Explicitness Invariant:
     - **Probability does not extend metric structure:** A probability space $(X, \mathcal{F}, P)$ requires only `[MeasurableSpace X]` and `Measure X`, with **no metric or topology**. Indeed, OpenTheory's own `Assumptions.Setting` (`formal/core/Assumptions/Basic.lean:68–75`) has `[MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]` and no metric; discrete combinatorial domains (`Bool`, `ZMod p`, finite graphs in Milestone 3) have probability and $0$–$1$ risk without any metric. Forcing $\Gamma_{\mathrm{metric}} \triangleleft \Gamma_{\mathrm{prob}}$ silently injects a `PseudoEMetricSpace` onto every probabilistic setting.
     - **Metric structure does not supply a measurable space:** In Lean/Mathlib, `PseudoEMetricSpace X` intentionally does **not** extend `MeasurableSpace X` (doing so creates $\sigma$-algebra diamonds, e.g., discrete vs. Borel, and on non-second-countable spaces the Borel $\sigma$-algebra of $X \times Y$ strictly contains the product of Borel $\sigma$-algebras!). Linking a metric/topology to a $\sigma$-algebra requires an **explicit compatibility mixin** (`[OpensMeasurableSpace X]` or `[BorelSpace X]`).
     - **Topology is strictly weaker than metric:** `Continuous` needs only `[TopologicalSpace]`, not `[PseudoEMetricSpace]`.
     - **Computational cost is orthogonal to both metric and probability:** Parameter counts, circuit size, FLOPs, and sequential cost composition apply directly on $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{cost}}$ without metrics or measures. Algebraic structure ($\Gamma_{\mathrm{group}}$ for Milestone 3) is likewise orthogonal.
  2. **Internal type-level contradiction breaking the Isolation Theorem (`SPEC.md §2.3–§2.4`, `§8`):**
     - `SPEC.md §8` #1 declares one finite signature $\Sigma_0$ covering bare functions, metric/Lipschitz/continuity, probability/$0$–$1$ loss, and cost.
     - Yet in `SPEC.md §2.4` (lines 107–142) and `§2.6` (lines 182–193), `Term (Σ : Sig) : List Ty → Ty → Type`, `Form (Σ : Sig) : List Ty → Type`, and `enumForm Σ Γ k` depend **only on `Σ` and `Γ : List Ty`** — `CtxSpec.structs` is never passed to `Term`/`Form`/`enumForm`! Under a single $\Sigma_0$, `Lipschitz` and `Cost` are **still formable in $\Gamma_{\mathrm{bare}}$**!
     - Moreover, `StructId` in `CtxSpec` (line 90) is not explicitly parameterized by sort/type: in a context `[X, Y, Z, f : X → Y, g : Y → Z]` with `[Metric X, Metric Y]` (but NOT `Metric Z`), `LipschitzWith L f` must be admissible while `LipschitzWith L g` must be rejected.
     - Minor factual error in `SPEC.md §2.3` line 99: given the `Term`/`Form` grammar of `§2.4` (`lam`, `pair`, `fst`, `snd`, `all`, `ex`), $\Gamma_{\mathrm{bare}} = [X, Y, f : X \to Y, x : X]$ admits far more than "$x, f, f(x)$, and $f(x) = f(x)$" (e.g., $\lambda u.\, u$, $(x, f(x))$, $\forall u : X, \exists v : Y, f(u) = v$).
- **Counterexample / mathematical refutation:**
  - *Metric $\not\Rightarrow$ Borel measurable product:* Let $X$ be an uncountable discrete metric space (cardinality $> \mathfrak{c}$). Every subset is open, so $\mathcal{B}(X \times X) = \mathcal{P}(X \times X)$, whereas the product $\sigma$-algebra $\mathcal{B}(X) \otimes \mathcal{B}(X)$ does not even contain the diagonal $\Delta_X$ (Nedoma's pathology). Thus a metric does not canonically induce a compatible product measurable structure without explicit Borel/second-countability hypotheses.
  - *Probability $\not\Rightarrow$ metric:* `Assumptions/Instances/ModularAddition.lean:36–39` defines uniform population and without-replacement sampling on $(\mathrm{ZMod}\ p)^2$ with zero metric structure.
- **Proposed correction with mathematical justification:**
  - Replace the linear chain in `SPEC.md §8` and `ROADMAP.md M1.3` with an **explicit structural extension DAG (join-semilattice of extensions)** rooted at $\Gamma_{\mathrm{bare}}$:
    - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{top}} \triangleleft \Gamma_{\mathrm{metric}}$ (topological $\to$ metric),
    - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{meas}} \triangleleft \Gamma_{\mathrm{prob}}$ (measurable $\to$ probability/risk),
    - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{cost}}$ (computational cost model),
    - $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{group}}$ (algebraic structure),
    - explicit **amalgamated / compatibility joins** such as $\Gamma_{\mathrm{metric}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{prob}}$ (adding `[BorelSpace X]` so `Continuous → Measurable` becomes derivable!) and $\Gamma_{\mathrm{prob}} \vee \Gamma_{\mathrm{cost}}$.
  - Fix the AST/signature coupling in `SPEC.md §2.3–§2.4`: either (a) index every capability as `StructDecl := (kind : StructKind) × (targetSorts : List Ty)` and attach `reqStructs : List StructDecl` to every `OpDecl`/`PredDecl`, defining the effective signature $\Sigma(\Gamma) := \Sigma_0|_{\text{reqStructs} \subseteq \Gamma.\text{structs}}$ so the isolation theorem becomes a genuine theorem about $\Sigma(\Gamma) \subsetneq \Sigma(\Gamma \triangleleft \Delta)$; or (b) make extensions act explicitly on pairs $(\Sigma, \Gamma) \triangleleft (\Delta_\Sigma, \Delta_\Gamma)$ with sort-indexed capability guards.
- **Recommended disposition:** `Must fix before freeze`

---

### MS-2 — Relabelled Modular Addition (`ROADMAP.md` M3): Non-Identifiability of $\pi$, Exact Cardinality $|\mathcal{H}_p| = p!/\varphi(p)$, and Conflation of Distributional vs. Realized-Subset Identifiability
- **Severity:** `Critical`
- **Source locations:**
  - `docs/design/ROADMAP.md M3.2–M3.3` (lines 58–64)
  - `formal/core/Theory/Pillars.lean:69–71` (`Identifiable`)
  - `formal/core/Theory/Regions/Identifiability.lean:80–115`
- **Precise objection:**
  1. **M3.3 asks for an impossible theorem ("which partial operation-table subsets uniquely determine $\pi$"):** For $f^*_\pi(a, b) = \pi(\pi^{-1}(a) + \pi^{-1}(b) \bmod p)$ with $\pi \in S_p = \mathrm{Equiv.Perm}(\mathrm{ZMod}\ p)$, the permutation $\pi$ is **NOT identifiable even from the entire $p \times p$ operation table** for any $p \ge 3$!
  2. **Loose cardinality in M3.2:** M3.2 states `$|\mathcal{H}| \le p!$` without identifying the exact group-theoretic quotient or exact cardinality $|\mathcal{H}_p| = p! / \varphi(p)$.
  3. **Conflation of distributional identifiability (`Sampling.WithoutReplacement`) with realized-subset identifiability (`Sampling.FixedDesign`):** Under `Sampling.WithoutReplacement` of size $1 \le n \le p^2$, the **dataset law** `s.sampling` already uniquely determines the entire table $f^*_\pi$ at **$n = 1$** (since the marginal of the first draw is uniform on all $p^2$ pairs). Asking which *partial operation-table subsets* $S \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ uniquely determine the operation is a question about a **fixed realized subset** (`FixedDesign` / uniqueness of extension $h|_S = h'|_S \implies h = h'$), NOT about the random sampling law $D_n$!
  4. **Structural inadequacy of `Pillars.Identifiable` (`Pillars.lean:69–71`):** `Identifiable R target` requires literal equality `target s = target s'` in a fixed type `α`. It cannot natively express (i) identifiability up to a symmetry/gauge group (here $\mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})$, and in neural networks neuron permutation/scaling symmetries) without manually quotienting $\alpha$, or (ii) setting-dependent $P_X$-a.e. identifiability — which is why `Theory/Regions/Identifiability.lean:80–94` (`task_ae_eq_of_sampling_eq`) is forced to bypass `Pillars.Identifiable` altogether!
- **Exact mathematical proof & counterexample:**
  - **Theorem (Fiber & exact cardinality of relabelled cyclic group laws):** Let $S_p = \mathrm{Equiv.Perm}(\mathbb{Z}/p\mathbb{Z})$ act on binary operations $(\mathbb{Z}/p\mathbb{Z})^2 \to \mathbb{Z}/p\mathbb{Z}$ by transport of structure $(\pi \cdot f)(a, b) = \pi(f(\pi^{-1}(a), \pi^{-1}(b)))$, so $f^*_\pi = \pi \cdot (+)$. For any $\pi, \sigma \in S_p$, setting $x = \pi^{-1}(a), y = \pi^{-1}(b)$ and $\alpha = \sigma^{-1} \circ \pi \in S_p$:
    $$f^*_\pi = f^*_\sigma \iff \forall x, y \in \mathbb{Z}/p\mathbb{Z},\ \alpha(x + y) = \alpha(x) + \alpha(y) \iff \alpha \in \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z}) \cong (\mathbb{Z}/p\mathbb{Z})^\times.$$
    Thus the stabilizer of $(+)$ is $\mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})$ of order $\varphi(p) = |(\mathbb{Z}/p\mathbb{Z})^\times|$, and every fiber $\{\pi' \in S_p \mid f^*_{\pi'} = f^*_\pi\} = \pi \cdot \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})$ has exact size $\varphi(p)$.
    - **Refutation of $\pi$-identifiability for all $p \ge 3$:** Since $\varphi(p) \ge 2$ for every $p \ge 3$ (e.g., $p = 3$: $\pi = \mathrm{id}$ and $\sigma = (1\;2)$, i.e., $x \mapsto -x \bmod 3$, satisfy $f^*_\pi(a, b) = a + b = f^*_\sigma(a, b)$ for **all** $(a, b) \in (\mathbb{Z}/3\mathbb{Z})^2$), no subset of $(\mathbb{Z}/p\mathbb{Z})^2$ — not even the full table — determines $\pi$.
    - **Exact cardinality of $\mathcal{H}_p = \{f^*_\pi \mid \pi \in S_p\}$:** By the Orbit–Stabilizer Theorem,
      $$|\mathcal{H}_p| = |S_p / \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})| = \frac{p!}{\varphi(p)}.$$
      For prime $p \ge 2$, $\varphi(p) = p - 1$, so $|\mathcal{H}_p| = \frac{p!}{p - 1} = p \cdot (p - 2)!$.
      (Sanity check: $p=1 \Rightarrow 1$; $p=2 \Rightarrow 2$ [choice of identity]; $p=3 \Rightarrow 3!/2 = 3$ [choice of identity uniquely fixes the $\mathbb{Z}/3\mathbb{Z}$ table]; $p=4 \Rightarrow 4!/2 = 12$ [4 choices of identity $\times$ 3 choices of order-2 element]; $p=5 \Rightarrow 5!/4 = 30$.)
    - **Note on partial-table identification of $f^*_\pi$ (the coset $\pi \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})$):** For prime $p$, $f^*_\pi$ IS uniquely determined by as few as $p - 1$ carefully chosen entries (e.g., $p - 1$ entries of one non-identity row $b \mapsto f^*_\pi(g, b)$ determine the full $p$-cycle $L_g$, hence the unique element $e$ with $L_g(e) = g$ is the identity and $k \cdot g = L_g^k(e)$ fixes the entire table).
- **Proposed correction with mathematical justification:**
  - In `ROADMAP.md M3.3`, replace *"uniquely determine $\pi$"* with *"uniquely determine the group operation $f^*_\pi$ (equivalently, the coset $\pi \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z}) \in S_p / \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z})$), while proving the formal non-identifiability of $\pi$ itself for all $p \ge 3$"*.
  - In `ROADMAP.md M3.2`, state the exact orbit-stabilizer cardinality $|\mathcal{H}_p| = p!/\varphi(p)$ (tightening the sample complexity by $\log \varphi(p)$) and prove it formally in Lean via `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`.
  - Explicitly separate **distributional identifiability** (`Identifiable` on $D_n$, true for $n \ge 1$ under `WithoutReplacement`) from **fixed-design / realized-subset identifiability** ($S \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ separating $\mathcal{H}_p$).
  - Generalize identifiability in the new generative library to **relational / quotient identifiability** `IdentifiableUpTo R rel` (`∀ s ∈ R, ∀ s' ∈ R, s.sampling = s'.sampling → rel s s'`), covering both gauge/automorphism equivalence and $P_X$-a.e. equivalence (`s.task =ᵐ[s.population] s'.task`).
- **Recommended disposition:** `Must fix before freeze`

---

### MS-3 — Missing Hypotheses & Counterexamples in the Without-Replacement Generalization Bound (`ROADMAP.md` M3.2) and Degeneracy of `Sampling.WithoutReplacement`
- **Severity:** `Critical`
- **Source locations:**
  - `docs/design/ROADMAP.md M3.1–M3.2` (lines 62–63)
  - `formal/core/Assumptions/Sampling.lean:66–68` (`WithoutReplacement`)
- **Precise objection:**
  `ROADMAP.md M3.2` states:
  > *"Proves once for any finite deterministic target class $\mathcal{H}$ under uniform without-replacement sampling: $\Pr[\exists h \in \mathcal{H} : \widehat{R}_S(h) = 0 \wedge R_P(h) > \varepsilon] \le |\mathcal{H}| e^{-n\varepsilon}$, yielding $n \ge (\log|\mathcal{H}| + \log(1/\delta))/\varepsilon$"*
  This omits four mathematically essential hypotheses — dropping any of them either **refutes the inequality** or causes silent degeneration to the zero measure in Lean:
  1. **Loss bounded in $[0, 1]$ (`Objective.Bounded01`) is missing** — and M3.1 line 62 explicitly lists *"0-1/cross-entropy loss"*, for which the inequality is **FALSE**!
  2. **Population $P$ must equal $\mathrm{Unif}(\mathcal{X})$** (matching the uniform without-replacement draw domain).
  3. **Sample-size range $1 \le n \le |\mathcal{X}|$ is missing:** In `formal/core/Assumptions/Sampling.lean:66–68`,
     `WithoutReplacement κ S := S = (uniformOn {x : Fin n → X | Function.Injective x}).bind (labelled κ)`.
     Whenever **$n > |\mathcal{X}|$**, `{x : Fin n → X | Function.Injective x} = ∅`, so `uniformOn ∅ = 0` and **`S` collapses silently to the zero measure `0`** (NOT a probability measure)! For `n = 0`, `StatLean`'s `empRisk` returns junk `0` (`(0:ℝ)⁻¹ * 0 = 0`), while for the inverted bound $n \ge (\log|\mathcal{H}| + \log(1/\delta))/\varepsilon$, one requires $\varepsilon > 0$, $\delta > 0$, $|\mathcal{H}| \ge 1$, AND non-degeneracy requires $n \le |\mathcal{X}|$ (for relabelled modular addition, $N = p^2$, so the bound is non-vacuous only when $\varepsilon \gtrsim \frac{p \log p + \log(1/\delta)}{p^2}$, i.e., $\varepsilon = \Omega(\frac{\log p}{p})$, NOT exact $0$-error $\varepsilon < 1/p^2$!).
  4. **Measurability of `X` (`[MeasurableSingletonClass X]`):** Without discrete measurability on finite `X`, `labelled κ` need not be measurable on `Fin n → X`, causing `.bind (labelled κ)` to hit Mathlib's `Measure.map` junk value (`dirac Classical.ofNonempty`).
- **Counterexamples & complete rigorous verification of the valid theorem:**
  - **Counterexample 1 (Non-$[0,1]$ / scaled or cross-entropy loss):** Take $|\mathcal{X}| = N = 100$, $P = \mathrm{Unif}(\mathcal{X})$, $n = 10$, $|\mathcal{H}| = 1$, loss $\ell(o, y) = 10 \cdot \mathbf{1}[o \neq y]$. Let $h$ disagree with $f^*$ on $k = 1$ point. Then $R_P(h) = 10/100 = 0.10 > \varepsilon := 0.05$, yet
    $$\Pr[\widehat{R}_S(h) = 0] = 1 - \frac{10}{100} = 0.90 > e^{-10 \cdot 0.05} = e^{-0.5} \approx 0.6065 = |\mathcal{H}| e^{-n\varepsilon}.$$
    (For cross-entropy loss with finite logits, $\widehat{R}_S(h) = 0$ is impossible and loss is unbounded above.)
  - **Counterexample 2 (Non-uniform $P \neq \mathrm{Unif}(\mathcal{X})$):** Take $N = 100$, $P = \mathrm{Dirac}(x_1)$, $0$–$1$ loss, $h$ wrong only at $x_1$, $n = 10$, $\varepsilon = 0.5$. Then $R_P(h) = 1 > 0.5$, yet under uniform without-replacement draws from $\mathcal{X}$, $\Pr[\widehat{R}_S(h) = 0] = 0.90 > e^{-5} \approx 0.0067$.
  - **Exact proof under the corrected hypotheses:** Assume finite nonempty $\mathcal{X}$ ($N = |\mathcal{X}|$, `[MeasurableSingletonClass X]`), $P = \mathrm{Unif}(\mathcal{X})$, $1 \le n \le N$, deterministic target $f^*$, `Sampling.WithoutReplacement`, `Objective.Bounded01` ($0 \le \ell \le 1$), finite $\mathcal{H}$, $\varepsilon > 0$.
    Fix $h \in \mathcal{H}$ with $R_P(h) > \varepsilon$, and let $B_h = \{x \in \mathcal{X} : \ell(h(x), f^*(x)) > 0\}$, $k = |B_h|$.
    - Since $0 \le \ell \le 1$, $R_P(h) = \frac{1}{N} \sum_{x \in B_h} \ell(h(x), f^*(x)) \le \frac{k}{N}$, so $\frac{k}{N} \ge R_P(h) > \varepsilon$.
    - Since $\ell \ge 0$ and $n \ge 1$, $\widehat{R}_S(h) = 0 \iff \forall i \in \mathrm{Fin}\ n,\ X_i \notin B_h$.
    - If $n > N - k$, no injective tuple avoids $B_h$, so $\Pr[\widehat{R}_S(h) = 0] = 0 \le e^{-n\varepsilon}$.
    - If $n \le N - k$, counting injective maps $\mathrm{Fin}\ n \hookrightarrow \mathcal{X} \setminus B_h$ vs. $\mathrm{Fin}\ n \hookrightarrow \mathcal{X}$ gives exact hypergeometric probability:
      $$\Pr[\widehat{R}_S(h) = 0] = \frac{(N - k)^{\underline{n}}}{N^{\underline{n}}} = \frac{\binom{N - k}{n}}{\binom{N}{n}} = \prod_{j=0}^{n-1}\left(1 - \frac{k}{N - j}\right).$$
      For every $0 \le j < n \le N - k$, we have $0 < N - j \le N$ and $0 \le 1 - \frac{k}{N - j} \le 1 - \frac{k}{N} \le e^{-k/N} < e^{-\varepsilon}$ (by $1 - u \le e^{-u}$, Mathlib `Real.add_one_le_exp`). Multiplying over $j = 0, \dots, n - 1$ yields $\Pr[\widehat{R}_S(h) = 0] \le (1 - k/N)^n \le e^{-n k / N} \le e^{-n\varepsilon}$ (strictly sharper than IID sampling!).
    - A finite union bound over $\{h \in \mathcal{H} : R_P(h) > \varepsilon\}$ gives $\le |\mathcal{H}| e^{-n\varepsilon}$ (and $\le (|\mathcal{H}| - 1) e^{-n\varepsilon}$ if $f^* \in \mathcal{H}$).
    - *(Bonus generalization)* For **noisy** tasks with $0$–$1$ loss and `Sampling.WithoutReplacement`, setting $a_x = 1 - \kappa(x)(\{y : y \neq h(x)\}) \in [0, 1]$, Maclaurin's inequality gives $\mathbb{E}[\prod_{i=1}^n a_{X_i}] = e_n(a)/\binom{N}{n} \le (e_1(a)/N)^n = (1 - R_P(h))^n \le e^{-n R_P(h)}$, so the deterministic-target restriction can even be relaxed for $0$–$1$ loss!
- **Proposed correction with mathematical justification:**
  - Add the explicit side conditions `Population.Uniform`, `Objective.Bounded01` (or `Objective.ZeroOne`), `[MeasurableSingletonClass X]`, `1 ≤ n ∧ n ≤ Nat.card X`, `0 < ε`, and (for sample-complexity inversion) `0 < δ`, `1 ≤ Nat.card H` to `ROADMAP.md M3.2`. Explicitly note that cross-entropy loss is NOT covered by this rule.
  - Add a proved `IsProbabilityMeasure` lemma for `Sampling.WithoutReplacement` carrying the explicit guard `n ≤ Nat.card X` (and `[MeasurableSingletonClass X]`, `[IsMarkovKernel κ]`).
- **Recommended disposition:** `Must fix before freeze`

---

### MS-4 — Measure-Theoretic & `sInf` Junk Values in `Setting`, `Algorithm`, `Objective.LogLoss`, and `Pillars` Silently Corrupt Core Learning Quantities
- **Severity:** `Critical`
- **Source locations:**
  - `docs/design/FOUNDATIONS.md §2.1` (lines 30–39)
  - `formal/core/Assumptions/Basic.lean:46–76, 118–134`
  - `formal/core/Assumptions/Objective.lean:34`
  - `formal/core/Theory/Pillars.lean:85–112`
  - `formal/core/Theory/Regions/ZeroOne.lean:101–120`
- **Precise objection:**
  `FOUNDATIONS.md §2.1` adopts `Assumptions.Setting` and its derived risk/training predicates (`risk`, `empRisk`, `classRisk`, `bayesRisk`, `optError`, `TrainsTo`, `Generalizes`) as the canonical supervised core, **while misstating `Algorithm.step`'s Lean type and failing to fence four severe Mathlib junk-value pathologies** that make propositions in the generative space silently false or vacuously true:
  1. **Bochner integral `0`-junk corrupts `risk`, `bayesRisk`, `approxError`, and `excessRisk` for non-integrable nonnegative losses:** `Setting.risk` (`Basic.lean:121`) uses Mathlib's `ℝ`-valued Bochner integral `∫ z, s.pointLoss θ z ∂s.law`, which returns **`0`** whenever the integrand is non-integrable or not `AEStronglyMeasurable`. Consequently, `s.bayesRisk` (`sInf` over all measurable predictors $X \to O$) collapses to `0` whenever **any** measurable predictor has non-integrable nonnegative loss! (Notably, `ZeroOne.lean:109–114` already silently exploits `integral_undef` in `bayesRisk_le_zero`.)
  2. **`ℝ`-valued `sInf` junk corrupts `classRisk`, `bayesRisk`, `optError`, and `TrainsTo`:** In `ℝ`, `sInf ∅ = 0` and `sInf S = 0` for any unbounded-below set $S$. If $\Theta = \emptyset$ (explicitly allowed by `ArchitectureIs`), `classRisk = 0` and `sInf (Set.range (s.empRisk d)) = 0`. If `s.empRisk d` is unbounded below, `optError d θ = s.empRisk d θ - 0` becomes **negative**, so `TrainsTo t 0 0` holds vacuously! (While `Pillars.lean:43` moved `minimaxExcess` to `ℝ≥0∞` specifically to avoid `sInf`/`iSup` junk, `risk`/`classRisk`/`bayesRisk`/`optError`/`excessRisk` were left in `ℝ`!)
  3. **`Objective.LogLoss` (`Objective.lean:34`) is broken under Mathlib `Real.log`:** `def LogLoss (loss : (Y → ℝ) → Y → ℝ) := loss = fun p y => -Real.log (p y)` has no probability-simplex constraint and uses `Real.log`, where `Real.log 0 = 0` and `Real.log (-x) = Real.log x`. Predicting $p(y) = 0$ on the true label receives **zero loss** instead of $+\infty$; predicting $p(y) = -e^{10}$ receives loss $-10$; and unbounded $p(y) > 1$ drives `s.bayesRisk` to junk `0`.
  4. **`Algorithm.step` is NOT a `Kernel` (`FOUNDATIONS.md §2.1` line 37 is factually wrong) and `Measure.map`/`bind` produces silent garbage:** `FOUNDATIONS.md §2.1` line 37 claims `Algorithm` has *"stochastic/deterministic transition kernels $\kappa_t$"*. In `Basic.lean:46–49`, `step : ℕ → D → U → Measure U` is a **bare unmeasurable function** (`D` does not even carry `[MeasurableSpace D]`), and `params : U → Θ` has no measurability guard.
     - In pinned Mathlib (`Mathlib/MeasureTheory/Measure/Map.lean:99–106`), when `¬ AEMeasurable f μ` and `μ ≠ 0`, `μ.map f` is defined as **`Measure.dirac Classical.ofNonempty`** — which **IS a probability measure**!
     - Since `Measure.bind μ f := (μ.map f).join` (`GiryMonad.lean:228`), a non-measurable `A.params` turns `paramLaw d t` into a Dirac mass at an arbitrary garbage parameter `Classical.ofNonempty : Θ` (passing `IsProbabilityMeasure (s.learningLaw t)`!); a non-measurable `d ↦ (paramLaw d t).map (Prod.mk d)` collapses `s.learningLaw t` (`Pillars.lean:94–95`) to an arbitrary `Classical.ofNonempty : Measure ((Fin n → X × Y) × Θ)`, completely ignoring the dataset and optimizer!
     - Conversely, setting `A.init = 0` yields `s.learningLaw t = 0`, making `TrainsTo t ε 0`, `Generalizes t ε 0`, and `expectedExcess t = 0` hold **trivially for every $\varepsilon \in \mathbb{R}$**!
     - Similarly, in `Basic.lean:81`, `dataLaw P κ = P ⊗ₘ κ` returns **`0`** whenever `¬ SFinite P` or `¬ IsSFiniteKernel κ` (`MeasureCompProd.lean:50–58`).
- **Concrete counterexamples:**
  - *Bochner-junk destruction of `bayesRisk` with existing primitives:* Let $X = Y = O = \mathbb{R}$, `s.population = cauchyMeasure 0 1` (`Population.Cauchy`), `s.task` = additive $\mathcal{N}(0, 1)$ noise around $0$, `s.loss = Squared`. The true Bayes predictor $g^*(x) = 0$ has risk $\mathbb{E}[\xi^2] = 1$, and every measurable $g$ truly has $\mathbb{E}[(g(X) - \xi)^2] = \mathbb{E}[g(X)^2] + 1 \ge 1$. Yet the measurable predictor $g_{\mathrm{bad}}(x) = x$ makes $(X - \xi)^2$ non-integrable, so Mathlib evaluates `∫ z, (g_bad z.1 - z.2)^2 ∂s.law = 0`. Consequently, **`s.bayesRisk = 0` (wrong!)**, `s.excessRisk g* = 1`, and `s.excessRisk g_bad = 0`!
  - *Vacuous `TrainsTo`/`Generalizes` via zero measure:* Any `Setting` with `algorithm.init = 0` satisfies `s.TrainsTo t (-100) 0` and `s.Generalizes t (-100) 0`!
- **Proposed correction with mathematical justification:**
  - Do not break the locked `Assumptions.Setting` definition, **but** establish two non-negotiable rules in `FOUNDATIONS.md §2.1` & `SPEC.md`:
    1. Correct `FOUNDATIONS.md §2.1` line 37 to state honestly that `Algorithm.step` is currently a raw map `ℕ → D → U → Measure U` (not a `Kernel`), and define an explicit **`WellPosedSetting` / `MeasurableAlgorithm` / `IntegrableLoss` predicate bundle** (requiring `IsProbabilityMeasure s.population`, `IsMarkovKernel s.task`, `IsProbabilityMeasure s.sampling`, `IsProbabilityMeasure A.init`, `Measurable (uncurry (A.step t))` with Markov fiber measures, `Measurable A.params`, `Nonempty Θ`, and `Integrable` / `Bounded01` loss) as a mandatory guard for probabilistic `Setting` contexts in `Generative`.
    2. For **nonnegative losses** (including `Squared`, `ZeroOne`, and properly typed `PMF`/density `LogLoss`), define an additive **`ℝ≥0∞`-valued Lebesgue risk (`ennRisk := ∫⁻ z, ENNReal.ofReal (s.pointLoss θ z) ∂s.law`, or directly for `loss : O → Y → ℝ≥0∞`)** and `EReal`/`ℝ≥0∞`-valued `ennClassRisk` / `ennBayesRisk` / `ennOptError` where non-integrability yields `+∞` (NEVER `0`!) and `sInf ∅ = ⊤`! Replace `Objective.LogLoss` in new generative contexts with an `ℝ≥0∞`-valued cross-entropy on `PMF Y` (or probability densities) where $-\log 0 = +\infty$.
- **Recommended disposition:** `Must fix before freeze`

---

### MS-5 — Denotational Semantics `Interp Σ` (`SPEC.md §2.7` & `§4.2`) Conflates Single-Structure Satisfaction with Polymorphic Structural Validity
- **Severity:** `Critical`
- **Source locations:**
  - `docs/design/SPEC.md §2.7` (lines 197–208)
  - `docs/design/SPEC.md §4.2` (lines 248–251)
  - `docs/design/FOUNDATIONS.md §5.2` (lines 160–168)
  - `docs/design/SPEC.md §2.1` (line 66)
- **Precise objection:**
  1. In `SPEC.md §2.7`, an interpretation `Interp Σ` maps each base sort `b ∈ Σ.baseSorts` to a **single fixed concrete Lean `Type`**, and sequent truth is defined as:
     $$\llbracket (\Gamma, A \vdash C) \rrbracket_I \;:\equiv\; \forall \rho : \mathrm{Env}\ I\ \Gamma,\ \Big(\bigwedge_{a \in A} \llbracket a \rrbracket_\rho\Big) \to \llbracket C \rrbracket_\rho,$$
     while `SPEC.md §4.2` defines `witnessed`, `refuted-inconsistent`, and `disproved` solely by quantifying over `ρ : Env I Γ` for that single `I`.
  2. This breaks the fundamental model-theoretic duality of mathematical structures ($\Gamma_{\mathrm{bare}}$, $\Gamma_{\mathrm{metric}}$, $\Gamma_{\mathrm{prob}}$, $\Gamma_{\mathrm{group}}$):
     - **Unsound "theorems" from accidental properties of one fixed model $I$:** Fixing `I` to `X := ℝ, Y := ℝ` makes $\mathbb{R}$-specific facts (connectedness, linear order, dimension 1) hold as "theorems of $\Gamma_{\mathrm{metric}}$", while fixing `I` to `X := Unit` makes `LipschitzWith 0 f` a "theorem" and makes `∃ x y : X, x ≠ y` falsely tagged `refuted-inconsistent`!
     - **Unsound inconsistency refutations:** Proving `∀ ρ : Env I Γ, ¬ ⋀ A` for one fixed `I` (e.g., `X := Bool`) does NOT prove that $A$ is inconsistent in $\Gamma_{\mathrm{metric}}$ — only that $A$ has no model on `Bool`!
  3. **Hidden universe-level clash (`SPEC.md §2.1` line 66):** `SPEC.md §2.1` fixes all types in $\mathcal{G}_0$ to denote into `Type 0`, whereas `Models.Grammar.Arch` lives in **`Type 1`** (`AUDIT.md:50`, `Models/Grammar/Syntax.lean`), so neural-grammar architectures cannot directly inhabit a base sort of $\mathcal{G}_0$ without universe lifting or an explicit `Type 0` code/index!
  4. **Degenerate non-vacuity witnesses:** Without domain non-degeneracy axioms, `witnessed` can be trivially satisfied by `X = Empty`, `X = Unit`, `n = 0`, or zero measures (just as `Bridge/Transfer.lean:258–265`'s `exampleSetting` uses `n = 0`, `sampling = 0`, `algorithm.init = 0`, `Θ = Unit`, which is fine only because `Holds.near` ignores those fields).
- **Proposed correction with mathematical justification:**
  - Distinguish explicitly in `SPEC.md §2.7` and `atlas/graph.json` between:
    1. **Polymorphic structural contexts** (like $\Gamma_{\mathrm{bare}}, \Gamma_{\mathrm{metric}}, \Gamma_{\mathrm{prob}}, \Gamma_{\mathrm{group}}$), parameterized by a family $\mathcal{I}(\Gamma)$ of admissible Lean interpretations $(I, \text{instances})$ satisfying $\Gamma.\text{structs}$, where:
       - **Theorem validity:** $\forall I \in \mathcal{I}(\Gamma),\ \forall \rho : \mathrm{Env}\ I\ \Gamma,\ (\bigwedge_{a \in A} \llbracket a \rrbracket_{I,\rho}) \to \llbracket C \rrbracket_{I,\rho}$;
       - **Inconsistency (`refuted-inconsistent`):** $\forall I \in \mathcal{I}(\Gamma),\ \forall \rho : \mathrm{Env}\ I\ \Gamma,\ \neg \bigwedge_{a \in A} \llbracket a \rrbracket_{I,\rho}$;
       - **Non-vacuity (`witnessed`):** $\exists I \in \mathcal{I}(\Gamma),\ \exists \rho : \mathrm{Env}\ I\ \Gamma,\ \bigwedge_{a \in A} \llbracket a \rrbracket_{I,\rho}$;
       - **Refutation (`disproved`):** $\exists I \in \mathcal{I}(\Gamma),\ \exists \rho : \mathrm{Env}\ I\ \Gamma,\ (\bigwedge_{a \in A} \llbracket a \rrbracket_{I,\rho}) \wedge \neg \llbracket C \rrbracket_{I,\rho}$.
    2. **Fixed-domain contexts** (like $(\mathbb{Z}/p\mathbb{Z})^2$ in Milestone 3), where the concrete domain is explicitly part of $\Gamma$'s specification (and $\mathcal{I}(\Gamma)$ is a singleton or parameterized only by $p$).
  - Document the `Type 0` vs. `Type 1` (`Arch`) boundary explicitly and require non-degeneracy checks (`Nonempty`, `Nontrivial`, `IsProbabilityMeasure`) for meaningful non-vacuity witnesses.
- **Recommended disposition:** `Must fix before freeze`

---

### MS-6 — Order-Theoretic Errors in the Proved-Entailment Preorder & Quotient-Lattice Specification (`FOUNDATIONS.md §5.1`)
- **Severity:** `High`
- **Source locations:**
  - `docs/design/FOUNDATIONS.md §5.1` (lines 149–158)
  - `docs/design/SPEC.md §3.1` (lines 216–219)
- **Precise objection:**
  `FOUNDATIONS.md §5.1` makes four mathematically inaccurate claims about $\preceq_{\mathcal{R}}$ and the quotient poset $\mathcal{L}_{\mathcal{R}}(\Gamma, k)$:
  1. **$\preceq_{\mathcal{R}}$ is NOT a preorder on an arbitrary finite registry $\mathcal{R}_{\text{ver}}$:** Defining $A \preceq_{\mathcal{R}} B \iff \forall b \in B, (\Gamma, A, b) \in \mathcal{R}_{\text{ver}}$ fails **reflexivity** unless $\mathcal{R}_{\text{ver}}$ contains $(\Gamma, A, a)$ for every $a \in A$, and fails **transitivity** unless $\mathcal{R}_{\text{ver}}$ is closed under multi-premise cut (`∀ b ∈ B, (Γ, A, b) ∈ R` and `(Γ, B, c) ∈ R` $\implies$ `(Γ, A, c) ∈ R`). Likewise, $[A] \sqcap [B] = [A \cup B]$ requires `rule_id` + `rule_weaken` so that $A \cup B \preceq A$ and $A \cup B \preceq B$.
  2. **Meets are NOT closed inside the $m$-bounded conjecture space $\mathcal{C}_{k, m}$ (`SPEC.md §3.1`):** If $|A| \le m$ and $|B| \le m$, then $|A \cup B|$ can be up to $2m > m$, leaving $\mathcal{C}_{k, m}$.
  3. **The disjunction join claim `"[A ∨ B] when the grammar contains disjunction and closure is computed over P_k"` (line 157) is FALSE:** Even for singletons $A = \{p\}, B = \{q\}$ with $p, q \in \mathcal{P}_k$, $\mathrm{Form.size}(p \vee q) = 1 + \mathrm{size}(p) + \mathrm{size}(q) > k$ whenever $\mathrm{size}(p) + \mathrm{size}(q) \ge k$, so $p \vee q \notin \mathcal{P}_k$! Moreover, even when $p \vee q \in \mathcal{P}_k$, $[\{p \vee q\}]$ equals $[\{p\}] \sqcup [\{q\}]$ in $\mathcal{L}_{\overline{\mathcal{R}}}(\Gamma, k)$ **only if** $\overline{\mathcal{R}}$ is closed under `or_intro` AND `or_elim`.
  4. **"Refines monotonically as new proofs enter $\mathcal{R}$" is directionally wrong for the quotient:** Adding new proved sequents ($\mathcal{R} \subseteq \mathcal{R}'$) adds entailments and therefore **coarsens** (merges!) equivalence classes via a surjective meet-semilattice homomorphism $\mathcal{L}_{\overline{\mathcal{R}}} \twoheadrightarrow \mathcal{L}_{\overline{\mathcal{R}}'}$ (which need NOT preserve joins!).
- **Exact mathematical analysis:**
  Let $\overline{\mathcal{R}}$ be the deductive closure of $\mathcal{R}_{\text{ver}}$ under the structural rules `id`, `weaken`, and multi-premise `cut` on $\mathcal{P}(\mathcal{P}_k(\Sigma, \Gamma))$ (the full finite powerset of $\mathcal{P}_k$, unbounded by premise count $m$). Then:
  - $\preceq_{\overline{\mathcal{R}}}$ IS a genuine preorder;
  - The quotient $\mathcal{L}_{\overline{\mathcal{R}}}(\Gamma, k) = \mathcal{P}(\mathcal{P}_k) / {\equiv_{\overline{\mathcal{R}}}}$ is a **finite meet-semilattice with top $\top = [\emptyset]$ and meet $[A] \sqcap [B] = [A \cup B]$**;
  - Because every finite meet-semilattice with $\top$ is automatically a finite lattice, the join ALWAYS exists and has the exact explicit formula:
    $$[A] \sqcup_{\overline{\mathcal{R}}} [B] = \big[\{ p \in \mathcal{P}_k \mid (\Gamma, A, p) \in \overline{\mathcal{R}} \wedge (\Gamma, B, p) \in \overline{\mathcal{R}} \}\big].$$
  - As $\mathcal{R} \subseteq \mathcal{R}'$ grows, the equivalence classes coarsen, while the semantic region of the join **tightens downward** ($\mathfrak{C}_{[A] \sqcup_{\overline{\mathcal{R}}'} [B]} \subseteq \mathfrak{C}_{[A] \sqcup_{\overline{\mathcal{R}}} [B]}$), monotonically shrinking the outer approximation toward $\mathfrak{C}_A \cup \mathfrak{C}_B$.
- **Proposed correction with mathematical justification:**
  - Define $\preceq$ explicitly on the structural closure $\overline{\mathcal{R}}$ over $\mathcal{P}(\mathcal{P}_k(\Sigma, \Gamma))$ (or note that on $\mathcal{C}_{k, m}$ only partial meets with $|A \cup B| \le m$ exist); state the exact formula for $[A] \sqcup_{\overline{\mathcal{R}}} [B]$ above; remove the false "$[A \vee B] \in \mathcal{P}_k$" claim; and state the exact coarsening/downward-tightening monotonicity behavior under $\mathcal{R} \subseteq \mathcal{R}'$.
- **Recommended disposition:** `Must fix before freeze`

---

### MS-7 — Tier-2 Composition Rules (`SPEC.md §4.1`) Omit Critical Side Conditions, Misstate `Holds.near`, Mischaracterize `minimaxExcess_ge_of_sampling_eq`, and Overclaim Union Bounds & Cost Additivity
- **Severity:** `High`
- **Source locations:**
  - `docs/design/SPEC.md §4.1` (lines 238–245)
  - `docs/design/FOUNDATIONS.md §5.3` (lines 174–176)
  - `docs/design/ROADMAP.md M1.4` (line 34)
  - Cross-checked against `formal/core/Bridge/Transfer.lean:27–29, 230–234`, `formal/core/Theory/Regions/Statistics.lean:56–61`, `formal/core/Theory/Regions/Limits.lean:53–59`, `formal/core/Models/Grammar/Syntax.lean:412`, `formal/vendors/StatLean/StatLean/StatisticalLearning/Core/Defs.lean:112–125`.
- **Precise objection & rule-by-rule mathematical audit:**
  1. **`rule_union_bound` (`measure_union_le`):**
     - *Hidden coupling requirement:* `measure_union_le` applies only to two sets on the **same measurable space and same measure $\mu$**. Combining failure events across `Bridge.locate` (on `sampleLaw Q m`), `uniformDeviation_le` (on `s.sampling`), and `TrainsTo` (on `s.learningLaw t`) requires an explicit **coupling / product measure** with verified measure-preserving projections (which for `s.learningLaw t` requires `IsProbabilityMeasure (paramLaw d t)` and `AEMeasurable` — see `MS-4`).
     - *Outer-measure failure in the complementary ("high probability $\ge 1 - \delta$") form:* While upper-tail failure bounds $\mu(B_1) \le \delta_1 \wedge \mu(B_2) \le \delta_2 \implies \mu(B_1 \cup B_2) \le \delta_1 + \delta_2$ hold without measurability or independence, the **good-event form** $\mu(G_1) \ge 1 - \delta_1 \wedge \mu(G_2) \ge 1 - \delta_2 \implies \mu(G_1 \cap G_2) \ge 1 - (\delta_1 + \delta_2)$ **FAILS WITHOUT MEASURABILITY** (crucial because `StatLean/Core/Defs.lean:112–125` states PAC/uniform convergence on raw outer-measure events!).
     - *Counterexample (Bernstein set):* Let $B \subset [0, 1]$ be a Bernstein set (every uncountable closed set meets both $B$ and $B^c$). Then every measurable subset of $B$ or $B^c$ is null, so outer Lebesgue measure satisfies $\lambda^*(B) = 1 \ge 1 - 0$ and $\lambda^*(B^c) = 1 \ge 1 - 0$ ($\delta_1 = \delta_2 = 0$), yet $\lambda^*(B \cap B^c) = \lambda^*(\emptyset) = 0 < 1 - (0 + 0) = 1$!
     - Also note `ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ = ENNReal.ofReal (δ₁ + δ₂)` requires `0 ≤ δ₁, 0 ≤ δ₂`.
  2. **`rule_near_transfer` (`Bridge.Transfer.Holds.near`):**
     - `SPEC.md §4.1` line 242 misstates this as `"R-guarantee + RetaskBound ⊢ Near ε R-guarantee"`. In `Bridge/Transfer.lean:230–234`, `Holds.near` applies **only** to deterministic target sets $T \subseteq (X \to Y)$ (not arbitrary regions $R$ or noisy tasks), requires `hT : ∀ g ∈ T, Measurable g`, `hB0 : 0 ≤ B`, **`hε : ε ≠ ⊤`** (mandatory because `⊤.toReal = 0` in Lean — without `ε ≠ ⊤`, `Near ⊤ ∅` would yield `s.risk θ ≤ b + 0` for all noiseless settings!), `RiskRegular B θ` (finite population, loss in `[0, B]`, `Measurable (s.pointLoss θ)`), and transfers **ONLY fixed-parameter population risk `s.risk θ ≤ b`**, NOT trained-parameter guarantees!
     - *Exact refutation for trained-parameter transfer:* As `Bridge/Transfer.lean:27–29` itself warns, if `taskDist P f g = ε`, then under $n$ IID examples the exact total variation distance between the two dataset laws is $\mathrm{TV}(P_f^{\otimes n}, P_g^{\otimes n}) = 1 - (1 - \varepsilon)^n$ (the samples coincide iff none of the $n$ draws lands in $\{f \neq g\}$). Thus a trained learner can suffer $1 - (1 - \varepsilon)^n = \Theta(n\varepsilon)$ error degradation on `Near ε T`, NOT $O(B\varepsilon)$!
  3. **`rule_finite_class_hoeffding` (`Theory.Regions.uniformDeviation_le`):**
     - Requires `[IsProbabilityMeasure s.law]` (population probability + Markov task), `Sampling.IID`, `Objective.Bounded01`, `Finite Θ` (parameter cardinality, not distinct-function count), `1 ≤ n`, `0 < ε`, AND **`hmeas : ∀ θ, Measurable (s.pointLoss θ)`**.
     - *Counterexample proving `hmeas` cannot be dropped:* Take $X = [0, 1]$ with Lebesgue measure $\lambda$, $Y = \mathrm{Unit}$, $\Theta = \mathrm{Unit}$, `s.pointLoss () (x, ()) = 1_B(x)` for a Bernstein set $B \subset [0, 1]$. Since $\mathbf{1}_B$ is not `AEStronglyMeasurable`, Mathlib sets `s.risk () = 0`. On every $d \in B^n$, `s.empRisk d () = 1`, so `|empRisk - risk| = 1 > 1/2`. By induction on $n$ via Tonelli's theorem, for any measurable $E \supseteq B^{n+1}$, $G = \{x' \in [0, 1]^n : \lambda(E_{x'}) = 1\}$ is measurable and contains $B^n$ (each slice $E_{x'} \supseteq B$ has $\lambda(E_{x'}) \ge \lambda^*(B) = 1$), giving $\lambda^{\otimes n,*}(B^n) = 1$. Hence at $n = 10, \varepsilon = 1/2$, LHS $= 1 > 2 e^{-5} \approx 0.0135 =$ RHS!
  4. **`rule_le_cam_two_point` (`Theory.Regions.minimaxExcess_ge_of_sampling_eq`):**
     - Misleadingly named: `Limits.lean:53–59` is **only** the degenerate `s₁.sampling = s₂.sampling` ($\mathrm{TV} = 0$) non-identifiability case! It cannot derive ANY finite-sample minimax lower bound (such as $\Omega(\sqrt{d/n})$ or sample lower bounds in M3.3 where $D_1 \neq D_2$ for all $n \ge 1$), which requires the true Le Cam bound $\frac{\Delta}{2}(1 - \mathrm{TV}(D_1, D_2)) \ge \frac{\Delta}{2}(1 - \sqrt{\frac{1}{2}\mathrm{KL}(D_1 \| D_2)})$. It also requires `Measurable s₁.risk` and `∀ A ∈ 𝒜, IsProbabilityMeasure ((s₁.withAlgorithm A).learningLaw t)`.
  5. **`rule_add_cost` (`Arch.numParams_append` / `CostModel`):**
     - `OpenTheory.Grammar.Arch.numParams_append` (`Syntax.lean:412`) applies only to untied parameter-list concatenation (with weight tying via `ParamMap`, parameter count is strictly subadditive, not additive). For general `CostModel`s, sequential composition is NOT universally additive (e.g., peak memory, parallel latency, sample complexity, or compute when $f$'s output size scales $g$'s cost, such as attention sequence length). This rule requires an explicit `SubadditiveCost` axiom on `CostModel` + matching intermediate domain/codomain types.
  6. **`rule_lipschitz_comp`, `rule_continuous_comp`, `rule_lipschitz_continuous`:**
     - Require exact coincidence of the intermediate `PseudoEMetricSpace Y` instance (and metric-induced topology coherence for `LipschitzWith.continuous`), `ℝ≥0` (not unconstrained `ℝ`, avoiding `Real.toNNReal` clamping negative numbers to `0`!), and matching domain/codomain types. Moreover, `SPEC.md §4.1` line 239 claims `rule_lipschitz_comp` *"iterates automatically to $L$-layer depth $\prod_{i=1}^L L_i$"*: composing concrete pairs in $\mathcal{G}_0$ yields fixed small depth $k$, not a universally quantified $L$-layer induction theorem over `List`/`Fin L`.
  7. **Tier-3 structural composition (`FOUNDATIONS.md §5.3` line 176, `SPEC.md §4.1` line 245):** Honestly fenced as conjectural until proved in Lean — good! Keep this separation strict.
- **Proposed correction with mathematical justification:**
  - Document the exact formal premise list (every side condition above) for each Tier-2 rule in `SPEC.md §4.1`.
  - Rename `rule_le_cam_two_point` to `rule_indistinguishable_minimax_lb` (and add true TV/KL Le Cam + Pinsker as a Milestone 2/4 Tier-2 rule using Mathlib's `InformationTheory.klDiv`!).
  - Restrict `rule_union_bound` to upper-tail failure events on a shared measure space (or require `NullMeasurableSet` + `IsProbabilityMeasure` for complementary good-event bounds), and explicitly tag `rule_near_transfer` as *fixed-parameter deterministic-task risk transfer only*.
- **Recommended disposition:** `Clarify in v1`

---

### MS-8 — Mathlib Reuse Oversight (`InformationTheory.klDiv`) & Structural Deficiencies in the Proposed Extended Context Families (`FOUNDATIONS.md §2.2`, `ROADMAP.md M4.1`)
- **Severity:** `High`
- **Source locations:**
  - `docs/design/FOUNDATIONS.md §2.2` (lines 48–60)
  - `docs/design/ROADMAP.md M4.1` (line 74)
  - `docs/design/AUDIT.md §2` (line 81)
  - Cross-checked against `.lake/packages/mathlib/Mathlib/InformationTheory/KullbackLeibler/{Basic,ChainRule,DataProcessing}.lean`, `Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean:460`, `formal/core/Assumptions/Extensions.lean:350, 489`, `formal/core/Assumptions/Basic.lean:136`, `formal/core/Theory/Pillars.lean:140`.
- **Precise objection:**
  1. **Pinned Mathlib ALREADY HAS KL divergence (`InformationTheory.klDiv`):** Both `FOUNDATIONS.md §2.2` line 55 and `ROADMAP.md M4.1` line 74 plan to define KL divergence in `Foundations/Probability/`, and `AUDIT.md §2` missed it. In pinned Mathlib (`56a00585`), `Mathlib.InformationTheory.KullbackLeibler.{Basic,ChainRule,DataProcessing,KLFun}` already provides `InformationTheory.klDiv : Measure α → Measure α → ℝ≥0∞` (properly returning `∞` when `¬ μ ≪ ν` or `¬ Integrable (llr μ ν) μ`), Gibbs' inequality (`klDiv_eq_zero_iff`), the **chain rule**, and the **data processing inequality**! Similarly, `SignedMeasure.totalVariation` (`Jordan.lean:460`) and `Assumptions.Near.ipmDist` (on measurable indicators) already provide canonical constructions of TV distance.
  2. **$\Gamma_{\mathrm{gen}}$ conflates four incompatible structural layers:** Lumping TV, KL, $W_2$, VAEs (ELBO), and score/diffusion models (Fisher divergence) into a single flat context $\Gamma_{\mathrm{gen}}$ violates `FOUNDATIONS.md §3.1`:
     - **TV / KL:** require only `[MeasurableSpace Y]` (no metric); KL is `ℝ≥0∞`-valued and equals `∞` on singular supports.
     - **$W_2(P, Q)$:** requires `[MetricSpace Y]` + `[BorelSpace Y]` (plus `[StandardBorelSpace Y]` for optimal coupling existence) + finite second moments, defined via infimum over couplings $\Pi(P, Q)$.
     - **Fisher divergence $I(P \| Q)$:** requires Euclidean space $\mathbb{R}^d$, Lebesgue reference measure, and strictly positive $C^1$/Sobolev densities $p, q > 0$.
     - **VAE / ELBO:** requires a latent measurable space $Z$, prior $p(z)$, decoder Markov kernel $p_\theta(x \mid z)$, and variational encoder Markov kernel $q_\phi(z \mid x)$ with $q_\phi(\cdot \mid x) \ll p$ (NOT a single generator kernel $Q_\theta$).
  3. **Structural mismatches in sibling contexts vs. existing Lean anchors:**
     - **$\Gamma_{\mathrm{paired}}$ (`cf. Setting.withAlgorithm`) cannot compare distinct architectures or different-state optimizers:** In `Basic.lean:136` and `Pillars.lean:140` (`minimaxExcess`), `withAlgorithm` holds both `U` and `Θ` fixed! You cannot even compare GD (`U = Θ`) against Momentum (`U = Θ × Θ`) or Adam (`U = Θ × Θ × Θ × ℕ`), let alone MLP vs. Transformer ($\Theta_1 \neq \Theta_2$), without existentially abstracting/allowing distinct $(U_1, \Theta_1)$ and $(U_2, \Theta_2)$!
     - **$\Gamma_{\mathrm{adaptive}}$ (`AdaptiveProtocol`, `Extensions.lean:489–499`) breaks learner–environment separation:** `dataStep` takes the entire internal learner state `u_{t+1} : U` instead of an emitted action/query `a_t : A`, and bundles learner + environment into one monolith with no reward/regret comparator — preventing minimax regret statements $\inf_{\text{policy}} \sup_{\text{env}}$.
     - **$\Gamma_{\mathrm{randsize}}$ (`RandomSize.IsStoppingTime`, `Extensions.lean:350`)** forces everywhere-finite $\tau : (\mathbb{N} \to X \times Y) \to \mathbb{N}$, excluding standard `WithTop ℕ`-valued stopping times that are only finite a.s.
     - **$\Gamma_{\mathrm{indexed}}$ (`FOUNDATIONS.md §2.2` line 59)** uses a single index $m \in \mathbb{N}$, which cannot represent **order of limits** ($\lim_{t \to \infty}\lim_{m \to \infty}$ vs. $\lim_{m \to \infty}\lim_{t \to \infty}$ or proportional limits $n/d \to \gamma$), which require multi-indexed directed families / iterated Mathlib `Filter`s.
     - **$\Gamma_{\mathrm{stream}}$, $\Gamma_{\mathrm{multidist}}$, $\Gamma_{\mathrm{saddle}}$** omit adversarial/adaptive-adversary online regret, group-sampling access + worst-group aggregation, and minimax vs. maximin duality / equilibrium comparator specification respectively.
- **Proposed correction with mathematical justification:**
  - Reuse `InformationTheory.klDiv` directly (and define `tvDist` cleanly via `SignedMeasure.totalVariation` or `ipmDist` on measurable indicators, proving their equivalence on probability measures + Pinsker's inequality).
  - Split $\Gamma_{\mathrm{gen}}$ along the structural DAG ($\Gamma_{\mathrm{gen,meas}}$ for TV/KL, $\Gamma_{\mathrm{gen,metric}}$ for $W_2$, $\Gamma_{\mathrm{gen,diff}}$ for Fisher/score, $\Gamma_{\mathrm{gen,latent}}$ for ELBO/VAE).
  - Specify $\Gamma_{\mathrm{paired}}$ with distinct $(U_1, \Theta_1)$ and $(U_2, \Theta_2)$ sharing $(X, Y, O, P_X, K, \ell)$; factor `AdaptiveProtocol` into `(Mem, Action)` with `Action`-only environment interface; allow `WithTop ℕ` a.s.-finite stopping times; and formalize $\Gamma_{\mathrm{indexed}}$ with multi-parameter `Filter`s.
- **Recommended disposition:** `Clarify in v1`

---

### MS-9 — Verification of `AUDIT.md` Claims Against Actual Repo Code & Unreported Mathematical Traps in Existing Primitives
- **Severity:** `Medium`
- **Source locations:**
  - `docs/design/AUDIT.md` (lines 48, 81, 86, 116–122, 135–140)
  - `docs/design/FOUNDATIONS.md §2.1` (lines 41–42)
  - `docs/design/SPEC.md §2.4` (line 150)
  - `tests/regression/check_atlas.py:261–271, 387–388, 467–473`
  - `formal/core/Assumptions/Sampling.lean:75–76, 198–200`, `formal/core/Assumptions/Task.lean:176–177`
- **Precise audit verification:**
  1. **Verified accurate in `AUDIT.md`:**
     - **B1 (`check_atlas.py:387–388`):** Confirmed 100%. Across `atlas/assumptions/*/generated/*.toml`, exactly **229 of 2,651** generated `implies` entries carry a non-empty `condition` list, and `check_atlas.py:388` silently drops `imp.get("condition")`. Worse examples than `SatAnalyticOn → SatAnalyticAt` exist in the live atlas: `SatSetEqOn → SatAnalyticOn` (`predicate-data.toml:414`, dropping `AnalyticOn 𝕜 f s`) and `SatMeasureAbsolutelyContinuous → SatMeasureMutuallySingular` (`measure-predicate-measure-theory.toml:309`, dropping `μ₁.MutuallySingular ν₁`) are treated as unconditional implications in `closure()`!
     - **B2 (`check_atlas.py:467–473`), B3 (`Checks.{Budget,MLP,Registry}` omitted from `OpenTheory.lean` & `CertifiedDigits`), B4 (`packed-mlp-kernel-inference.toml` & `plateau-stopping-rule.toml` on `open-theory-research`), COLT counts (75 total, 34 outside, 41 in scope: 4 fit, 37 misfit = 33 setting + 3 modality + 1 quantity), `Theory/` `Setting` usage (exact 6 files), `FoML` single-file import (`StatisticalBridge.lean`), and `Bridge/Limits.lean` soundness:** All verified accurate.
  2. **Gaps & minor misstatements found during cross-check:**
     - **Missed Mathlib `InformationTheory.klDiv`** (`AUDIT.md:81` — see `MS-8`).
     - **Missed unguarded junk-value primitives in `Assumptions/`:** Beyond `Objective.LogLoss` and `Sampling.WithoutReplacement` (`MS-3`, `MS-4`), `Sampling.Contaminated` (`Sampling.lean:75–76`) and `Task.SymmetricLabelNoise` (`Task.lean:176–177`) take `ε, η : ℝ≥0∞` with **no `≤ 1` guard** (for `ε = 2`, truncated `1 - 2 = 0` yields `2 • Q`, not a probability measure!), and `Sampling.SelectionBiased` (`Sampling.lean:198–200`) collapses to `0` if `∫⁻ sel ∂ρ ∈ {0, ⊤}`.
     - **Omitted hypotheses in `FOUNDATIONS.md §2.1` lines 41–42:** A.e. uniqueness of disintegration (`Theory/Regions/Identifiability.lean:80`) requires **`[MeasurableSpace.CountableOrCountablyGenerated X Y]`** (false in general without countably generated labels or countable inputs, since uncountably many null sets cannot be unioned); and `sampling_canonical` (`Canonical.lean:151`) requires **`[IsProbabilityMeasure S]`**, not an arbitrary dataset measure.
     - **Minor AST validity omission in `SPEC.md §2.4` line 150:** `SPEC.md` requires `Ty.Valid Σ a` on `app` so `enumTerm_mem_iff` holds, but omits the symmetric `Ty.Valid Σ b` on `fst` and `Ty.Valid Σ a` on `snd` (without which an invalid hidden base sort in the projected-away component breaks `enumTerm` completeness!).
- **Proposed correction with mathematical justification:**
  - Record the unguarded `Assumptions/` primitives (`LogLoss`, `WithoutReplacement` for $n > |X|$, `Contaminated`/`SymmetricLabelNoise` for $\varepsilon, \eta > 1$, `SelectionBiased`) in `AUDIT.md` and guard them explicitly when lifting into `Assumptions/Generative/`.
  - Add `[MeasurableSpace.CountableOrCountablyGenerated X Y]` and `[IsProbabilityMeasure S]` to `FOUNDATIONS.md §2.1` lines 41–42, and add `Ty.Valid` checks on `fst`/`snd` hidden type arguments in `SPEC.md §2.4`.
- **Recommended disposition:** `Clarify in v1`

---

## Pre-Freeze Checklist (Required Before Specification v1 Approval)

1. Replace the linear chain $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{metric}} \triangleleft \Gamma_{\mathrm{prob}} \triangleleft \Gamma_{\mathrm{cost}}$ with an explicit **structural extension DAG** (including sort-indexed capabilities and `[BorelSpace]` joins) and couple `CtxSpec.structs` into `Term`/`Form`/`enumForm` (`MS-1`).
2. Fix Milestone 3's group theory: state non-identifiability of $\pi$ for all $p \ge 3$, exact cardinality $|\mathcal{H}_p| = p!/\varphi(p)$, separation of `WithoutReplacement` distributional identifiability vs. `FixedDesign` subset identifiability, and quotient/relational identifiability (`MS-2`).
3. Add the missing hypotheses (`Population.Uniform`, `Objective.Bounded01`, `1 ≤ n ≤ |X|`, `[MeasurableSingletonClass X]`, `ε, δ > 0`) to M3.2's without-replacement bound (`MS-3`).
4. Fence Bochner/`sInf`/`Measure.map`/`LogLoss` junk values with explicit `WellPosedSetting` / `MeasurableAlgorithm` guards and `ℝ≥0∞`-valued nonnegative risks (`MS-4`).
5. Separate polymorphic structural semantics ($\forall I \in \mathcal{I}(\Gamma)$ for proofs/inconsistency, $\exists I \in \mathcal{I}(\Gamma)$ for witnesses/countermodels) from fixed-domain contexts (`MS-5`).
6. Fix the preorder/quotient-lattice definition to act on the structural closure $\overline{\mathcal{R}}$ over $\mathcal{P}(\mathcal{P}_k)$ with the exact join formula and coarsening behavior (`MS-6`).
7. Complete all Tier-2 rule side conditions (`MS-7`), reuse Mathlib's `InformationTheory.klDiv` and refine the extended context families (`MS-8`), and fold the remaining repository audit details into `AUDIT.md`/`FOUNDATIONS.md`/`SPEC.md` (`MS-9`).
