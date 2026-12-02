# Adversarial Mathematical-Logic Audit of OpenTheory Draft v0.1

**Auditor role:** Independent Mathematical Logician  
**Audited documents:** `docs/design/FOUNDATIONS.md`, `docs/design/SPEC.md`, `docs/design/AUDIT.md`, `docs/design/ROADMAP.md`, `docs/design/AGENTS.reconciled.md`  
**Cross-checked repository anchors:** `formal/core/Assumptions/{Basic,Logic,Sampling,Extensions,Instances/ModularAddition}.lean`, `formal/core/Assumptions/Generated/PredEdges/MeasureTheory.lean`, `atlas/assumptions/population/generated/measure-predicate-measure-theory.toml`, `formal/core/Theory/{Pillars,Regions/Identifiability}.lean`, `formal/core/Bridge/Transfer.lean`, `tests/regression/{check_atlas,check_layers,statement_gate}.py`, `verifier/backends/formal/audit_axioms.lean`.

---

## Executive Verdict

**Recommendation: DO NOT FREEZE Specification v0.1 as currently drafted.**

The architectural direction—replacing the hard-coded `T1–T6` / `T1–T4` taxonomy with a deeply embedded bounded grammar, explicit context extensions, a unified proposition registry, and strict separation of syntactic enumeration from proof validity—is sound in spirit. However, the v0.1 formalization contains **6 Critical** and **5 High** mathematical-logic defects (plus **4 Medium** defects), including:

1. A **quantifier-polarity error** over interpretations $I$ vs. variable environments $\rho$ that breaks both zero-silent-assumptions and the definitions of `witnessed` and `disproved` (`ML-1`).
2. A **vacuity-laundering bug** where Tier-1 `rule_imp_intro` turns *every* `proved-vacuous` sequent into a `proved-nonvacuous` sequent (`ML-2`).
3. **Missing signature/type validity invariants** and an unresolved `app`/`fst`/`snd` design whose Option B has **infinite branching** on `fst`/`snd`, while naive cumulative splitting breaks `Nodup` (`ML-3`, `ML-4`).
4. **Mathematically false preorder/lattice claims** for $\preceq_{\mathcal{R}}$ and $\mathcal{L}_{\mathcal{R}}(\Gamma, k)$ (not reflexive/transitive on raw $\mathcal{R}_{\text{ver}}$; join is *not* $[A \vee B]$; quotient *coarsens* rather than refines and does *not* preserve joins; cardinality-bounded $|A| \le m$ lacks both meets and joins) (`ML-5`).
5. An **uncaught repo soundness bug worse than `AUDIT.md`'s B1**: even *unconditional* generated `PredEdges` (zero `condition` field in TOML) silently drop extra typeclass/structural preconditions like `[FiniteDimensional ℝ E]` (`ML-6`).
6. **Empty-domain soundness traps**, an **incomplete/fixed-budget proof calculus**, an **unstable `is_minimal_premises` definition**, **broken cross-context `prop_id`/de Bruijn indexing**, and an **AST-to-Lean-proof binding trust gap** (`ML-7`–`ML-11`).

---

## Summary Table of Findings

| ID | Severity | Area | Short Summary | Disposition |
| --- | --- | --- | --- | --- |
| **ML-1** | **Critical** | Semantics | Quantifier-polarity error on fixed vs. polymorphic `Interp Σ` breaks `Valid`/`witnessed`/`disproved` | Must fix before freeze |
| **ML-2** | **Critical** | Non-vacuity | `rule_imp_intro` launders every `proved-vacuous` sequent into `proved-nonvacuous`; inner vacuity unchecked | Must fix before freeze |
| **ML-3** | **Critical** | Grammar / $G_k = \mathcal{P}_k$ | `Sig` lacks `Ty.Valid` invariants; `Term.Valid`/`Form.Valid` undefined; ghost sorts break `enum*` & `Interp` | Must fix before freeze |
| **ML-4** | **Critical** | Enumeration / `Nodup` | Unresolved `app` "OR" (Option B has infinite branching on `fst`/`snd`); cumulative splitting breaks `Nodup`; `TermList` non-mutual encoding unspecified | Must fix before freeze |
| **ML-5** | **Critical** | Preorder / Lattice | Raw $\preceq_{\mathcal{R}}$ is not a preorder; join $\neq [A \vee B]$; quotient coarsens & breaks joins; $|A| \le m$ has no meets/joins | Must fix before freeze |
| **ML-6** | **Critical** | Repo Soundness (beyond B1) | Unconditional generated `PredEdges` silently require stronger typeclasses (`[FiniteDimensional ℝ E]`) & shift target args | Must fix before freeze |
| **ML-7** | **High** | Empty Domains | Possibly-empty sorts break `(∀ → ∃)`, vacuous quantifier elim, and dropping unused context vars | Must fix before freeze |
| **ML-8** | **High** | 4 Claims / $\mathcal{T}_\infty$ | Calculus $\mathcal{D}$ incomplete (missing rules & de Bruijn `subst`); fixed `budget` violates Claim 4; blurs $\mathcal{T}_\infty(\mathcal{D}) \subsetneq \mathcal{T}^{\mathrm{Lean}} \subsetneq \mathcal{T}^{\mathrm{sem}}$ | Must fix before freeze |
| **ML-9** | **High** | Premise Minimality | `is_minimal_premises` is non-monotonic/unstable as $\mathcal{R}$ grows and conflates subset-minimality with weakest-class maximality | Must fix before freeze |
| **ML-10** | **High** | Contexts / Monotonicity / IDs | Conflicting de Bruijn direction (`head = newest` vs `Γ ++ Δ`); `Form Σ` indexing breaks literal $\Sigma_0 \subseteq \Sigma_1$ inclusion; `prop:<sig>:<ctx>:...` breaks cross-context sharing | Must fix before freeze |
| **ML-11** | **High** | Trust Boundary | No kernel-checked binding between JSON AST `(Γ, A, C)` and `proof.lean_decl` (repeats B2); `native_decide` not banned for reflection | Must fix before freeze |
| **ML-12** | **Medium** | Isolation / $\Gamma_{\mathrm{bare}}$ | False claim about atomic expressions in $\Gamma_{\mathrm{bare}}$; syntactic symbol absence trivializes semantic isolation | Must fix before freeze |
| **ML-13** | **Medium** | Status / Countermodels | `"unresolved"` vs `"uninvestigated"` undefined; missing consistency/disproof propagation laws; surrogate finite-model risk; unstable sublist order | Clarify in v1 |
| **ML-14** | **Medium** | Pillars / Treemaps | Legacy `check_atlas.py` literature-fit gate still hard-codes `T1–T4` (conflict with Metric 5); non-tree poset treemap needs canonical parent rule | Clarify in v1 |
| **ML-15** | **Medium** | Foundations / Repo Accuracy | Shallow $\mathcal{P}_{\Sigma,\Gamma}$ vs deep $\mathcal{P}_{\mathcal{G}}$ conflation; misstated `Holds.near` premises; missing `n ≤ |X|` & 0-1 loss on M3.2 | Clarify in v1 |

---

## Detailed Findings

---

### ML-1
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.7 (lines 199–208), §4.2 (lines 250–251); `docs/design/FOUNDATIONS.md` §5.1–5.2 (lines 143–147, 164–168).
- **Precise objection:**  
  `SPEC.md:206` defines sequent denotation relative to a *single fixed* interpretation `I : Interp Σ`:
  $$\llbracket (\Gamma, A \vdash C) \rrbracket_I \;:\equiv\; \forall \rho : \mathrm{Env}\ I\ \Gamma,\ \Big(\bigwedge_{a \in A} \llbracket a \rrbracket_\rho\Big) \to \llbracket C \rrbracket_\rho,$$
  and `SPEC.md:250–251` defines `witnessed` as `∃ ρ : Env I Γ, ⋀ a ∈ A, a.denote ρ`, `refuted-inconsistent` as `∀ ρ, ¬ ⋀ a ∈ A, a.denote ρ`, and `disproved` as `∃ ρ, (⋀ a ∈ A, a.denote ρ) ∧ ¬ C.denote ρ`.  
  This conflates **carrier/structure interpretations `I`** (the choices of `X, Y : Type`, `[PseudoEMetricSpace X]`, etc. matching `Γ.structs`) with **variable assignments `ρ : Env I Γ`** (values of `f : X → Y`, `x : X`), creating an unavoidable dilemma:
  1. If `I` is fixed to one concrete ground model (e.g., `X = ℝ` or `X = Unit`), every accidental property of that carrier becomes a **hidden semantic assumption**, directly violating `FOUNDATIONS.md:72` and `SPEC.md:208` ("Zero silent assumptions").
  2. If `I` is parameterized universally (`∀ I : CtxModels Γ, ...`), then wrapping `witnessed` and `disproved` in the same outer `∀ I` yields the **wrong quantifier polarity** (`∀ I, ∃ ρ` instead of `∃ I, ∃ ρ`).
  3. Furthermore, `Interp Σ` maps base sorts to `Type 0`, so `CtxModels Γ` lives in **`Type 1`** (impredicative quantification `∀ M : CtxModels Γ, ...` and `∃ M : CtxModels Γ, ...` still live in `Prop`, but $\mathfrak{C}_A$ over varying carriers is *not* literally the fibered `Assumptions.Region X Y O Θ U n` claimed in `FOUNDATIONS.md:147`, which fixes `X Y O Θ U n`!).
- **Counterexample or exact proof obligation:**
  - *Fixed concrete `I` counterexample:* Fix `I` with `X = Unit`, `Y = ℝ` (both legitimate `PseudoEMetricSpace`s). Then in `Γ_metric`, `∀ f : X → Y, LipschitzWith 0 f` is **valid in `I`**, and `∃ x₁ x₂ : X, x₁ ≠ x₂` is **`refuted-inconsistent` in `I`**—both false for general metric spaces!
  - *Wrong polarity (`∀ I, ∃ ρ`) counterexample:* Consider the sequent `Continuous f ⊢ ∃ L, LipschitzWith L f` in `Γ_metric`. It is **false** over metric spaces (countermodel `I₀` with `X = Y = ℝ`, `f(x) = x²`), yet `∀ I, ∃ ρ, Continuous f ∧ ¬ ∃ L, LipschitzWith L f` is **FALSE** (fails for `I` with `X = Unit` or `X = Bool`, where every function is Lipschitz!). Similarly, `A = {∃ x₁ x₂ : X, x₁ ≠ x₂}` is satisfiable (`X = Bool`), yet fails `∀ I, ∃ ρ` at `X = Unit`.
  - *Cross-check with actual repo:* `formal/core/Bridge/Transfer.lean:307` (`exampleSetting_mem`) witnesses non-vacuity at one concrete carrier choice `(Bool, Bool, Bool, Unit, Unit, 0)` (`∃ (X Y O Θ U) (n) (s), ...`), NOT universally for all `(X, Y, O, Θ, U, n)`.
- **Proposed correction with mathematical justification:**  
  Introduce an explicit structure family `CtxModels (Γ : CtxSpec) : Type 1` packaging all admissible Lean interpretations `(I : Interp Σ)` together with the declared typeclass/structure instances of `Γ.structs`, and define the four judgments with exact quantifier polarities:
  - **Polymorphic validity (`proved`):** $\forall M : \mathrm{CtxModels}\ \Gamma,\ \forall \rho : \mathrm{Env}\ M\ \Gamma,\ (\forall a \in A, \llbracket a \rrbracket_{M,\rho}) \to \llbracket C \rrbracket_{M,\rho}$.
  - **Polymorphic satisfiability (`witnessed`):** $\exists M : \mathrm{CtxModels}\ \Gamma,\ \exists \rho : \mathrm{Env}\ M\ \Gamma,\ \forall a \in A, \llbracket a \rrbracket_{M,\rho}$.
  - **Polymorphic inconsistency (`refuted-inconsistent`):** $\forall M : \mathrm{CtxModels}\ \Gamma,\ \forall \rho : \mathrm{Env}\ M\ \Gamma,\ \neg(\forall a \in A, \llbracket a \rrbracket_{M,\rho})$.
  - **Polymorphic refutation (`disproved`):** $\exists M : \mathrm{CtxModels}\ \Gamma,\ \exists \rho : \mathrm{Env}\ M\ \Gamma,\ (\forall a \in A, \llbracket a \rrbracket_{M,\rho}) \wedge \neg \llbracket C \rrbracket_{M,\rho}$.
  
  Observe that `(proved)` and `(disproved)` are exact classical negations, and `(witnessed)` and `(refuted-inconsistent)` are exact classical negations. Explicitly distinguish polymorphic validity (over all `M : CtxModels Γ`) from **fibered validity** (for a fixed carrier `M₀`, such as `Assumptions.Region X Y O Θ U n` with fixed `X Y O Θ U n` or fixed `ZMod p`).
- **Recommended disposition:** `Must fix before freeze`

---

### ML-2
- **Severity:** `Critical`
- **Source location:** `docs/design/FOUNDATIONS.md` §5.2 (lines 160–169); `docs/design/SPEC.md` §4.1 (line 237), §4.2 (line 250), §5.1 (line 281).
- **Precise objection:**  
  `proved-nonvacuous` is defined solely by requiring $(\Gamma, A)$ to be `witnessed` (`∃ M ρ, ⋀ a ∈ A, ⟦a⟧`). Because `Form` contains `imp` and `all` (`SPEC.md:136, 138`) and Tier-1 deduction includes `rule_imp_intro` (`SPEC.md:237`), any inconsistent premise set $A$ can be discharged into the conclusion $C$, creating an inner implication whose antecedent is unsatisfiable under the remaining premises while the outer premise set becomes `∅` (trivially `witnessed`). Thus the non-vacuity filter is **completely bypassed** by the deduction engine itself.
- **Counterexample or exact proof obligation:**
  1. *Automated laundering via `rule_imp_intro`:* Take *any* `proved-vacuous` sequent $(\Gamma, \{a_1, \dots, a_m\} \vdash C)$ where $\{a_1, \dots, a_m\}$ is `refuted-inconsistent` (e.g., `Γ = [x : ℝ]`, $A = \{x < 0, 0 < x\}$, $C = (0 = 1)$). Apply `rule_imp_intro` $m$ times to obtain $(\Gamma, \emptyset \vdash a_1 \to \dots \to a_m \to C)$. Since `Γ` is nonempty, $(\Gamma, \emptyset)$ is `witnessed`. Under `FOUNDATIONS.md §5.2` and `SPEC.md:281`, this sequent is tagged **`proved-nonvacuous`**, even though it asserts `0 = 1` vacuously!
  2. *Vacuous sub-implication under a consistent premise:* Take `Γ = [f : ℝ → ℝ]`, $A = \{\mathrm{LipschitzWith}\ 0\ f\}$ (`witnessed` by constant functions), and $C = (\forall x\ y : \mathbb{R},\ f(x) \neq f(y) \to 0 = 1)$. Both `A` is `witnessed` and `A ⊢ C` is provable, yet the antecedent $f(x) \neq f(y)$ is unsatisfiable under $A$.
  3. *Empty-region encoding:* In `Assumptions.Basic`, `Holds R G` is `∀ s, s ∈ R → G s`. When encoded as a single formula `C` under `A = ∅`, `∅ ⊢ Holds ∅ False` has `witnessed` outer premises `∅` yet is wholly vacuous.
- **Proposed correction with mathematical justification:**  
  Replace flat premise-only non-vacuity with **unpacked (hereditary) non-vacuity**:
  1. Define the **outer-horn unpacking** $\mathrm{unpack}(\Gamma, A, C)$ recursively:
     - $\mathrm{unpack}(\Gamma, A, \forall x : \tau, \psi) = \mathrm{unpack}(\Gamma \mathbin{++} [x:\tau], A, \psi)$;
     - $\mathrm{unpack}(\Gamma, A, P \to Q)$: **if** $Q \neq \bot$ (and $Q$ is not a syntactic negation), unpack to $\mathrm{unpack}(\Gamma, A \cup \{P\}, Q)$; **if** $Q = \bot$ (i.e., a genuine negative/impossibility statement $\neg P$), stop unpacking so genuine refutation theorems $A \vdash \neg P$ remain non-vacuous!
     - $\mathrm{unpack}(\Gamma, A, \psi_1 \wedge \psi_2)$: require non-vacuity of *both* branches $(\Gamma, A, \psi_1)$ and $(\Gamma, A, \psi_2)$.
  2. Require **`proved-nonvacuous`** to have a Lean witness for EVERY unpacked branch $(\Gamma^*, A^*)$ (in particular witnessing that every positive implication antecedent $P$ in $C$ is jointly satisfiable with $A$ and that every outer universal quantifier domain $\tau$ is nonempty!).
  3. Add a distinct status **`proved-antecedent-vacuous`** for sequents where $(\Gamma, A)$ is `witnessed` but an unpacked antecedent $(\Gamma^*, A^*)$ is `refuted-inconsistent` (recording that the honest non-vacuous theorem is $(\Gamma, A \vdash \neg P)$ rather than $(\Gamma, A \vdash P \to Q)$), and **forbid `rule_imp_intro` from promoting a `proved-vacuous` sequent to `proved-nonvacuous`**.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-3
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.1 (lines 34–62), §2.2 (lines 74–80), §2.4 (lines 107–142), §2.6 (lines 178–195); `docs/design/FOUNDATIONS.md` §4.2–4.3 (lines 112, 120, 132).
- **Precise objection:**  
  1. `Sig` (`SPEC.md:51–62`) enforces `Nodup` on its five lists, but enforces **zero `Ty.Valid` invariants** on `ops` (`argTys`, `retTy`), `preds` (`argTys`), `quantTys`, or `eqTys`.
  2. `TyDecl` (`SPEC.md:34–36`, with `arity : Nat`) is declared and then **never used** in `Sig` or `Ty`.
  3. `SPEC.md:182–186` states `enumTerm_mem_iff` and `enumForm_mem_iff` in terms of `t.Valid Σ` and `φ.Valid Σ`, which are **never defined anywhere in the spec** (and `FOUNDATIONS.md:132` omits `WF` entirely from Claim 1).
  4. Because `Term` (`SPEC.md:107–120`) does not constrain `Γ`, `τ`, or the hidden types in `app`/`fst`/`snd` to `Ty.Valid Σ`, naive implementations of `enumTerm` and `enumForm` fail soundness, completeness, or semantic denotation totality.
- **Counterexample or exact proof obligation:**
  - *Invalid `Sig` breaking `Interp`:* Construct `Σ` with `baseSorts = ["X"]`, `ops = [{id := "c", argTys := [], retTy := .base "Ghost", cost := 1, cost_pos := by omega}]`, `quantTys = [.base "Ghost"]`, `eqTys = [.base "Ghost"]`. This `Σ` satisfies every field of `Sig` (`SPEC.md:51–62`). Yet `Interp Σ` (`SPEC.md:199–202`) only provides `tyVal b` for `b ∈ Σ.baseSorts`, so `Ty.denote (.base "Ghost")` cannot be typed without a junk fallback (e.g., `PUnit`/`PEmpty`), breaking semantic soundness! Moreover, `Form.all (.base "Ghost") hτ body` injects an invalid type into `Γ`.
  - *`enumTerm_mem_iff` soundness failure on `var`/`lam`/`pair`:* Let `Γ = [.base "Ghost"]`, `τ = .base "Ghost"`, `k = 1`. If `enumTerm` emits `Term.var 0` whenever `Γ.get i = τ` without checking `τ.Valid Σ`, then `var 0 ∈ enumTerm Σ Γ τ 1` while `¬ (var 0).Valid Σ` (breaking `→`). Conversely, if `(var 0).Valid Σ` does not check `τ.Valid Σ`, then `var 0` is undenotable (breaking Claim 1).
  - *`enumTerm_mem_iff` completeness failure on `app`/`fst`/`snd`:* Let `Σ.baseSorts = ["X"]`, `Γ = [.arrow (.base "Ghost") (.base "X"), .base "Ghost"]`, `f = var 0`, `x = var 1`. Then `t = Term.app f x : Term Σ Γ (.base "X")` has valid return type `.base "X"` and `size t = 4`, yet its hidden argument type `a = .base "Ghost"` is NOT in `enumTy Σ 4` (which only produces `Ty.Valid Σ` types). The same failure occurs for `fst (b := .base "Ghost") p` and `snd (a := .base "Ghost") p`.
- **Proposed correction with mathematical justification:**  
  1. Remove unused `TyDecl` (or commit to arity-indexed `Ty` in $\mathcal{G}_0$).
  2. Define `Ty.Valid (baseSorts : List String) : Ty → Prop` (decidable) and enforce validity directly in `Sig`:
     - `ops_valid : ∀ d ∈ ops, (∀ τ ∈ d.argTys, τ.Valid baseSorts) ∧ d.retTy.Valid baseSorts`
     - `preds_valid : ∀ d ∈ preds, ∀ τ ∈ d.argTys, τ.Valid baseSorts`
     - `quant_valid : ∀ τ ∈ quantTys, τ.Valid baseSorts`
     - `eq_valid : ∀ τ ∈ eqTys, τ.Valid baseSorts`
  3. Better yet, **make validity intrinsic by construction**: define `abbrev WTy (Σ : Sig) := { τ : Ty // τ.Valid Σ.baseSorts }` (or parameterize `Ty` by `Fin Σ.baseSorts.length`!), and index `Ctx := List (WTy Σ)`, `Term Σ : Ctx → WTy Σ → Type`, `Form Σ : Ctx → Type`. Then every `Ty`, `Ctx`, `Term`, and `Form` is valid by construction (`Valid` disappears completely!), `enumTy`/`enumTerm`/`enumForm` satisfy unconditional `x ∈ enum* k ↔ x.size ≤ k`, and `Ty.denote` / `Term.denote` / `Form.denote` are 100% total with zero junk fallbacks!
- **Recommended disposition:** `Must fix before freeze`

---

### ML-4
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.4–2.6 (lines 122, 144–173, 178–195).
- **Precise objection:**  
  Three concrete technical/logical failures in the enumeration specification:
  1. **Unresolved "OR" with an infinite-branching bug in Option B:** `SPEC.md:150` leaves $\mathcal{G}_0$'s core AST undecided between Option A (charging `tySize` on hidden types) and Option B ("restrict `Term` in $\mathcal{G}_0$ to explicit finite-type-pool `a ∈ Σ.appTys`"). Option B **forgets `fst` and `snd`**, whose hidden types `b` (`fst : Term Σ Γ (.prod a b) → Term Σ Γ a`) and `a` (`snd : Term Σ Γ (.prod a b) → Term Σ Γ b`) remain completely unconstrained!
  2. **`Nodup` failure under cumulative enumeration:** `SPEC.md:178–192` specifies cumulative enumerators (`size ≤ k`), and omits `enumTy_nodup`, `enumTerm_nodup`, `enumTerm_mono`, and `enumTermList_*` (all inductively required for `enumForm_nodup`). Any implementation of cumulative `enumTerm`/`enumForm` that enumerates binary constructors (`pair`, `app`, `eq`, `and`, `or`, `imp`, `iff`, multi-arg `op`/`pred`) by iterating over budget splits `k₁ + k₂ = k - 1` using cumulative recursive calls produces massive duplicates, violating `Nodup`.
  3. **Invalid non-mutual `TermList` claim:** `SPEC.md:122` claims `TermList Σ Γ ts` avoids `mutual` blocks (required by B5) "by defining `Term` cleanly via indexed constructors or explicit curried/fixed-arity `op0`/`op1`/`op2`/`op3` constructors". A separate `TermList` referencing `Term` *is* mutually recursive unless encoded via a concrete non-mutual pattern (fixed-arity `op0..op3`, a single `Bool`-indexed family, or a nested `HList (Term Σ Γ)`—the latter requiring careful well-founded termination proofs in Lean).
- **Counterexample or exact proof obligation:**
  - *Infinite branching under Option B (`SPEC.md:150`):* Fix `Σ` with `baseSorts = ["X"]`, `Γ = []`, `τ = .base "X"`, `k = 5`. Under Option B (which only constrains `app` via `Σ.appTys` and omits `tySize` from `size`), `fst (b := b) (p : Term Σ Γ (.prod (.base "X") b))` has infinitely many valid `b` (`X`, `X → X`, `X × X`, `(X → X) → X`, …), so `enumTerm Σ Γ (.base "X") 5` cannot even finitely enumerate candidate types `b`! (And even if `Γ = []`, `lam` inhabits `X → X`, `X → X → X`, etc., so if `x : X ∈ Γ`, `pair x (lam ...)` yields infinitely many well-typed `p` of bounded size!)
  - *`Nodup` violation under naive cumulative splitting:* In `enumForm Σ Γ 5`, splitting `and` over `k₁ ∈ [1..3], k₂ = 4 - k₁` with cumulative `enumForm Σ Γ k₁ × enumForm Σ Γ k₂` emits `and top top` (size 3) in `(1, 3)`, `(2, 2)`, and `(3, 1)`—three duplicates!
  - *Exact proof obligation (also needed for `DecidableEq`):* Because `Term.var i : Term Σ Γ (Γ.get i)` and `Term.op d hd args : Term Σ Γ d.retTy` have non-variable type indices, `deriving DecidableEq` will fail in Lean 4; an explicit `DecidableEq` (or `var (i : Fin Γ.length) (h : Γ.get i = τ)`) and all inductive `mem_iff`/`nodup`/`mono` lemmas for `Ty`, `Term`, `TermList`, `Form` must be specified.
- **Proposed correction with mathematical justification:**  
  1. **Resolve the "OR" before freezing:** Either (i) commit to **Option A** with `WTy Σ` and explicit `tySize` charged in `app` (`tySize a`), `fst` (`tySize b`), and `snd` (`tySize a`), noting explicitly the β/η-redex growth tradeoff; OR (ii) for $\mathcal{G}_0$, commit to a **first-order multi-sorted + explicit combinator (`eval`/`comp`) grammar** (no `lam`/`app`/`fst`/`snd` in $\mathcal{G}_0$, adding STLC in $\mathcal{G}_1$ via Option A), which completely eliminates β-redex explosion in Milestone 1 while keeping higher-order functions like `f : X → Y` as base/arrow sorts manipulated via explicit `eval`/`comp` ops! (If keeping `fst`/`snd` under Option B, also require `b ∈ Σ.prodTys` / `a ∈ Σ.prodTys`.)
  2. **Commit to a concrete non-mutual encoding for `op`/`pred` arguments** (e.g., `op0`/`op1`/`op2`/`op3` in $\mathcal{G}_0$, or `Bool`-indexed `TermOrList`).
  3. **Mandate exact-size enumeration:** Define `enumTyExact Σ n`, `enumTermExact Σ Γ τ n`, `enumTermListExact Σ Γ τs n`, `enumFormExact Σ Γ n` returning elements of **exact** size `n` (note `enumTermListExact Σ Γ [] 0 = [.nil]` and `[]` for `n > 0`; for `op d hd args`, `d.cost ≥ 1` ensures `n - d.cost < n` so recursion on `n` is strictly decreasing!). Prove `mem_iff (size = n)` and `Nodup` (trivial by disjointness of `k₁` splits!), then define cumulative enumerators via:
     $$\mathrm{enumForm}\ \Sigma\ \Gamma\ k := (\mathrm{List.range}\ (k + 1)).\mathrm{flatMap}\ (\mathrm{enumFormExact}\ \Sigma\ \Gamma).$$
     This gives `enumForm_mem_iff`, `enumForm_nodup`, and **prefix-preserving** `enumForm_mono` in a few lines!
- **Recommended disposition:** `Must fix before freeze`

---

### ML-5
- **Severity:** `Critical`
- **Source location:** `docs/design/FOUNDATIONS.md` §5.1 (lines 149–158); `docs/design/SPEC.md` §3.1 (lines 216–219), §5.1 (line 276).
- **Precise objection:**  
  Every major order-theoretic claim in `FOUNDATIONS.md:150–157` fails as stated:
  1. **Raw $\preceq_{\mathcal{R}}$ is NOT a preorder:** Defining $A \preceq_{\mathcal{R}} B \iff \forall b \in B,\ (\Gamma, A, b) \in \mathcal{R}_{\text{ver}}$ fails both **reflexivity** and **transitivity** for any concrete finite registry $\mathcal{R}_{\text{ver}}$ that is not explicitly closed under `id`, `weaken`, and `cut` over all $2^{|\mathcal{P}_k|}$ subsets $A$.
  2. **Meet $[A] \sqcap [B] = [A \cup B]$ is NOT well-defined and NOT a lower bound** on raw $\preceq_{\mathcal{R}}$: showing $A \cup B \preceq_{\mathcal{R}} A$ requires `id + weaken`, and showing congruence ($A \equiv A', B \equiv B' \implies A \cup B \equiv A' \cup B'$) requires both `weaken` and `cut`.
  3. **Join claims are mathematically false in three ways:**
     - `[A ∨ B]` is **not even in $\mathcal{P}_k$** in general (if $\mathrm{size}(a) = \mathrm{size}(b) = k$, then $\mathrm{size}(a \vee b) = 1 + 2k > k$; and for multi-element sets $A, B$, $(\bigwedge A) \vee (\bigwedge B)$ blows past $k$).
     - Even when $a \vee b \in \mathcal{P}_k$, $[\{a\}] \sqcup_{\mathcal{R}} [\{b\}]$ need **not** equal $[\{a \vee b\}]$ unless `or_intro` and `or_elim` are completely proved in $\mathcal{R}$; and semantically $\mathfrak{C}_{[A] \sqcup [B]}$ is only the **$\mathcal{P}_k$-definable hull** of $\mathfrak{C}_A \cup \mathfrak{C}_B$, strictly larger than $\mathfrak{C}_A \cup \mathfrak{C}_B$ in general.
     - As new proofs enter ($\mathcal{R} \subseteq \mathcal{R}'$), the equivalence relation $\equiv_{\mathcal{R}} \subseteq \equiv_{\mathcal{R}'}$ **coarsens** (merges classes), it does **not** "refine"! Worse, the quotient map $\pi : \mathcal{L}_{\mathcal{R}} \twoheadrightarrow \mathcal{L}_{\mathcal{R}'}$ is only a meet-semilattice homomorphism—it **does NOT preserve joins**, and joins move *downward* (become stronger).
  4. **Cardinality truncation $|A| \le m$ (`SPEC.md §3.1`) destroys both meets and joins:** In the poset restricted to $|A| \le m$, neither $[A] \sqcap [B]$ nor $[A] \sqcup [B]$ need exist!
- **Counterexample or exact proof obligation:**
  - *Reflexivity/transitivity failure:* Let $\mathcal{R}_{\text{ver}} = \{(\Gamma, \{a\}, b), (\Gamma, \{b\}, c)\}$. Then $\{a\} \not\preceq_{\mathcal{R}} \{a\}$ (fails reflexivity), $\{a, b\} \not\preceq_{\mathcal{R}} \{a\}$ (fails lower-bound property of meet), and $\{a\} \preceq_{\mathcal{R}} \{b\} \preceq_{\mathcal{R}} \{c\}$ yet $\{a\} \not\preceq_{\mathcal{R}} \{c\}$ (fails transitivity).
  - *Join non-preservation under $\mathcal{R} \subseteq \mathcal{R}'$:* Let $\mathcal{P}_k = \{a, b, c\}$. For $\mathcal{R} = \emptyset$, $\mathrm{Cl}_{\mathcal{R}}(\{a\}) = \{a\}$ and $\mathrm{Cl}_{\mathcal{R}}(\{b\}) = \{b\}$, so $[\{a\}] \sqcup_{\mathcal{R}} [\{b\}] = \mathrm{Cl}_{\mathcal{R}}(\{a\}) \cap \mathrm{Cl}_{\mathcal{R}}(\{b\}) = \emptyset = \top_{\mathcal{R}}$. Now set $\mathcal{R}' = \{(\{a\}, c), (\{b\}, c)\}$. Then $\mathrm{Cl}_{\mathcal{R}'}(\{a\}) = \{a, c\}$ and $\mathrm{Cl}_{\mathcal{R}'}(\{b\}) = \{b, c\}$, so $[\{a\}] \sqcup_{\mathcal{R}'} [\{b\}] = \{c\} \neq \top_{\mathcal{R}'}$. Thus $\pi([\{a\}] \sqcup_{\mathcal{R}} [\{b\}]) = \top_{\mathcal{R}'} \neq \{c\} = \pi([\{a\}]) \sqcup_{\mathcal{R}'} \pi([\{b\}])$.
  - *Non-existence of join in $|A| \le m$ poset:* Take $m = 1$, $\mathcal{P}_k = \{a, b, c, d\}$, $\mathcal{R} = \{(\{a\}, c), (\{a\}, d), (\{b\}, c), (\{b\}, d)\}$. The upper bounds of $\{a\}$ and $\{b\}$ of size $\le 1$ are $\emptyset, \{c\}, \{d\}$. Both $\{c\}$ and $\{d\}$ are minimal upper bounds and incomparable (their meet $\{c, d\}$ has size $2 > m = 1$), so **no join exists**!
- **Proposed correction with mathematical justification:**  
  1. Define the **Horn/implication closure operator** $\mathrm{Cl}_{\mathcal{R}} : \wp(\mathcal{P}_k(\Sigma, \Gamma)) \to \wp(\mathcal{P}_k(\Sigma, \Gamma))$ as the least fixed point containing $A$ and closed under every $(\Gamma, P, c) \in \mathcal{R}_{\text{ver}}$ with $P \subseteq X \implies c \in X$ (computable in polynomial time via standard Horn forward-chaining, never enumerating $2^{|\mathcal{P}_k|}$ subsets!).
  2. Define $A \preceq_{\mathcal{R}}^* B \iff B \subseteq \mathrm{Cl}_{\mathcal{R}}(A) \iff \mathrm{Cl}_{\mathcal{R}}(B) \subseteq \mathrm{Cl}_{\mathcal{R}}(A)$. Because $\mathrm{Cl}_{\mathcal{R}}$ is a **Moore closure operator** on a finite set, the quotient $\mathcal{L}_{\mathcal{R}}(\Gamma, k) \cong (\{\mathrm{Cl}_{\mathcal{R}}(A) \mid A \subseteq \mathcal{P}_k\}, \supseteq)$ is **provably a finite complete lattice** with:
     - $\top = \mathrm{Cl}_{\mathcal{R}}(\emptyset)$, $\bot = \mathcal{P}_k(\Sigma, \Gamma)$,
     - Meet: $[A] \sqcap_{\mathcal{R}} [B] = \mathrm{Cl}_{\mathcal{R}}(A \cup B)$ (soundly corresponding to $\mathfrak{C}_A \cap \mathfrak{C}_B$),
     - Join: $[A] \sqcup_{\mathcal{R}} [B] = \mathrm{Cl}_{\mathcal{R}}(A) \cap \mathrm{Cl}_{\mathcal{R}}(B)$ (the set of all common $\mathcal{R}$-consequences of $A$ and $B$ in $\mathcal{P}_k$; semantically $\mathfrak{C}_{[A] \sqcup [B]} \supseteq \mathfrak{C}_A \cup \mathfrak{C}_B$).
  3. State accurately that as $\mathcal{R} \subseteq \mathcal{R}'$ grows, $\equiv_{\mathcal{R}}$ **coarsens** ($\mathcal{L}_{\mathcal{R}} \twoheadrightarrow \mathcal{L}_{\mathcal{R}'}$ is a meet-semilattice surjection that strengthens joins: $\mathrm{Cl}_{\mathcal{R}}(A) \cap \mathrm{Cl}_{\mathcal{R}}(B) \subseteq \mathrm{Cl}_{\mathcal{R}'}(A) \cap \mathrm{Cl}_{\mathcal{R}'}(B)$), and note explicitly that the cardinality-bounded slice $\{[A] \mid |A| \le m\}$ is a **finite poset**, NOT a lattice.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-6
- **Severity:** `Critical`
- **Source location:** `docs/design/AUDIT.md` §4 Bug B1 (line 135); `docs/design/ROADMAP.md` M0.1 & M2.1 (lines 16, 47); `docs/design/FOUNDATIONS.md` §5.1 (line 158). Cross-checked against `formal/core/Assumptions/Generated/PredEdges/MeasureTheory.lean:281–315` and `atlas/assumptions/population/generated/measure-predicate-measure-theory.toml:355–356, 403–404`.
- **Precise objection:**  
  `AUDIT.md` (B1) and `ROADMAP.md` (M0.1) correctly caught that `check_atlas.py:387–388` ignores `imp.get("condition")` on 229 conditional generated `PredEdges`, **but missed a second, equally lethal soundness bug in the actual repo**: *unconditional* generated `PredEdges` (having **no `condition` field at all** in TOML!) silently require **strictly stronger ambient typeclass/structural contexts** AND sometimes **transform predicate parameters**!  
  Thus, merely filtering `condition != []` in M0.1 still leaves `check_atlas.py`'s `closure()` unsound, and reusing `Enumerate.lean` edges in M2.1 without capturing full context/typeclass deltas directly violates `FOUNDATIONS.md:72` ("Structures are never silently injected").
- **Counterexample or exact proof obligation:**  
  Directly verified in the live repository:
  1. `atlas/assumptions/population/generated/measure-predicate-measure-theory.toml:403–404` declares **unconditional** `implies` edges (no `condition` key!) from `SatMeasureIsAddHaarMeasure` to `SatIsUnifLocDoublingMeasure` and `SatMeasureHasTemperateGrowth`. Yet the Lean theorems (`formal/core/Assumptions/Generated/PredEdges/MeasureTheory.lean:305–314`) require `[NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]`! On a general locally compact topological group (e.g., $\mathbb{Z}$ or the circle $S^1$ or an infinite-dimensional group), `IsAddHaarMeasure` holds while `NormedSpace ℝ E` and `FiniteDimensional ℝ E` do not even exist!
  2. `measure-predicate-measure-theory.toml:355` unconditionally links `SatMeasureInnerRegular` $\to$ `SatMeasureInnerRegularWRT`, whose Lean proof (`PredEdges/MeasureTheory.lean:281–284`) adds `[R1Space α] [OpensMeasurableSpace α]`.
  3. `PredEdges/MeasureTheory.lean:287–290` (`satMeasureIsEverywherePos`) proves `SatMeasureIsEverywherePos (μ.everywherePosSubset s) μ` — changing the set argument from `s` to `μ.everywherePosSubset s`, NOT proving a property of the same parameter!
- **Proposed correction with mathematical justification:**  
  1. Expand **B1 / M0.1** to audit *all* generated `PredEdges`/`HomEdges` for **extra typeclass/structure binders** (comparing the edge theorem's context binders against the source primitive's context binders) and **argument-term mismatches**. Any edge introducing extra typeclass constraints or shifting arguments MUST be excluded from unconditional `closure()` (or annotated with explicit `req_structs` / `arg_map`).
  2. In **M2.1** (`Enumerate.lean` $\to$ Signature Extractor), every extracted implication/composition rule MUST carry its exact **required structural context $\Delta_{\text{edge}}$** (all typeclass instances) and explicit **bound/shared parameter variables**. In the hypergraph for context $\Gamma$, a hyperedge $(A \cup S) \xrightarrow{\Delta_{\text{edge}}} b$ may fire ONLY when $\Delta_{\text{edge}} \subseteq \Gamma.\text{structs}$, all propositional side conditions $S$ are present, and all parameter variables unify!
- **Recommended disposition:** `Must fix before freeze`

---

### ML-7
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md` §2.4 (lines 126–142), §2.7 (lines 199–208), §4.1 (line 237); `docs/design/FOUNDATIONS.md` §5.2 (lines 160–168). Cross-checked against `formal/core/Assumptions/Basic.lean:85`, `formal/core/Bridge/Transfer.lean:71–74`, `formal/core/Theory/Regions/Identifiability.lean:100`, `atlas/assumptions/architecture/architecture-is.md:12`.
- **Precise objection:**  
  In Lean 4, base types (`Type 0`) may be empty (`Empty`), and this repository explicitly encounters empty carrier types (`Θ = Empty` in `architecture-is.md:12`; `by_cases hX : Nonempty X` in `Bridge/Transfer.lean:71–74`; explicit `[Nonempty Y]` in `Basic.lean:85` and `[Nonempty X]` in `Identifiability.lean:100`). Neither `FOUNDATIONS.md` nor `SPEC.md` specifies whether `CtxModels Γ` permits empty sorts or how quantifier and context rules behave when a sort is empty. Without explicit free-logic / possibly-empty-domain rules, standard first-order rules and context transformations become **unsound**.
- **Counterexample or exact proof obligation:**
  1. *Classical quantifier laws fail on empty `τ`:* When `τ.denote M = Empty`:
     - `(∀ x : τ, P x) ⊢ (∃ x : τ, P x)` is **FALSE** (`True → False`).
     - Vacuous quantifier elimination `(∀ x : τ, Q) ↔ Q` (for `x ∉ FV(Q)`) is **FALSE** at `Q = False` (`True ↔ False`).
     - Prenex conversion `(∀ x : τ, P x) → Q ⊢ ∃ x : τ, (P x → Q)` is **FALSE** at `Q = True` (`(True → True) → False`).
  2. *Context strengthening (dropping unused variables from `Γ`) is UNSOUND:* In `Γ' = [x : X, y : Y]`, the sequent `(Γ', ∅ ⊢ ∃ z : X, z = z)` is **valid** (witness `z := x`). Dropping the unused variable `x : X` produces `([y : Y], ∅ ⊢ ∃ z : X, z = z)`, which is **FALSE** at `X = Empty, Y = Unit`!
  3. *Quantifier-to-context shift changes `witnessed` vs `refuted-inconsistent`:* For fixed `X = Empty`, `([], ∅)` has `Env = Unit` (`witnessed`), whereas `([x : X], ∅)` has `Env = Empty` (`refuted-inconsistent`).
- **Proposed correction with mathematical justification:**  
  Explicitly codify **many-sorted logic with possibly-empty domains** in `FOUNDATIONS.md §3.1` and `SPEC.md §2.3, §2.7, §4.1`:
  1. Base sorts in `CtxModels Γ` are allowed to be empty *unless* `Nonempty X` is explicitly declared in `Γ.structs` (preserving the strict-explicitness invariant!).
  2. State explicitly that natural-deduction quantifier rules (`∀`-elim with a well-typed term `t : Term Σ Γ τ`, `∃`-intro with a well-typed term `t`, `∀`-intro, `∃`-elim) ARE sound over possibly-empty domains, whereas `(∀ → ∃)`, vacuous `∀`-elimination, prenex pulling across `→`, and **context strengthening** (removing an unused variable of type `τ` from `Γ`) require an explicit `Nonempty τ` witness/assumption.
  3. Clarify that `Form.denote` uses Lean's classical `Prop` (since `Classical.choice` is allowed), so `∃` is classical existence (non-constructive) unless explicitly paired with a computable/witnessed term.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-8
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §3.3 (line 95), §4.3 (lines 126–136); `docs/design/SPEC.md` §4.1 (lines 233–247); `docs/design/ROADMAP.md` M2.4 (line 50).
- **Precise objection:**  
  Claim 4 (ideal proof-search completeness $\mathcal{T}_\infty = \bigcup_{n \ge 0} \mathcal{T}_n$) has three severe gaps between `FOUNDATIONS.md` and `SPEC.md`:
  1. **Underspecified / incomplete calculus $\mathcal{D}$:** `SPEC.md:237` lists only 9 Tier-1 rules—omitting `top_intro`, `bot_elim`, `not_intro`/`not_elim`, `or_intro`, `iff_intro`/`iff_elim`, `forall_intro`, `exists_intro`/`exists_elim`, classical rules (`by_contra`/`dne`/`em`), equality rules (`eq_refl`/`eq_symm`/`eq_trans`/`eq_congr`), and STLC/product rules (`β`/`η`/`fst_pair`/`snd_pair`). Worse, `SPEC.md §2` never specifies **capture-avoiding de Bruijn weakening (`rename`) and substitution (`subst0`)** or the **substitution soundness lemma** (`denote_subst0`), without which `rule_forall_inst` cannot even be stated or proved sound!
  2. **Fixed-budget closure violates Claim 4:** `SPEC.md:246` defines $\mathcal{T}_{n+1} = \mathcal{T}_n \cup \mathrm{ApplyRules}(\mathcal{T}_n, \text{budget})$. If `budget` is a fixed bound $k$ on formula/term size, **cut-elimination fails** in the presence of non-logical axioms ($\mathcal{T}_0$ and Tier-2 rules) and quantifier instantiation requires arbitrarily large witness terms! Even iterating `rule_lipschitz_comp` (`SPEC.md:239`, `ROADMAP.md:34`) to depth $L$ grows `Form.size` linearly in $L$, immediately exiting any fixed $\mathcal{P}_k$. Thus fixed-budget closure is **not** complete even for derivability of size-$\le k$ sequents in $\mathcal{D}$!
  3. **Blurring three distinct theorem spaces:** `FOUNDATIONS.md:95` defines $\mathcal{T}_{\Sigma, \Gamma}$ as full Lean provability ($\vdash_{\mathrm{Lean}}$), whereas `FOUNDATIONS.md:135` writes $\mathcal{T}_\infty = \bigcup_{n \ge 0} \mathcal{T}_n$ for derivability in an explicit calculus $\mathcal{D}$. Moreover, because $\mathcal{G}_0$ contains higher-order functions (`arrow`/`lam`/`app`) under standard Lean semantics (not Henkin semantics), semantic validity $\mathcal{T}^{\mathrm{sem}}_{\Sigma, \Gamma}$ is **not even recursively enumerable** ($\Pi^1_1$-hard).
- **Counterexample or exact proof obligation:**
  - *Fixed-budget incompleteness counterexample:* Take `Σ` with `0 : Nat`, `S : Nat → Nat`, predicate `P : Nat → Prop`, seed axioms `P(0)` and `∀ x, P(x) → P(S x)` and `P(S^m 0) → Q` (where `Q` has size 1, `m > k`). The sequent `∅ ⊢ Q` has size $1 \le k$ and is derivable in $\mathcal{D}$ via $m$ cuts/instantiations, yet **never appears** in $\bigcup_{n \ge 0} \mathcal{T}_n$ under any fixed intermediate formula/term size budget $k < m$!
  - *Exact proof obligation:* State and prove `rename`, `subst`, `Term.denote_subst`, `Form.denote_subst`, and `Derivable.sound` for every rule in $\mathcal{D}$; specify an explicit dovetailing schedule $(n, k(n))$ with $k(n) \to \infty$ (growing both derivation depth and intermediate term/cut-formula size).
- **Proposed correction with mathematical justification:**  
  1. Explicitly separate the **four nested spaces** in `FOUNDATIONS.md §3.3 & §4.3`:
     $$\mathcal{R}_{\text{ver}} \;\subseteq\; \mathcal{T}_\infty(\mathcal{D}) \;\subsetneq\; \mathcal{T}_{\Sigma,\Gamma}^{\mathrm{Lean}} \;\subsetneq\; \mathcal{T}_{\Sigma,\Gamma}^{\mathrm{sem}},$$
     explaining clearly that Claim 4 (r.e. completeness via fair dovetailing) holds *only* for $\mathcal{T}_\infty(\mathcal{D})$ with a growing intermediate budget $k(n) \to \infty$, that $\mathcal{T}_{\Sigma,\Gamma}^{\mathrm{Lean}}$ is r.e. only for full Lean proof search (not a fixed finite set of Tier-1/2 rules), and that $\mathcal{T}_{\Sigma,\Gamma}^{\mathrm{sem}}$ is non-r.e. in standard higher-order semantics.
  2. Completely specify the Tier-1 calculus $\mathcal{D}$ (including classical vs. intuitionistic choice, equality, β/η/proj if STLC is included, and de Bruijn `rename`/`subst` + `denote_subst` obligations) in `SPEC.md §4.1`.
  3. Distinguish **bounded fixed-budget closure** $\mathcal{T}_n^{(k)}$ (what Milestone 1–2 actually executes) from **dovetailing ideal closure** $\mathcal{T}_\infty(\mathcal{D}) = \bigcup_{n \ge 0} \mathcal{T}_n^{(k(n))}$ with $k(n) \to \infty$.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-9
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md` §5.1 (line 284); `docs/design/ROADMAP.md` Progress Metrics (line 91).
- **Precise objection:**  
  `SPEC.md:284` defines `is_minimal_premises` as `"true iff no strict subset of premise_ids currently proves conclusion_id in R_ver"`. This has three serious logical flaws:
  1. **Non-monotonicity / instability:** As $\mathcal{R}_{\text{ver}}$ grows, `is_minimal_premises` flips from `true` to `false` whenever a proof from a strict subset $A' \subsetneq A$ is discovered. Calling a defeasible, registry-relative flag `is_minimal_premises` misrepresents an absence of a proof as a mathematical minimality result (and makes `ROADMAP.md:91` Progress Metric 3 gameable/non-monotone).
  2. **Conflation of syntactic subset-minimality with weakest-assumption maximality:** A singleton $\{p_1\}$ has no non-empty strict subset, so $\{p_1\} \vdash C$ always gets `is_minimal_premises = true` (when $\emptyset \not\vdash C$), even if a strictly weaker assumption $\{p_2\}$ ($p_1 \prec_{\mathcal{R}}^* p_2$) already proves $C$!
  3. **Inconsistency with Horn closure:** Checking raw $\mathcal{R}_{\text{ver}}$ instead of $\vdash_{\mathcal{R}}^{\mathrm{Horn}}$ can mark $\{p_1, p_2\} \vdash C$ minimal even when $\{p_1\} \vdash p_2$ and $\{p_1, p_2\} \vdash C$ are both already in $\mathcal{R}_{\text{ver}}$.
- **Counterexample or exact proof obligation:**  
  Let $p_1 = \mathrm{LipschitzWith}\ L\ f$, $p_2 = \mathrm{Continuous}\ f$, $C = \mathrm{Measurable}\ f$, with $\{p_1\} \vdash p_2$, $\{p_2\} \vdash C$, and $\{p_1\} \vdash C$ all proved in $\mathcal{R}_{\text{ver}}$, and $\emptyset \not\vdash C$.
  - On $(\{p_1\}, C)$, the only strict subset of $\{p_1\}$ is $\emptyset$, which does not prove $C$. Thus `is_minimal_premises = true` for `LipschitzWith L f ⊢ Measurable f`, even though it is strictly *less general* than `Continuous f ⊢ Measurable f`!
  - Exact proof obligation for **permanent, certified subset-minimality** of $(A, C)$: (i) $(\Gamma, A \vdash C)$ is proved, AND (ii) for **every** $a \in A$, $(\Gamma, A \setminus \{a\} \vdash C)$ is formally **`disproved`** (witnessed by a kernel-checked countermodel $(M_a, \rho_a) \models (A \setminus \{a\}) \wedge \neg C$).
- **Proposed correction with mathematical justification:**  
  Replace the single boolean `is_minimal_premises` with three unambiguous fields:
  1. `currently_subset_minimal_in_R : bool` (explicitly defeasible; evaluated under Horn closure $\vdash_{\mathcal{R}}^{\mathrm{Horn}}$);
  2. `currently_weakest_class_in_R : bool` (true iff $[A]$ is a **maximal** element in the finite lattice $\mathcal{L}_{\mathcal{R}}(\Gamma, k)$ among equivalence classes entailing $C$—catching the `Lipschitz` vs `Continuous` generalization!);
  3. `proved_subset_minimal : bool` (**monotone and permanent**: true iff every single-premise drop $(A \setminus \{a\} \vdash C)$ has a kernel-checked `disproved` countermodel). Update `ROADMAP.md:91` Metric 3 accordingly.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-10
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md` §3.1 (lines 70–71), §4.2 (line 124); `docs/design/SPEC.md` §2.1 (line 68), §2.3 (lines 84–99), §2.4 (lines 107, 126), §5.1 (line 264), §8 (lines 322–324).
- **Precise objection:**  
  Three interlocking structural defects around contexts, nested signatures, and canonical IDs:
  1. **Contradictory de Bruijn context orientation:** `SPEC.md:84` declares `Γ : List Ty` has `"head = most recently bound variable"` and `SPEC.md:68` prepends bound variables (`τ :: Γ`), while `FOUNDATIONS.md:71` and `SPEC.md:97` **append** `Δ.addedVars` (`Γ' = Γ ++ Δ`). If `Γ` grows by prepending `Δ`, every de Bruijn index in every formula of `Γ` shifts by `Δ.length`. Appending `Δ` while prepending binders (`τ :: Γ`) actually preserves all indices (`(B ++ Γ) ++ Δ = B ++ (Γ ++ Δ)`), *only* if `Γ` puts oldest free variables at index `0` (contradicting `SPEC.md:84`!).
  2. **Nested signature monotonicity does not type-check literally:** `FOUNDATIONS.md:124` asserts that for $\Sigma_0 \subseteq \Sigma_1$, "every element of $\mathcal{P}_k(\Sigma_i, \Gamma)$ remains in $\mathcal{P}_k(\Sigma_{i+1}, \Gamma)$." Because `Term (Σ : Sig)` and `Form (Σ : Sig)` (`SPEC.md:107, 126`) are **parameterized by `Σ`** with proof fields `hd : d ∈ Σ.ops`, `hτ : τ ∈ Σ.eqTys`, `Form Σ₀ Γ` and `Form Σ₁ Γ` are **distinct Lean types**. `SubSig Σ₀ Σ₁` is never defined.
  3. **`prop_id` breaks cross-context/cross-signature proposition sharing:** `SPEC.md:264` defines `id = prop:<sig>:<ctx>:<sha256_prefix_of_canonical_ast>`. Consequently, a proposition like `LipschitzWith L f` proved in $(\Sigma_{\mathrm{metric}}, \Gamma_{\mathrm{metric}})$ gets a **different `prop_id`** when used as a premise in $(\Sigma_{\mathrm{prob}}, \Gamma_{\mathrm{prob}})$ along $\Gamma_{\mathrm{metric}} \triangleleft \Gamma_{\mathrm{prob}}$ (`SPEC.md:322–324`), defeating the unified proposition registry across extensions! (Also note: a truncated `sha256_prefix` is theoretically non-injective.)
- **Counterexample or exact proof obligation:**
  - *Cross-extension sharing failure:* Derive `LipschitzWith L f` in `Γ_metric` (`id₁ = prop:Σ_metric:Γ_metric:abc...`), then extend `Γ_metric ◁ Γ_prob` (`SPEC.md:322`) and use `LipschitzWith L f` to bound risk perturbation (`id₂ = prop:Σ_prob:Γ_prob:abc...`). Even if de Bruijn indices didn't shift, `id₁ ≠ id₂`!
  - *Exact proof obligation:* Define `structure SubSig (Σ₀ Σ₁ : Sig)` (requiring inclusion on `baseSorts`, `ops` with identical `argTys`/`retTy`/`cost`, `preds` with identical `argTys`/`cost`, `quantTys`, `eqTys`) and prove:
    - `liftForm : SubSig Σ₀ Σ₁ → Form Σ₀ Γ → Form Σ₁ Γ` is **injective**, **size-preserving** (`(liftForm h φ).size = φ.size`), **enumeration-preserving** (`φ ∈ enumForm Σ₀ Γ k → liftForm h φ ∈ enumForm Σ₁ Γ k`), and **semantics-preserving** under interpretation restriction (`I₁.restrict h`).
    - Same for context weakening `weakenForm : Form Σ Γ → Form Σ (Γ ++ Δ)`!
- **Proposed correction with mathematical justification:**  
  1. Explicitly separate or formalize the two-sided context convention: free telescope `Γ_free` grows on the **right** (`Γ_free ++ Δ`), bound stack `B` grows on the **left** (`τ :: B`), with combined index lookup in `B ++ Γ_free`—provably preserving every index under `Γ_free ↦ Γ_free ++ Δ` even under arbitrary nested quantifiers and lambdas!
  2. Define `SubSig`, `liftForm`, and `weakenForm` with the four Lean theorems above.
  3. In `atlas/graph.json`, either key `propositions[]` by exact canonical AST (full SHA-256 + collision check) scoped to its **minimal introducing context/signature**, OR record explicit formal **transport morphisms** `lifted_from` / `canon_prop_key` identifying `liftForm (weakenForm φ)` with `φ` across $\Gamma \triangleleft \Delta$.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-11
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md` §4.1 (line 246), §5.1 (lines 269, 282), §6 (line 292); `docs/design/AUDIT.md` B2 (line 136).
- **Precise objection:**  
  `SPEC.md:292` mandates "Kernel-only acceptance: No sequent may enter `proved-*` or `disproved` without a Lean 4 kernel check passing `audit_axioms.lean`." However, `atlas/graph.json` (`SPEC.md:257, 266, 282`) links a JSON AST `(Γ, A, C)` to a Lean declaration name string `proof.lean_decl` via a Python tool (`tools/generative/registry.py`), with **no formal requirement that the Lean kernel verify that `lean_decl`'s type actually matches the denotation of that exact AST**! This recreates the exact trust vulnerability of repository bug B2 (`check_atlas.py:467–473`). Additionally, `SPEC.md:246` mentions "reflection soundness theorem for the rule calculus" without explicitly banning `native_decide` (which introduces `Lean.ofReduceBool`/`Lean.trustCompiler`, rejected by `audit_axioms.lean`).
- **Counterexample or exact proof obligation:**  
  A bug in `tools/generative/registry.py` (or a wrong manual entry for `origin = "imported"`) pairs AST `([Continuous f], LipschitzWith 1 f)` with `proof.lean_decl = "OpenTheory.Generative.lipschitz_continuous"` (which proves the *converse*!). `audit_axioms.lean` passes (the Lean theorem has no `sorry` and uses only standard axioms), yet `atlas/graph.json` marks a **false theorem** as `proved-nonvacuous`!
- **Proposed correction with mathematical justification:**  
  Add an explicit **AST-to-Kernel Binding Invariant** to `SPEC.md §6`:
  1. Every `proved-*`, `disproved`, `witnessed`, and `refuted-inconsistent` entry in `atlas/graph.json` MUST be exported directly from Lean (not matched by Python string heuristics!) via a Lean declaration whose kernel-checked type is literally `Sequent.Valid Γ_spec A_ast C_ast` / `Sequent.Disproved Γ_spec A_ast C_ast` / `Assumptions.Witnessed Γ_spec A_ast` / `Assumptions.Inconsistent Γ_spec A_ast` for the exact AST constants serialized to `atlas/graph.json`.
  2. For `origin = "imported"` theorems from existing `Theory.*` / `Bridge.*` / `Specs.*`, require a Lean adapter theorem whose type is literally `Sequent.Valid Γ_spec A_ast C_ast` (proved by invoking the existing library theorem).
  3. Explicitly forbid `native_decide` in any reflection check; only kernel-checked `decide`/explicit derivation terms passing `audit_axioms.lean` are accepted.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-12
- **Severity:** `Medium`
- **Source location:** `docs/design/SPEC.md` §2.3 (line 99); `docs/design/FOUNDATIONS.md` §3.1 (line 72).
- **Precise objection:**  
  1. **Factually false example:** `SPEC.md:99` asserts that in $\Gamma_{\mathrm{bare}} = [X, Y, f : X \to Y, x : X]$, `"the only valid atomic expressions are x, f, f(x), and equality f(x) = f(x)"`. Under `Term` (`SPEC.md:107–120`), which includes `lam`, `app`, `pair`, `fst`, `snd`, $\Gamma_{\mathrm{bare}}$ also generates `λ z : X, z`, `λ z : X, x`, `λ z : X, f z`, `(x, f x)`, `fst (x, f x)`, `(λ z, f z) x`, `x = x`, `f = f`, etc.
  2. **Sorts vs. variables conflated:** Writing $\Gamma_{\mathrm{bare}} = [X, Y, f : X \to Y, x : X]$ mixes signature base sorts (`X, Y ∈ Σ.baseSorts`) with context value variables (`f : arrow X Y`, `x : X` in `Γ : List Ty`).
  3. **Trivialized isolation theorem:** Proving that `s ∈ Δ.addedOps ∪ Δ.addedPreds` cannot appear in `Form Σ_bare Γ_bare` is syntactically trivial (`s ∉ Σ_bare`). The genuine mathematical content of `FOUNDATIONS.md:72` is **semantic structure-invariance / undefinability**!
- **Counterexample or exact proof obligation:**  
  - *Counterexample to `SPEC.md:99`:* `Term.lam (Term.var 0) : Term Σ_bare Γ_bare (.arrow X X)` and `Term.eq hX (Term.var x) (Term.var x)` are valid at `size ≤ 3` in $\Gamma_{\mathrm{bare}}$.
  - *Genuine semantic isolation theorem:* Prove in Lean that for every `φ : Form Σ_bare Γ_bare` and every pair of bijections $e_X : X \simeq X'$, $e_Y : Y \simeq Y'$, `φ.denote` is **invariant under transport along $(e_X, e_Y)$** (automorphism invariance / independence from any topology, metric, measure, or cost structure on $X, Y$). As a corollary, `Continuous f`, `LipschitzWith L f`, and `Measurable f` are **semantically undefinable** in $\mathrm{Form}(\Sigma_{\mathrm{bare}}, \Gamma_{\mathrm{bare}})$ (since they are not invariant under arbitrary bijections of $\mathbb{R}$!).
- **Proposed correction with mathematical justification:**  
  Fix the $\Gamma_{\mathrm{bare}}$ notation (`Σ_bare.baseSorts = ["X", "Y"]`, `Γ_bare = [f : X → Y, x : X]`) and accurate expression list, and strengthen the Milestone 1 isolation theorem to prove **both** syntactic non-occurrence *and* semantic bijection/structure-forgetting invariance.
- **Recommended disposition:** `Must fix before freeze`

---

### ML-13
- **Severity:** `Medium`
- **Source location:** `docs/design/SPEC.md` §3.1–3.2 (lines 217–227), §4.2 (lines 248–252), §5.1 (lines 274–283); `docs/design/FOUNDATIONS.md` §5.2 & §6 (lines 164–168, 186).
- **Precise objection:**  
  Four normalization/status/counterexample underspecifications:
  1. **`"unresolved"` vs `"uninvestigated"` never defined (`SPEC.md:281`):** Neither document defines what distinguishes them; `"unresolved"` must be explicitly scoped to a search budget (never suggesting formal independence!).
  2. **Missing logical propagation invariants across `assumption_sets[]` and `sequents[]`:** The spec never states the sound monotonicity invariants relating consistency and disproofs:
     - `witnessed` is **upward-closed** under $\preceq_{\mathcal{R}}^*$ (if $A \preceq_{\mathcal{R}}^* B$ and $A$ is witnessed by $(M, \rho)$, then $B$ is witnessed by the same $(M, \rho)$);
     - `refuted-inconsistent` is **downward-closed** under $\preceq_{\mathcal{R}}^*$;
     - A formal `disproved` witness $(M, \rho) \models A \wedge \neg C$ automatically **witnesses** $A$ (and $A \cup \{\neg C\}$) AND propagates `disproved` **upward** to every weaker $B$ ($A \preceq_{\mathcal{R}}^* B$).
  3. **Surrogate finite-model hazard in `counterexample-candidate` (`SPEC.md:251`):** Using a finite-model evaluator on theories containing fixed infinite objects (like `ℝ` or `Measure`) can produce false counterexample candidates if `ℝ` is approximated by a finite surrogate ring (`ZMod p`) or floats; and conflict resolution when a Lean proof contradicts an empirical `counterexample-candidate` is unspecified.
  4. **Premise-list canonical ordering across budgets (`SPEC.md:217–219`):** Generating premise sets via `sublistsLenLE` of `G_k` produces budget-invariant canonical lists *only* if `G_{k₁}` is an order-preserving subsequence (prefix) of `G_{k₂}`, OR if `Form` carries a budget-independent total `Ord`.
- **Counterexample or exact proof obligation:**  
  - *Surrogate model false counterexample:* Replacing `ℝ` with `ZMod 5` in a finite-model finder yields `1 + 1 + 1 + 1 + 1 = 0`, proposing a bogus `counterexample-candidate` to `∀ x : ℝ, x > 0 → x + x + x + x + x ≠ 0`.
  - *Consistency propagation omission:* If `A = {LipschitzWith 1 f}` is `witnessed` (`id`) and `A' = {LipschitzWith 1 f, Continuous f}` is proved equivalent (`A ⊢ Continuous f`), marking `A` `witnessed` while leaving `A'` `unknown` (or vice versa) creates avoidable contradictions in registry analytics.
- **Proposed correction with mathematical justification:**  
  1. Explicitly define `"uninvestigated"` (no proof/counterexample attempt recorded) vs `"unresolved"` (attempted under recorded `(calculus, budget)` with neither proof nor countermodel found; explicitly *not* an independence proof).
  2. Add the three consistency/disproof propagation laws as checked invariants of `check_generative.py` (plus a fatal contradiction check if any set is both `witnessed` and `refuted-inconsistent`, or any sequent is both `proved-*` and formally `disproved`).
  3. Tag every `counterexample-candidate` with `model_fidelity: "exact-submodel" | "surrogate"`, forbid `counterexample-candidate` from entering formal propagation or suppressing proof search, and emit a tooling-bug alert if a Lean proof refutes an `"exact-submodel"` candidate.
  4. Guarantee canonical premise-list stability across $k$ via exact-size prefix enumeration (`ML-4`) plus an explicit budget-independent `Ord (Form Σ Γ)`.
- **Recommended disposition:** `Clarify in v1`

---

### ML-14
- **Severity:** `Medium`
- **Source location:** `docs/design/SPEC.md` §7–§8 (lines 306–310, 326–327); `docs/design/ROADMAP.md` Progress Metric 5 (line 93); `docs/design/AGENTS.reconciled.md` (line 16). Cross-checked against `tests/regression/check_atlas.py:95–110, 450–453, 875–916, 1290–1295`.
- **Precise objection:**  
  1. **Silent pillar retention via legacy `check_atlas.py` literature-fit gate:** In the *new* generative pipeline (`atlas/graph.json`, `SPEC.md:310, 326`), visual tags / pillars (`T1–T6`, `T1–T4`) are properly excluded from generation, membership, and treemap structure, backed by a tag-stripping invariance test. **However**, `SPEC.md:327` keeps legacy `check_atlas.py` passing, and `ROADMAP.md:93` measures Progress Metric 5 ("re-running the Telgarsky + COLT open-problems census against the expanded formal context space"). In `tests/regression/check_atlas.py:1290–1295`, `"fits"` is **still hard-coded** to require `quantity ∈ {T1, T2, T3, T4}` and `modality ∈ {upper, lower, universal, exact}` (and `check_atlas.py:879` drops empty-region theorems `A = ∅` from coverage)! Thus, unless the literature-fit schema is decoupled from `T1–T4`, the legacy taxonomy will silently keep rejecting non-`T1–T4` theorems (such as the 1 `quantity` and 3 `modality` misfits noted in `AUDIT.md:109`)!
  2. **Non-tree poset treemap ambiguity (`SPEC.md:306–310`):** A finite quotient lattice $\mathcal{L}_{\mathcal{R}}(\Gamma, k)$ is a DAG/lattice, not a tree (`[A ∪ B]` has two parents `[A]` and `[B]`). `SPEC.md:307` notes cross-links, but does not specify a **deterministic canonical spanning-tree parent rule** (nor whether nodes appear once or duplicated). Duplicating multi-parent nodes inflates treemap node counts (affecting Milestone 1 Criterion 6), while an unspecified parent choice can silently privilege a particular axis/tag!
- **Counterexample or exact proof obligation:**  
  - *Literature-fit gate:* A formal theorem in Milestone 4 about an online regret tradeoff or separation across two contexts that does not cleanly map to one of `T1–T4` fails `check_atlas.py:1292–1295` even if completely formalized in `atlas/graph.json`.
  - *Treemap parent ambiguity:* In `Γ_metric`, `[Lip(L, f) ∧ Bounded(M, f)]` lies strictly below both `[Lip(L, f)]` and `[Bounded(M, f)]`. Without a deterministic structural parent rule (e.g., lowest canonical `equiv_class_id` among immediate covers in the Hasse diagram, with single-occurrence invariant `treemap_leaf_count == |sequents|`), the treemap projection is underspecified.
- **Proposed correction with mathematical justification:**  
  1. Explicitly state in `SPEC.md §7` and `ROADMAP.md` M4 that the literature-fit census (`Metric 5`) will be evaluated by **expressibility in $(\Sigma, \Gamma, \mathcal{G})$** (formal context + proposition expressibility), NOT by legacy `check_atlas.py`'s `T1–T4` partition, and deprecate `T1–T4` as a fit gate once `atlas/graph.json` replaces `atlas/atlas.json` as primary.
  2. Specify the exact deterministic spanning-tree projection for both treemaps (each equivalence class / sequent appears **exactly once** under a tag-independent canonical Hasse-cover parent, with all non-tree edges exported in the companion DAG view).
- **Recommended disposition:** `Clarify in v1`

---

### ML-15
- **Severity:** `Medium`
- **Source location:** `docs/design/FOUNDATIONS.md` §3.3 (lines 85–95) vs §4.2 (line 112); `docs/design/SPEC.md` §4.1 (line 242); `docs/design/ROADMAP.md` M3.2 (line 63). Cross-checked against `formal/core/Bridge/Transfer.lean:27–29, 230–234` and `formal/core/Assumptions/Sampling.lean:66–68`.
- **Precise objection:**  
  Three mathematical imprecisions across the companion docs and repo cross-checks:
  1. **Shallow vs. deep proposition space conflation (`FOUNDATIONS.md:87–95, 112`):** §3.3 defines $\mathcal{P}_{\Sigma,\Gamma} = \{p \mid \Sigma; \Gamma \vdash p : \mathrm{Prop}\}$ (shallow Lean `Prop` terms), while §4.2 treats $\mathcal{P}_k(\Sigma,\Gamma) \subseteq \mathrm{Form}_{\mathcal{G}}(\Sigma, \Gamma)$ (deep syntactic ASTs) as bounded fragments of it. The denotation map $\llbracket \cdot \rrbracket : \mathcal{P}_{\mathcal{G}}(\Sigma,\Gamma) \to \mathcal{P}_{\mathrm{Lean}}(\Gamma)$ is **neither injective** (`x = x`, `⊤`, and `(λ z, z) x = x` have distinct ASTs with identical denotation) **nor surjective** (deep $\mathcal{G}_0$ cannot express dependent types/polymorphism).
  2. **Misstated `rule_near_transfer` premises (`SPEC.md:242`):** `SPEC.md:242` states `"R-guarantee + RetaskBound ⊢ Near ε R-guarantee (Bridge.Transfer.Holds.near)"`. In `formal/core/Bridge/Transfer.lean:230–234`, `Holds.near` actually takes `(hT : ∀ g ∈ T, Measurable g)`, `0 ≤ B`, `ε ≠ ⊤`, `Near ε T ∩ RiskRegular B θ ∩ RetaskBound T θ b` (where `RetaskBound` *already encodes* the $T$-guarantee), and applies *only* to deterministic tasks and fixed parameters $\theta$ (`Bridge/Transfer.lean:27–29`).
  3. **Omitted side conditions in M3.2 (`ROADMAP.md:63`):** The without-replacement bound $\Pr[\exists h \in \mathcal{H} : \widehat{R}_S(h) = 0 \wedge R_P(h) > \varepsilon] \le |\mathcal{H}| e^{-n\varepsilon}$ requires **0–1 loss** (or $\ell(o, y) = 0 \iff o = y$) and **$n \le |X|$**: in `formal/core/Assumptions/Sampling.lean:66–68`, `Sampling.WithoutReplacement` is defined via `uniformOn {x : Fin n → X | Function.Injective x}`, which collapses to the **zero measure `0`** whenever $n > |X|$, making the inequality vacuously true (`0 ≤ ...`) rather than a genuine probability bound!
- **Counterexample or exact proof obligation:**  
  - `Sampling.WithoutReplacement` at $n = p^2 + 1$ on $X = (\mathrm{ZMod}\ p)^2$: `{x : Fin n → X | Injective x} = ∅`, so `uniformOn ∅ = 0`, `s.sampling = 0`, and `IsProbabilityMeasure s.sampling` is **false**!
  - `Holds.near` without `RiskRegular B θ` (unbounded loss or non-measurable `pointLoss θ`): the `B * ε.toReal` transfer bound fails!
- **Proposed correction with mathematical justification:**  
  1. In `FOUNDATIONS.md §3.3 & §4.2`, denote the deep syntactic space $\mathcal{P}_{\mathcal{G}}(\Sigma, \Gamma) = \bigcup_{k \ge 0} \mathcal{P}_k(\Sigma, \Gamma)$ distinctly from the shallow Lean space $\mathcal{P}_{\mathrm{Lean}}(\Gamma)$, linked explicitly by $\llbracket \cdot \rrbracket$.
  2. Fix `SPEC.md:242` to list the exact hypotheses of `Bridge.Transfer.Holds.near` (`Near ε T`, `RiskRegular B θ`, `RetaskBound T θ b`, `hT`, `0 ≤ B`, `ε ≠ ⊤`, fixed `θ`).
  3. Add explicit `0-1` loss and `n ≤ |X|` (ensuring `IsProbabilityMeasure s.sampling`) to `ROADMAP.md:63` (`M3.2`), and note that for relabelled cyclic groups on `ZMod p`, the exact class size is $p! / \varphi(p) \le p!$.
- **Recommended disposition:** `Clarify in v1`

---

## Priority Checklist Before Freezing Specification v1

To achieve a mathematically watertight Specification v1 ready for Milestone 1 Lean formalization, resolve all **Must fix before freeze** items (`ML-1` through `ML-12`) in this dependency order:

1. **Semantics & Models (`ML-1`, `ML-7`):** Formalize `CtxModels Γ : Type 1`, fix `∀ M ρ` vs `∃ M ρ` polarities, and codify possibly-empty domain rules (`Nonempty` explicit in `Γ.structs`; forbid context strengthening without `Nonempty`).
2. **Grammar, Validity & Exact-Size Enumeration (`ML-3`, `ML-4`, `ML-10`, `ML-12`):** Use intrinsic `WTy Σ` (or `Sig` validity invariants), resolve the `app`/`fst`/`snd` Option A vs first-order+combinator choice, commit to non-mutual `op`/`pred` args, mandate exact-size enumerators (`enum*Exact`), define `SubSig` + `liftForm` + right-extended `Γ_free` / left-pushed `B`, and upgrade isolation to semantic automorphism/structure-forgetting invariance.
3. **Non-Vacuity & Deduction Calculus (`ML-2`, `ML-8`, `ML-11`):** Upgrade `proved-nonvacuous` to unpacked hereditary non-vacuity (blocking `rule_imp_intro` laundering while preserving `A ⊢ ¬P`), specify the complete calculus $\mathcal{D}$ + de Bruijn `subst` + dovetailing schedule $k(n) \to \infty$ (separating $\mathcal{T}_\infty(\mathcal{D}) \subsetneq \mathcal{T}^{\mathrm{Lean}} \subsetneq \mathcal{T}^{\mathrm{sem}}$), and require kernel-checked AST-to-Lean-type bindings (banning `native_decide`).
4. **Preorder/Lattice, Minimality & Hyperedge Soundness (`ML-5`, `ML-6`, `ML-9`):** Define $\mathcal{L}_{\mathcal{R}}(\Gamma, k)$ via Moore/Horn closure $\mathrm{Cl}_{\mathcal{R}}$ (with $\sqcup = \mathrm{Cl}(A) \cap \mathrm{Cl}(B)$ and accurate coarsening/join behavior), split `is_minimal_premises` into registry-relative vs countermodel-certified minimality + weakest-class maximality, and extend B1/M0.1/M2.1 to capture **all** typeclass/structure preconditions and argument shifts on generated `PredEdges`.
