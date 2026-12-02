# Adversarial Audit: Lean 4.35, Dependent Type Theory, Metaprogramming & Verifier Architecture

**Reviewer role:** Independent Lean 4, Dependent Type Theory & Metaprogramming Expert  
**Audited documents:** `docs/design/{FOUNDATIONS,SPEC,AUDIT,ROADMAP,AGENTS.reconciled}.md` (Draft v0.1)  
**Cross-checked against:** `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`, `formal/OpenTheory.lean`, `formal/core/{Assumptions,Models/Grammar,Theory/Regions,Bridge,Checks}/*`, `formal/vendors/{StatLean,SLT}/*`, `tools/atlas/{Enumerate.lean,generate.py}`, `verifier/backends/formal/{audit_axioms.lean,kernel_check.lean,comparator/*}`, `interfaces/mcp/opentheory_mcp/lean_source.py`, `tests/regression/{check_layers,check_statement_lock,check_lean_decls,statement_gate,check_atlas}.py`, `.github/{CODEOWNERS,workflows/*}`.

---

## Executive Verdict

**BLOCK FREEZE (Do NOT freeze v0.1 as-is).**  
The philosophical direction (bounded syntactic exhaustiveness $G_k = \mathcal{P}_k$, explicit structural extensions, unified proposition registry, separating descriptive tags from formal structure) is sound, and `AUDIT.md` did real investigative work. However, **none of the Lean 4 code in `SPEC.md §2` parses or elaborates in Lean 4.35 as written**, its monomorphic `Type 0` denotational semantics **cannot express OpenTheory's actual dependent learning-theory objects**, its proposed module placement and CI wiring **directly violate existing repo gates (`check_layers.py`, `audit_axioms.lean`, `check_statement_lock.py`, `statement_gate.py`)**, and its JSON registry (`atlas/graph.json`) **reintroduces a massive TCB/provenance hole** where untrusted Python can silently drift from kernel-checked Lean proofs.

**Severity Tally:** 16 findings — **8 Critical**, **6 High**, **2 Medium** (13 `Must fix before freeze`, 3 `Clarify in v1`).

| ID | Severity | Area | Short Summary | Disposition |
| --- | --- | --- | --- | --- |
| **LT-1** | **Critical** | Lean 4.35 AST | `Σ` is a reserved keyword (`Sigma`), `Ty` used before def, unused `TyDecl`, `deriving Repr`/`DecidableEq` fail on `Prop` fields, `Valid` undefined | Must fix before freeze |
| **LT-2** | **Critical** | Lean 4.35 AST / Parser | `Term`/`TermList` require `mutual`, which `lean_source.py` forbids and misparses by popping `namespace OpenTheory.Generative`; nested `HList` fails kernel | Must fix before freeze |
| **LT-3** | **Critical** | Lean 4.35 GADT | Indexed GADT `Term` fails `deriving DecidableEq`, breaks dependent elimination on non-constructor `Γ.get i`, uses deprecated `List.get`, forces `HEq`/`Eq.rec` casts | Must fix before freeze |
| **LT-4** | **Critical** | Termination / `Nodup` | False structural termination claim on `k : Nat`; `≤ k` budget splits destroy `Nodup`; missing `LinearOrder` / prefix monotonicity for $\mathcal{C}_{k,m}$ | Must fix before freeze |
| **LT-5** | **Critical** | Dependent Type Theory | Simply-typed `Type 0` `Interp` cannot denote `Setting ... n`, `Arch : Type 1`, `Tensor ℝ [d]`, `ZMod p`, `[IsProbabilityMeasure s.law]`, `ℝ≥0`, or `{d \| ...}` events | Must fix before freeze |
| **LT-6** | **High** | Repo Alignment / Math | Wrong Lean declaration names (`Assumptions.Logic.*`, `Theory.Regions.*`, `Bridge.Transfer.Holds.near`), false `Region` identity, non-preorder raw $\preceq_{\mathcal{R}}$ | Must fix before freeze |
| **LT-7** | **High** | Metaprogramming | `Enumerate.lean` is a unary text scraper incompatible with `Sig`/`Interp`, `StatLean`, `SLT`, TorchLean dependent signatures, and multi-premise rules | Must fix before freeze |
| **LT-8** | **Critical** | Layering Gate | `Theory/Generative/{Rules,SeedTheory}.lean` importing `Bridge.*` / `Specs.*` directly violates `check_layers.py` (`Theory` < `Bridge` < `Specs`) | Must fix before freeze |
| **LT-9** | **Critical** | Comparator / Axioms | `audit_axioms.lean` (`openTargets = []`) rejects PR 1 `sorry` statements unless `CODEOWNERS`-locked `verifier/` is edited twice per batch | Must fix before freeze |
| **LT-10** | **Critical** | `statement_gate.py` | `AGENTS.reconciled.md:50` passes directories (silently checking 0 files!); passing `.lean` files triggers fatal false positives on M1 witnesses/closure/Bool lemmas | Must fix before freeze |
| **LT-11** | **High** | Statement Lock / Claims | `check_statement_lock.py` and `claims.py` ONLY exempt `Assumptions/Generated/`; emitted `Theory/Generative/` sequents permanently lock & break regeneration | Must fix before freeze |
| **LT-12** | **High** | Parser / Axiom Audit | `lean_source.py` breaks on top-level `let`/`letI` (live bug on `catoni_pacBayes`), `scoped`/`local`, equation-style theorems; `audit_axioms.lean` skips `isUnsafe` and non-`OpenTheory` helpers | Must fix before freeze |
| **LT-13** | **Critical** | TCB / Provenance | `atlas/graph.json` built by untrusted Python with zero kernel/MetaM verification linking JSON ASTs, statuses, witnesses, or axioms to compiled `.olean`s | Must fix before freeze |
| **LT-14** | **High** | Proof Architecture | Unresolved fork (`SPEC.md:246`) between reflective checker vs `.lean` emission; `noncomputable Interp` and `String` reduction traps in kernel reflection | Must fix before freeze |
| **LT-15** | **Medium** | Counterexamples | `plausible` cannot run on `noncomputable` `ℝ`/`Measure`/`Kernel`/`LipschitzWith`; finite-model falsification does not refute a fixed real `Interp` | Clarify in v1 |
| **LT-16** | **Medium** | Build / Reachability | `Core` is not a `@[default_target]` in `lakefile.lean`; nothing enforces transitive import of `formal/core/` into `formal/OpenTheory.lean` | Clarify in v1 |

---

## Detailed Findings

### LT-1 — `Σ` Keyword Parse Error, `Prop`-Field `deriving` Failure, Unused `TyDecl`, Undefined `Valid`
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.1 (lines 31–62), §2.2 (lines 74–78), §2.4 (lines 107–142), §2.6 (lines 179–193)
- **Precise objection:** The core Lean definitions in `SPEC.md §2` fail to parse and fail to elaborate in Lean 4.35 for four independent reasons, and leave `Term.Valid`/`Form.Valid` undefined while omitting `Ty.Valid` invariants from `Sig`.
- **Counterexample / exact technical failure mode:**
  1. **Immediate syntax error:** Every signature parameter is named `Σ : Sig` (`inductive Term (Σ : Sig)`, `theorem enumTy_mem_iff (Σ : Sig)`). In Lean 4 core (`Init/Notation.lean`), `Σ` is a reserved binder keyword for `Sigma` types (`Σ x : α, β x`). Lean 4 immediately aborts parsing with `unexpected token 'Σ'; expected ')' or identifier`. Escaping as `«Σ»` is explicitly forbidden by `SPEC.md:23` (`lean_source.py` B5).
  2. **Forward reference & dead type:** `OpDecl` (`SPEC.md:40–41`) and `PredDecl` (`line 47`) reference `Ty` before `Ty` is declared (`lines 74–78`). `TyDecl` (`lines 34–36`, `id : String; arity : Nat`) is dead code completely unused by `Sig` (`baseSorts : List String`).
  3. **`deriving Repr` & `deriving DecidableEq` failure (`SPEC.md:31`):** `OpDecl.cost_pos : 0 < cost`, `PredDecl.cost_pos : 0 < cost`, and `Sig.nodup_* : *.Nodup` are dependent `Prop` fields. `deriving Repr` fails unconditionally (`failed to synthesize Repr (0 < cost)` — `Repr` is `Type u → Type u`, never `Prop`). `deriving DecidableEq` frequently fails on structures whose `Prop` fields depend on earlier data fields (requiring manual `ext` + `Subsingleton.elim` instances).
  4. **Missing invariants & undefined predicates:** `Sig` never requires `d.argTys`, `d.retTy`, `quantTys`, or `eqTys` to satisfy `Ty.Valid`. Meanwhile §2.6 (`lines 182–186`) states `t.Valid Σ` and `φ.Valid Σ`, neither of which is ever defined; and without `∀ σ ∈ Γ, σ.Valid Σ` as a precondition, `Term.var i` can produce an invalid type `τ` that is still enumerated if `enumTerm` scans `Γ`, breaking `enumTerm_mem_iff` (or forcing `enumTerm` to check `Valid` at runtime).
- **Proposed correction with Lean 4 justification:**
  1. Rename `Σ` → `sig` everywhere.
  2. **Eliminate `Ty.Valid`, `Term.Valid`, `Form.Valid`, and `String` comparisons by construction** via `Fin`-indexed sorts:
     ```lean
     inductive Ty (nSorts : Nat) where
       | base (i : Fin nSorts)
       | prod (a b : Ty nSorts)
       | arrow (a b : Ty nSorts)
       deriving DecidableEq, Repr
     ```
     Every `τ : Ty sig.nSorts` is automatically well-scoped!
  3. Eliminate `cost_pos : 0 < cost` by storing `extraCost : Nat` and defining `def cost : Nat := extraCost + 1` (positiveness is definitional, `0 < d.cost := Nat.succ_pos _`).
  4. Separate plain computable data `structure Sig` (zero `Prop` fields, so `deriving DecidableEq, Repr` works trivially and JSON serialization is 1-to-1) from `structure Sig.WF (sig : Sig) : Prop` (holding `Nodup` invariants).
- **Recommended disposition:** `Must fix before freeze`

---

### LT-2 — `Term` / `TermList` Mutual Inductive Violates `lean_source.py` (Silently Corrupting Namespaces) & Cannot Use Nested `HList`
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §1 (lines 14, 23), §2.4 (lines 107–123); cross-checked against `interfaces/mcp/opentheory_mcp/lean_source.py:20–21, 110–122` and `tests/regression/check_lean_decls.py:34–47`
- **Precise objection:** `Term.op` (`SPEC.md:109–110`) takes `args : TermList Σ Γ d.argTys`, creating a mutual inductive dependency between `Term` and `TermList`, while `SPEC.md:14, 23` strictly bans `mutual ... end` blocks and `SPEC.md:122`'s suggested workarounds are either rejected by Lean 4's kernel or cripple operator arity.
- **Counterexample / exact technical failure mode:**
  1. **Namespace corruption on `mutual ... end`:** In `interfaces/mcp/opentheory_mcp/lean_source.py:20–21, 117–121`, `SCOPE` matches `(namespace|section|end)` — it does **NOT** match `mutual`, but **DOES** match `end`! Placing `mutual ... end` inside `namespace OpenTheory.Generative` causes `end` to pop `OpenTheory.Generative` off `scopes`, corrupting the fully-qualified name of EVERY subsequent declaration in the file (breaking `check_statement_lock.py`, `claims.py`, and `check_lean_decls.py:35–47`, which has the identical bug).
  2. **Kernel rejection of nested `HList`:** Defining `inductive HList (F : Ty → Type) : List Ty → Type` first and putting `HList (Term sig Γ) d.argTys` in `Term.op` fails in Lean 4's kernel because `Term` has **non-uniform indices** (`lam` changes `Γ` to `a :: Γ`, and `τ` varies across `d.argTys`), which Lean 4's nested-inductive elaboration does not support.
  3. **Fixed-arity `op0`/`op1`/`op2`/`op3` (`SPEC.md:122`) is broken for learning theory:** `Setting` has 6 fields; `abs_risk_sub_le` (`Bridge/Transfer.lean:52`) has 10+ args; `TransformerEncoder` (`Assumptions/Architecture.lean:263`) has 8+ args.
- **Proposed correction with Lean 4 justification:** Use one of two clean, zero-`mutual`, arbitrary-arity Lean 4 designs:
  - **Option A (Curried `OpDecl` + post-`Term` `TermList` for `Form.pred`):** Encode an `OpDecl` with `argTys = [τ₁, …, τₘ]` and `retTy = τ` as a 0-ary constant of curried type `mkArrow argTys retTy` (`| op (i : Fin sig.ops.length) : Term sig Γ (sig.ops[i].fullTy)`), applying arguments via `app` (or a dedicated spine). Since `Form` is defined *after* `Term`, `TermList` is a plain non-mutual inductive defined between `Term` and `Form`!
  - **Option B (Single `Sum`-indexed inductive OR extrinsic `RawTerm`):** Either index a single inductive by `Sum (Ty n) (List (Ty n))` (zero `mutual`), OR adopt extrinsic `RawTerm` (`LT-3`) with binary `app` / curried `op` (or a non-nested `argCons`/`argNil` constructor) so `deriving DecidableEq, Repr` works with zero `mutual` blocks.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-3 — Indexed GADT `Term` Breaks `deriving DecidableEq`, Dependent Pattern Matching (`Γ.get i`), Lean 4.35 `List` API, and `enumTerm` Proofs
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.1 (line 67), §2.4 (lines 107–142), §2.6 (lines 182–193), §6 (line 294)
- **Precise objection:** The GADT definition of `Term` and `Form` fails `deriving DecidableEq`, triggers Lean 4 dependent-elimination failures due to non-constructor indices `Γ.get i` and `d.retTy`, uses deprecated `List.get`, and makes `enumTerm`/`enumTerm_mem_iff` needlessly brittle with dependent casts (`Eq.rec` / `HEq`).
- **Counterexample / exact technical failure mode:**
  1. **Deprecated API:** `Γ.get i` (`SPEC.md:108`) uses `List.get`, deprecated in Lean 4 in favor of `Γ[i]` (`List.getElem`).
  2. **Dependent elimination failure on non-constructor indices:** In `Term.var (i : Fin Γ.length) : Term sig Γ (Γ[i])` and `Term.op d hd args : Term sig Γ d.retTy`, the index positions contain **defined functions** (`List.getElem`, `OpDecl.retTy`), not constructors. Attempting `match t₁, t₂` on two terms of type `Term sig Γ τ` fails in Lean 4 with `dependent elimination failed, failed to solve equation Γ[i] = Ty.arrow a b` (and `Γ[i] = d.retTy`).
  3. **`deriving DecidableEq` fails on GADTs (`SPEC.md:67`):** Lean 4's `DecidableEq` deriving handler rejects indexed families (`Term sig Γ τ`) and constructors with existential index variables (`{a b : Ty}` in `app`, `fst`, `snd`; `{τ : Ty}` in `Form.eq`). Comparing `app (a := a₁) f₁ x₁` and `app (a := a₂) f₂ x₂` requires first deciding `h : a₁ = a₂`, then transporting `f₁, x₁` along `h` before recursing.
  4. **Cast pollution in `enumTerm`:** Constructing `Term.var i : Term sig Γ τ` inside `enumTerm sig Γ τ k` requires filtering `i : Fin Γ.length` by `h : Γ[i] = τ` and inserting `h ▸ Term.var i` (and similarly `h ▸ Term.op ...`), forcing every proof in `enumTerm_mem_iff` and `enumTerm_nodup` to transport across `Eq.rec`/`HEq`.
  5. **Inconsistency with `denote_sound` (`SPEC.md:294`):** Intrinsically typed `Form.denote` has no separate `denote_sound` theorem — its soundness is Lean's own typechecker. Mentioning `denote_sound` indicates an unacknowledged slip toward extrinsic syntax!
- **Proposed correction with Lean 4 justification:**
  - **Preferred design (Extrinsic canonical de Bruijn AST + decidable typing):** Define unindexed `RawTerm` and `RawForm` (with `Fin nSorts` types and curried ops, so `deriving DecidableEq, Repr` works out of the box and JSON AST serialization is direct). Define computable `checkTerm : Sig → List (Ty n) → RawTerm → Ty n → Bool` (or `inferTerm`) and `checkForm : Sig → List (Ty n) → RawForm → Bool`, prove them equivalent to inductive `HasType` / `FormWF`, and define `Term.denote (h : HasType sig Γ t τ) : τ.denote I` and `Form.denote (h : FormWF sig Γ φ) : Prop`. This eliminates EVERY dependent cast, EVERY `HEq`, and gives a genuine `denote_sound` theorem!
  - **Alternative if staying intrinsic:** Follow the repo's own proven precedent in `formal/core/Models/Grammar/Syntax.lean:43, 55` (`DAG.Var`): replace `Fin Γ.length` + `Γ.get i` with inductive typed de Bruijn index `inductive Var : List (Ty n) → Ty n → Type | head | tail`, add explicit equality proof `(h : d.retTy = τ)` on `op` (or curried `op`), and obtain `DecidableEq` in 3 lines by defining `erase : Term sig Γ τ → RawTerm` + `erase_injective` + `decidable_of_iff`.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-4 — False Structural Termination Claim, `≤ k` Budget-Split `Nodup` Bug, and Missing Ordering for $\mathcal{C}_{k,m}$
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.5 (lines 152–173), §2.6 (lines 174–196), §3.1 (lines 214–219)
- **Precise objection:** `SPEC.md:172` makes a false termination claim for Lean 4, overlooks a classic duplicate-generation bug when enumerating binary/n-ary constructors at budget `≤ k`, and assumes a canonical sorted order on `Form` for $\mathcal{C}_{k,m}$ without defining one.
- **Counterexample / exact technical failure mode:**
  1. **Structural recursion on `k : Nat` fails:** In Lean 4, structural recursion on `k` ONLY permits recursive calls on `k'` from `match k with | 0 => … | k' + 1 => …`. Computing `enumTerm sig Γ (.arrow a b) (k - 1 - tySize a - 1)` or `enumTermList sig Γ d.argTys (k - d.cost)` (with arbitrary `d.cost ≥ 1`) or iterating `k₁ ∈ List.range k` is NOT structurally recursive; Lean 4 rejects it unless given well-founded recursion (`termination_by` + `decreasing_by omega`, using proof-carrying `List.finRange` or `.attach` so `omega` sees the strict decrease!).
  2. **Mutual termination hazard with `TermList`:** If `enumTerm` calls `enumTermList` at `k - d.cost` and `enumTermList` on `[t]` calls `enumTerm` at `k₁ ≤ k - d.cost`, defining them separately requires either inlining `enumTermList` via `List.foldl` inside `enumTerm` or a lexicographic measure `(k, isTermList)` (without `mutual`, see `LT-2`).
  3. **Budget-split duplication breaks `enumForm_nodup`:** If `enumForm sig Γ k` enumerates `and φ ψ` by ranging over splits `k₁ + k₂ = k - 1` and taking `φ ∈ enumForm sig Γ k₁` and `ψ ∈ enumForm sig Γ k₂` (cumulative `≤` lists!), then `and top top` (`size = 3`) is emitted for `(k₁, k₂) = (1, 2)` AND `(2, 1)` at `k = 4`, violating `(enumForm sig Γ k).Nodup`!
  4. **Missing `LinearOrder` / unstable ordering in `sublistsLenLE` (`SPEC.md:217–219`):** "Sorted duplicate-free premise lists" needs a canonical total order on `Form`. Inheriting list order from `enumForm sig Γ k` breaks stability across budgets $k_1 < k_2$ unless `enumForm` is **prefix-monotone** (`<+:`), not merely subset-monotone (`⊆`).
- **Proposed correction with Lean 4 justification:** Define **exact-size** enumerators `enumTyExact (n s : Nat)`, `enumTermExact (sig : Sig) (Γ : List (Ty n)) (τ : Ty n) (s : Nat)`, `enumFormExact (sig : Sig) (Γ : List (Ty n)) (s : Nat)` returning ASTs with `size = s`, using well-founded recursion `termination_by s` with `List.finRange` + `decreasing_by omega`. Then define:
  ```lean
  def enumForm (sig : Sig) (Γ : List (Ty sig.nSorts)) (k : Nat) : List (RawForm sig) :=
    (List.range (k + 1)).flatMap (enumFormExact sig Γ)
  ```
  This simultaneously gives:
  - **Disjoint exact-size buckets**, making `enumForm_nodup` straightforward by `List.nodup_flatMap` with zero `eraseDups` hacks;
  - **Prefix monotonicity** `enumForm sig Γ k₁ <+: enumForm sig Γ k₂` for `k₁ ≤ k₂` (immediately implying `enumForm_mono` AND giving a $k$-stable canonical list order for `List.sublists` of length $\le m$ without writing a `LinearOrder` on GADTs!).
- **Recommended disposition:** `Must fix before freeze`

---

### LT-5 — Monomorphic `Type 0` `Interp` Cannot Denote Real OpenTheory / Mathlib / TorchLean Dependent Objects
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §2.1 (line 66), §2.2 (lines 74–80), §2.7 (lines 197–209), §4.1 (lines 239–244), §8 (lines 321–325); `docs/design/FOUNDATIONS.md` §1 (line 18), §2.1, §4.2 (line 120)
- **Precise objection:** `SPEC.md §2.7` claims a simply-typed monomorphic `Ty.denote : Ty → Type` (pinned to `Type 0`, `line 66`) denotes into real Mathlib, TorchLean, StatLean, and `Assumptions.*` objects with zero hidden assumptions. This breaks on **six** fundamental features of Lean 4's dependent type theory actually used throughout OpenTheory.
- **Counterexample / exact technical failure mode:**
  1. **Universe clash (`Type 1` vs `Type 0`):** `OpenTheory.Grammar.Arch ps ins outs` (`formal/core/Models/Grammar/Syntax.lean:129`) and `Atom` (`Atom.lean:76`) live in **`Type 1`** (because `ScalarConst := ∀ {α : Type} [Scalar α], α` at `Atom.lean:47` quantifies over `Type 0`). `tyVal : ... → Type` (`Type 0`) cannot denote `Arch` (`type mismatch: expected Type, got Type 1`).
  2. **Value-dependent types (`n, p, d : ℕ`, `ps : List Shape`):** `Assumptions.Setting X Y O Θ U n` (`Assumptions/Basic.lean:68`), `StatLean.StatisticalLearning.Sample Z n := Fin n → Z` (`Defs.lean:49`), `TorchLean.Tensor ℝ [d]`, `ZMod p` (`ModularAddition.lean:24`), and `Models.Basic.TwoLayerNet d m` all depend on **term-level** natural numbers/shapes. In simply-typed `Ty`, a type cannot reference a variable bound by `∀` in `Form`. Even $\mathcal{G}_1$'s planned `finSeq n τ` (`SPEC.md:80`) hard-codes a static `Nat` inside `Ty`, making it impossible to state `HasUniformConvergenceWith` (`∀ n : ℕ, mUC ε δ ≤ n → ...`), Milestone 3's `∀ p : ℕ, ...` on `ZMod p`, or `∀ L : ℕ` depth-scaling laws!
  3. **Value-dependent & data-carrying typeclasses:** `OpenTheory.Regions.uniformDeviation_le` (`Theory/Regions/Statistics.lean:56`) takes `[IsProbabilityMeasure s.law]` (indexed by the *bound variable* `s : Setting`, not a static type in `Interp`), `Assumptions.Sampling.WithoutReplacement` (`Sampling.lean:66`) takes `[Finite X] [IsFiniteKernel κ]`, and `ModularAddition` (`line 21`) takes `[NeZero p]`. While `Prop`-valued classes (`IsProbabilityMeasure`, `NeZero`, `IsMarkovKernel`) can be turned into ordinary `Form` premises and discharged via `haveI` inside `Interp`, **data-carrying typeclasses** (`[MeasurableSpace X]`, `[PseudoEMetricSpace X]`, `[Fintype X]`, `[DecidableEq Y]`, `[NormedAddCommGroup E]`) cannot be instantiated dynamically when quantifying over latent/intermediate spaces (`Task.ComposedOf`, `Population.Pushforward`).
  4. **Missing set comprehension / binder-carrying terms:** `Form` cannot appear inside `Term`. Therefore, measure events `{d | ∃ θ, ε < |s.empRisk d θ - s.risk θ|}` (`Statistics.lean:60`), Bochner integrals `∫ z, ℓ h z ∂D` (`StatLean/.../Defs.lean:68`), `TrainsTo`, `Generalizes`, `excessTail`, and `Realizable` **cannot be built compositionally** in `Term`/`Form` — forcing them to be stuffed in as opaque atomic `PredDecl`s, which defeats the entire purpose of generative expression/proposition synthesis!
  5. **Monomorphic blowup & scalar-type mismatches:** `LipschitzWith` (`Assumptions/Task.lean:128`) takes `L : ℝ≥0` (`NNReal`), `excessTail`/`TrainsTo`/`taskDist` use `ℝ≥0∞` (`ENNReal`), and `Bernoulli`/`ViaNoise` use `I` (`unitInterval`) — none equal to `ℝ`. Worse, `rule_lipschitz_comp` (`SPEC.md:239`) over $L$-layer architectures `X₀ → X₁ → … → X_L` requires $O(N^3)$ duplicated `comp` `OpDecl`s and $O(N^2)$ `LipschitzWith` `PredDecl`s under monomorphic `Sig` (unless restricted solely to endomorphisms `X → X`).
  6. **Unsound "zero silent assumptions" claim (`SPEC.md:208`) + ergonomic `List.Mem` trap:** `CtxSpec.structs : List StructId` (`SPEC.md:90`) is an untyped string list disconnected from `Interp`; nothing in the type of `Interp` prevents an implementation for $\Gamma_{\mathrm{bare}}$ from secretly capturing an ambient Lean instance unless `Interp` is built by a Lean function universally quantified over bare `(X Y : Type)` with no typeclass arguments. Moreover, defining `opVal : (d : OpDecl) → d ∈ Σ.ops → ...` forces ugly nested dependent `List.Mem` case analysis in Lean 4.
- **Proposed correction with Lean 4 justification:**
  1. **Bundle syntax + semantics cleanly via `InterpretedSig.{u}`:** Parameterize `tyVal : Fin nSorts → Type u` (supporting `Type 1` / `ULift` when `Arch` is included), index `opVal`/`predVal` by `Fin` (avoiding `List.Mem` matching), and derive the syntactic `Sig` via `forget : InterpretedSig u → Sig`.
  2. **Add set comprehension (or higher-order `Prop` sort) in $\mathcal{G}_0$/$\mathcal{G}_1$:** Include `sep : Form sig (τ :: Γ) → Term sig Γ (.set τ)` (denoting `{x : τ.denote I | φ.denote (x :: ρ)} : Set (τ.denote I)`) plus explicit base sorts for `Nat`, `Real`, `NNReal`, `ENNReal` with explicit coercion ops (`nnrealToReal`, `ofReal`), so probability/measure events `μ {x | ...} ≤ δ` are genuinely generated from primitives.
  3. **Explicitly distinguish $\mathcal{G}_0$ (Milestone 1) from $\mathcal{G}_1$ (Milestones 2–4 Dependent/Indexed Grammar):**
     - In **$\mathcal{G}_0$ (M1)**, keep fixed-context monomorphic sorts (with finite sort-indexed schemas for polymorphic ops like `comp`/`LipschitzWith` across declared metric sorts `X, Y, Z`) and prove isolation via Lean parametricity (a `BareCtx` structure holding ONLY `(X Y : Type)` with zero typeclasses, extended explicitly by `MetricCtx extends BareCtx`, `MeasCtx extends BareCtx`, `SettingCtx`).
     - In **$\mathcal{G}_1$ (M2–M4)**, upgrade to a **two-level Dependent ML (DML) / Indexed Type System** separating a small decidable index language `Idx` (`Nat`, `Shape`, `List Shape`) in an index context `Δ` from value types `Ty Δ` (`Fin i`, `Tensor ℝ s`, `ZMod p`, `Setting ... i`, `Arch ps ins outs`). This permits quantifying `∀ᵢ n : Nat` and `∀ᵢ p : Nat` over dependent types while keeping typechecking and bounded enumeration decidable!
     - Explicitly document the **Prop-typeclass convention**: `Prop`-valued classes (`IsProbabilityMeasure`, `IsMarkovKernel`, `NeZero`, `Finite`) are ordinary `Form` predicates in sequent premises, converted to local instances via `haveI` inside `Interp` / rule soundness proofs.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-6 — Wrong Lean Declaration Names, Overstated `Region` Equivalence, and Non-Preorder Raw $\preceq_{\mathcal{R}}$
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md:147, 150–157, 174`; `docs/design/SPEC.md:16, 237, 242, 244`; cross-checked against `formal/core/Assumptions/{Basic,Logic}.lean`, `formal/core/Bridge/Transfer.lean`, `formal/core/Theory/Regions/{Statistics,Limits}.lean`, `formal/core/Models/Grammar/Syntax.lean`
- **Precise objection:** Multiple Lean declaration paths cited in `FOUNDATIONS.md` and `SPEC.md` do not exist in the repository; the identification of $\mathfrak{C}_A$ with `Assumptions.Region` fails whenever $\Gamma$ has free parameters; and the raw relation $\preceq_{\mathcal{R}}$ is neither a preorder nor closed under meet on $m$-bounded premise sets.
- **Counterexample / exact technical failure mode:**
  1. **Non-existent Lean names (would fail `check_lean_decls.py` & `audit_axioms.lean`):**
     - `Assumptions.Logic.Region.satisfies` (`FOUNDATIONS.md:147`) → actual: `OpenTheory.Assumptions.Region.satisfies` (`Assumptions/Logic.lean:29, 38`; there is NO `Logic` namespace).
     - `Assumptions.Logic.Holds.{mono,inter,union,pullback,mp}` (`FOUNDATIONS.md:174`, `SPEC.md:16, 237`) → actual: `OpenTheory.Assumptions.Holds.*` (`mono`/`inter` live in `Assumptions/Basic.lean:101, 106`).
     - `Bridge.Transfer.Holds.near` (`SPEC.md:242`) → actual: `OpenTheory.Bridge.Holds.near` (`Bridge/Transfer.lean:35, 230`).
     - `Theory.Regions.uniformDeviation_le` & `Theory.Regions.minimaxExcess_ge_of_sampling_eq` (`SPEC.md:244`) → actual: `OpenTheory.Regions.uniformDeviation_le` (`Theory/Regions/Statistics.lean:29, 56`) and `OpenTheory.Regions.minimaxExcess_ge_of_sampling_eq` (`Theory/Regions/Limits.lean:35, 53`).
     - `Arch.numParams_append` (`SPEC.md:243`, `FOUNDATIONS.md:175`) → actual: `OpenTheory.Grammar.Arch.numParams_append` (`Models/Grammar/Syntax.lean:35, 153, 412`).
  2. **Type mismatch in $\mathfrak{C}_A \equiv \mathrm{Region}$ (`FOUNDATIONS.md:147`):** `Assumptions.Region X Y O Θ U n` is `Set (Setting X Y O Θ U n)`. When $\Gamma = [s : \mathrm{Setting}, L : \mathbb{R}_{\ge 0}, \varepsilon : \mathbb{R}, \theta : \Theta]$, $\mathfrak{C}_A \subseteq \mathrm{Env}\ I\ \Gamma$ is a set of tuples $(s, L, \varepsilon, \theta)$, NOT a `Region` (it coincides with `Region` only on the 1-variable slice $\Gamma = [s : \mathrm{Setting}]$ with parameters fixed in `Interp` or quantified inside `Form`).
  3. **$\preceq_{\mathcal{R}}$ is not a preorder (`FOUNDATIONS.md:150–151`):** Defining $A \preceq_{\mathcal{R}} B \iff \forall b \in B, (\Gamma, A, b) \in \mathcal{R}_{\mathrm{ver}}$ on an arbitrary finite realized registry $\mathcal{R}_{\mathrm{ver}}$ fails reflexivity unless $(\Gamma, A, a) \in \mathcal{R}_{\mathrm{ver}}$ is explicitly materialized for every $A, a \in A$, and fails transitivity unless cut is exhaustively materialized. Furthermore, on $m$-bounded assumption sets $|A| \le m$ (`SPEC.md:217`), meet $[A] \sqcap [B] = [A \cup B]$ exits the bounded set whenever $|A \cup B| > m$.
- **Proposed correction with Lean 4 justification:** Fix all declaration names to their exact kernel names; state that `Region` is the 1-variable fiber `Γ = [s : Setting]` (or parameterized family `Params → Region`); define $\preceq_{\mathcal{R}}$ as the **Tier-1 deductive closure** (reflexivity + weakening + cut) of $\mathcal{R}_{\mathrm{ver}}$ on $\mathcal{P}_{\mathrm{fin}}(\mathcal{P}_k)$, noting that the $|A| \le m$ slice is an induced sub-poset rather than a meet-semilattice.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-7 — `tools/atlas/Enumerate.lean` Cannot Realistically Populate `Sig`/`Interp` or Cover `StatLean`/`SLT`
- **Severity:** `High`
- **Source location:** `docs/design/FOUNDATIONS.md:195`, `docs/design/SPEC.md:17`, `docs/design/ROADMAP.md:47` (M2.1), `docs/design/AUDIT.md:84–85`; cross-checked against `tools/atlas/Enumerate.lean` (lines 128, 358–359, 617–649, 714–768, 920–921), `tools/atlas/generate.py:151–157`, `formal/vendors/StatLean/StatLean/StatisticalLearning/Core/Defs.lean`, `formal/vendors/SLT/SLT/MatrixInfra/Perturb.lean`, `formal/core/Assumptions/Generated/TorchLayer/TorchLean.lean:21, 45`
- **Precise objection:** `SPEC.md` and `ROADMAP.md` (M2.1) treat `Enumerate.lean` as incrementally evolvable into a Signature Extractor for `Sig`/`Interp` and Tier-2 multi-premise composition rules across Mathlib, TorchLean, `StatLean`, and `SLT`. In reality, `Enumerate.lean`'s architecture is fundamentally mismatched to that task.
- **Counterexample / exact technical failure mode:**
  1. **Unary shape filters miss almost all of `StatLean` and `SLT`:** Even after expanding `roots` (`Enumerate.lean:920–921`) and lifting `m.startsWith "Mathlib." || m.startsWith "Init."` (`line 646`) and `Mathlib.Probability` (`line 359`), `predSource` (`lines 617–635`) ONLY accepts `Prop`-valued declarations whose first explicit argument is a non-dependent `α → β`, `Measure`, or `Kernel`. This skips almost every core definition in `StatLean` (`risk`, `empRisk`, `bestRisk`, `sampleLaw`, `IsERM`, `HasUniformConvergenceWith`, `IsAgnosticPACLearnerWith` — value-returning, taking `Set H`, or taking dependent `∀ n : ℕ, Sample Z n → H`) and `SLT` (`rayleighQuotient`, `spectralProjection`, `Set.SeparatedBy`, `davisKahan_spectralProjection_hdp` — taking `LinearMap` or `Set ℝ`).
  2. **Polymorphic scrapings cannot populate monomorphic `Sig`/`Interp`:** `Enumerate.lean` emits universe-polymorphic, typeclass-indexed declarations (e.g., `SatBoxIntegralHasIntegral` in `Predicate/Analysis.lean:95` with 7 typeclasses and `BoxAdditiveMap`; TorchLean's `IsLayerBatchNorm` in `TorchLayer/TorchLean.lean:45` with mid-arrow `[WellFormed]` and `IsLayerAdaptiveAvgPool` at `line 21` with dependent proof arguments `∀ i : Fin d, inSpatial.getScalar i ≠ 0`). None can become an `OpDecl`/`PredDecl` without context-specific monomorphization.
  3. **Multi-premise composition rules rejected by design:** `predEdge` (`lines 714–768`) enforces exactly ONE object hypothesis (`j?.isNone`, `line 728`) and rejects any other hypothesis mentioning the object (`if t.containsFVar x.fvarId! then return none`, `line 739`). It cannot extract `LipschitzWith.comp`, `Continuous.comp`, `measure_union_le`, or `excessRisk_le`.
  4. **Emits `foo.{u}` syntax forbidden by `lean_source.py`:** `Enumerate.lean` prints `univText` (`line 128`, `.{u_1, u_2}`), relying on `tools/atlas/generate.py:151–157` (`strip_universes`) to rewrite them into file-level `universe` commands. Any new `extract_sig.py` consuming `Enumerate.lean` without stripping `.{u}` violates `SPEC.md:23` (B5).
- **Proposed correction with Lean 4 justification:** Keep `tools/atlas/Enumerate.lean` strictly for legacy generated-atlas maintenance, and build a new **context-directed `MetaM` tool (`tools/generative/SpecializeSig.lean`)**:
  - Input: a concrete Lean context telescope `(X, Y, …, [PseudoEMetricSpace X], …)` and target library namespaces (`Mathlib`, `TorchLean`, `StatLean`, `SLT`, `OpenTheory`).
  - Mechanism: for each candidate constant/theorem, open `forallMetaTelescope`, unify carrier types against the context's finite sort table via `isDefEq`, synthesize typeclasses via `synthInstance?`, verify closedness with `Meta.check` directly on `Expr` (no fragile delaborator-to-string round-trip!), and emit both the finite `Sig` table and a Lean proof module instantiating `Interp` and multi-premise `Rule` soundness lemmas.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-8 — Direct Layer-DAG Violation: `Theory/Generative/` Importing `Bridge` and `Specs`
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §1 (lines 10, 16), §4.1 (lines 236, 242); `docs/design/ROADMAP.md:49` (M2.3); cross-checked against `tests/regression/check_layers.py:18, 32–33`
- **Precise objection:** `SPEC.md:10` claims zero changes to `check_layers.py`, yet `SPEC.md:236, 242` and `ROADMAP.md:49` require modules in layer `Theory` to import later layers `Bridge` and `Specs`.
- **Counterexample / exact technical failure mode:** `tests/regression/check_layers.py:18` enforces:
  `ORDER = ["Checks", "Foundations", "Models", "Assumptions", "Properties", "Theory", "Bridge", "Scopes", "Specs"]`
  - `SPEC.md:236, 242` puts `rule_near_transfer` (backed by `OpenTheory.Bridge.Holds.near` in `Bridge/Transfer.lean`) inside `formal/core/Theory/Generative/Rules.lean` (`Theory` = index 5, `Bridge` = index 6).
  - `ROADMAP.md:49` puts `Bridge/` and `Specs/` seed registrations inside `formal/core/Theory/Generative/SeedTheory.lean` (`Specs` = index 8).
  Running `python3 tests/regression/check_layers.py` fails immediately with:
  `[ERROR] formal/core/Theory/Generative/Rules.lean: Theory imports later layer Bridge`
  `[ERROR] formal/core/Theory/Generative/SeedTheory.lean: Theory imports later layer Specs`.
- **Proposed correction with Lean 4 justification:** Mirror the existing 9-layer DAG instead of collapsing all rules into `Theory/`:
  - `Foundations/Generative/` — AST, `size`, enumerators, `G_k = P_k` proofs, syntactic proof checker `checkDeriv`.
  - `Assumptions/Generative/` — context hierarchy, `Interp`, `checkDeriv_sound` for Tier-1 logical rules, isolation theorems.
  - `Theory/Generative/` — Tier-2 rules backed by `Foundations`..`Theory` (`LipschitzWith.comp`, `uniformDeviation_le`, `minimaxExcess_ge_of_sampling_eq`, Milestone 1 & 3).
  - `Bridge/Generative/Rules.lean` — `rule_near_transfer` (`Bridge.Transfer.Holds.near`) and bridge rules.
  - `Specs/Generative/SeedTheory.lean` — top-layer aggregator indexing `Theory`, `Bridge`, and `Specs` seeds together.
  This preserves zero changes to `lakefile.lean` and `check_layers.py`.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-9 — Conflict Between `audit_axioms.lean` (`openTargets = []`) and the Two-PR `sorry` Comparator Rule (D5)
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md:294`, `docs/design/AGENTS.reconciled.md:32, 34`; cross-checked against `verifier/backends/formal/audit_axioms.lean:12, 61–64`, `.github/workflows/verify.yml:74–75`, `.github/CODEOWNERS:7`, `verifier/backends/formal/comparator/claims.py:94, 206–233`
- **Precise objection:** `SPEC.md:294` and `AGENTS.reconciled.md:34` prescribe landing new foundational theorems in PR 1 with `sorry` and proving them in PR 2, ignoring that `verify.yml` runs `audit_axioms.lean` with `openTargets = []` on every PR.
- **Counterexample / exact technical failure mode:**
  - If PR 1 adds `theorem enumForm_mem_iff ... := by sorry`, `verify.yml:75` runs `audit_axioms.lean`, which checks `!(ax == ``sorryAx && openTargets.contains declName)` (`line 63`). With `openTargets = []`, CI **fails with `[FATAL] Unauthorized axioms detected`**.
  - Furthermore, `getAxioms` is transitive (`lines 26–29`): if `enumForm_mono` or any Milestone 1 theorem calls `enumForm_mem_iff`, EVERY transitive dependent also inherits `sorryAx` and fails `audit_axioms.lean`.
  - Workaround of adding all PR 1 names to `openTargets` forces touching `CODEOWNERS`-locked `verifier/backends/formal/audit_axioms.lean` in PR 1 AND again in PR 2, while putting `sorry` on `main`.
- **Proposed correction with Lean 4 justification:** Adopt and document the **zero-`sorry` two-PR comparator workflow** (already supported by `claims.py:94, 206–233` and `check_statement_lock.py:79–84` with zero changes to `verifier/`!):
  - **PR 1:** Land the Lean definitions and **fully proved** theorems (zero `sorry` → `audit_axioms.lean` passes with `openTargets = []`), with statement-only `\leanok` in `blueprint/src/content.tex` (NO `\leanok` inside `\begin{proof}`, so `claims.py` sets `node["proved"] = False` and does not claim them yet).
  - **PR 2:** Add `\leanok` inside `\begin{proof}` + `% proved-by:` in `content.tex` and regenerate `blueprint.json`. `claims.py` finds the theorem declared on `base`, and `lake comparator` kernel-replays it against `base`!
  - Reserve `sorry` + `openTargets` strictly for genuinely open conjectures (explicitly requiring `CODEOWNERS` review on `verifier/backends/formal/audit_axioms.lean`).
- **Recommended disposition:** `Must fix before freeze`

---

### LT-10 — `statement_gate.py --fail` Silently Checks 0 Files on Directory Args (`AGENTS.reconciled.md:50`) & Fails With False Positives on Milestone 1
- **Severity:** `Critical`
- **Source location:** `docs/design/AGENTS.reconciled.md:50`, `docs/design/SPEC.md:297`, `docs/design/ROADMAP.md:37`; cross-checked against `tests/regression/statement_gate.py:40–44, 116–127, 136–147, 157–178`
- **Precise objection:** Wiring `statement_gate.py --fail` as specified creates a silent no-op bypass when given directories, and deterministic CI failures on legitimate Milestone 1 theorems when given `.lean` files.
- **Counterexample / exact technical failure mode:**
  1. **Silent 100% bypass (`AGENTS.reconciled.md:50`):**
     ```bash
     python3 tests/regression/statement_gate.py --fail formal/core/Foundations/Generative formal/core/Assumptions/Generative formal/core/Theory/Generative
     ```
     In `statement_gate.py:159, 165`, `targets = {p.resolve() for p in args.files}` stores the **directory** paths, and `if path.resolve() not in targets: continue` compares `.lean` **file** paths against `targets`. Zero files match; the command prints `0/0 theorems flagged (0%)` and exits `0`!
  2. **Deterministic false positives when actual `.lean` files are passed:**
     - `trivial-exists` (`line 141`): `if concl.startswith("∃") and proof_lines <= 4` — flags Milestone 1's **required** non-vacuity witness (`∃ ρ, ...`) and formal countermodel (`∃ ρ, ... ∧ ¬ ...`) (`SPEC.md:250, 325`, `ROADMAP.md:34`) whenever the witness proof is concise (≤ 4 lines)!
     - `bundle` (`lines 43, 143`): `BUNDLE_NAME` matches `closure|atlas|universal_` — flags any deduction-closure theorem (`closure_sound`, `closure_mono`, `atlas_*`)!
     - `flag-compiler` (`lines 42, 44, 138`): flags ANY `rfl`/`simp`/`decide` lemma whose header mentions `Bool` (e.g., `checkTerm` soundness/simp lemmas!), and ANY theorem referencing a helper named `verify*`, `select*`, `classify*`, `compile*`, `synthesize*`!
     - `constant-def` (`line 121`): flags simple constant definitions like `def defaultBudget : Nat := 4` or identity functions `def idFn (x : X) : X := x`!
     - `toy-formula` (`lines 40, 116, 136`): flags lemmas about `ℕ → ℕ` size/budget helpers whenever `ℕ` (in `SCALAR`) is written instead of `Nat` (not in `SCALAR`)!
     - **Parser fragility (`lines 53–57, 112–127`):** `statement_gate.py` does not mask comments or string literals before `BOUNDARY` or `split_top(body, ":=")`, so a docstring mentioning `def ` or `theorem ` at column 0 truncates the declaration.
- **Proposed correction with Lean 4 justification:** In Milestone 0 (under `CODEOWNERS` on `/tests/`), patch `statement_gate.py` to: (i) expand directory arguments via `p.rglob("*.lean")`, (ii) reuse `lean_source.mask` before scanning, (iii) exempt documented non-vacuity/countermodel witness patterns or require `--fail` only after auditing false-positive rules (`closure` in `BUNDLE_NAME`, `Bool` + `rfl`/`simp`, short `∃ ρ : Env` witnesses). Until patched, do NOT require `statement_gate.py --fail` as a blocking CI gate on `Generative/`; run it in report mode.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-11 — `check_statement_lock.py` and `claims.py` Only Exempt `Assumptions/Generated/`, Breaking Regeneration of Auto-Derived Sequents
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md:16, 246, 295`, `docs/design/AGENTS.reconciled.md:34`; cross-checked against `tests/regression/check_statement_lock.py:44, 57–58`, `verifier/backends/formal/comparator/claims.py:52, 158–160`
- **Precise objection:** `SPEC.md:295` assumes auto-enumerated derived sequents enjoy the same generated-artifact exemption as `Assumptions/Generated/`, which is false in both `check_statement_lock.py` and `claims.py`, and contradicts `SPEC.md:246`.
- **Counterexample / exact technical failure mode:**
  - `check_statement_lock.py:44` hard-codes `GENERATED = "formal/core/Assumptions/Generated/"`. Any `.lean` theorem emitted under `formal/core/Theory/Generative/` is permanently locked. The next time $\Sigma_0 \to \Sigma_1$ or budget $k$ changes and auto-generated theorem names/statements regenerate, `check_statement_lock.py` fails CI.
  - Moving auto-derived sequents into `formal/core/Assumptions/Generated/` is impossible because: (a) `check_layers.py` forbids `Assumptions` from importing `Theory`/`Bridge`, and (b) `check_atlas.py` enforces that `Assumptions/Generated/` matches `tools/atlas/enumeration.json` byte-for-byte (`check_statement_lock.py:9–10`).
  - `SPEC.md:246` claims emitted derived theorems are checked by `lake comparator`, directly contradicting `SPEC.md:295` (`comparator_credited = false`, not judged by comparator) and `claims.py:52`.
- **Proposed correction with Lean 4 justification:** Resolve this together with `LT-14`: do **not** emit mutable auto-enumerated `.lean` theorems into `formal/core/Theory/Generative/`. Verify auto-derived sequents as data certificates through a locked reflective checker (`checkDeriv_sound`), and only promote curated theorems into locked Lean declarations. If generated `.lean` theory modules are ever introduced, explicitly designate `formal/core/Theory/Generated/` (namespace `OpenTheory.Theory.Generated.`), back it by a deterministic manifest check like `enumeration.json`, and update `check_statement_lock.py` + `claims.py` under `CODEOWNERS`.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-12 — Uncatalogued `lean_source.py` Parsing Bugs (`let`/`letI` in Statements, `scoped`/`local`, Equation-Style Theorems) & `audit_axioms.lean` Blind Spots
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md:21, 23`, `docs/design/AUDIT.md:137, 139` (B3, B5); cross-checked against `interfaces/mcp/opentheory_mcp/lean_source.py:13–25, 179–186, 211, 223–232`, `formal/core/Theory/Regions/Statistics.lean:79`, `verifier/backends/formal/audit_axioms.lean:39, 51–57`
- **Precise objection:** `SPEC.md:23` and `AUDIT.md` (B5) only guard against `foo.{u}`, `mutual`, and `«…»`, missing three concrete `lean_source.py` bugs that directly affect generative Lean code — plus two blind spots in `audit_axioms.lean`.
- **Counterexample / exact technical failure mode:**
  1. **Top-level `let`/`letI` in theorem statements breaks `statement_text` (LIVE repo bug):** `lean_source.py:223–232` (`top_level_assign`) stops at the FIRST `:=` at bracket depth 0. Look at `formal/core/Theory/Regions/Statistics.lean:75–81` (`catoni_pacBayes`):
     ```lean
     theorem catoni_pacBayes ... :
         letI : Fintype Θ := @Fintype.ofFinite Θ hfin
         ∀ π : Θ → ℝ, ... := by
     ```
     `top_level_assign` stops at `letI ... :=` on line 79! Everything after it (the entire conclusion!) is misclassified as the proof and **is NOT locked by `check_statement_lock.py`**! Any generative theorem using `let` or `letI` at depth 0 in its type hits the same hole.
  2. **Missing modifiers & equation-style theorems:** `lean_source.py:15` omits `scoped` and `local` (`scoped instance` / `local def` are missed or misnamed). Equation-style `theorem foo : ∀ t, P t | .var i => ...` has `top_level_assign = None`, so `statement_text` locks the entire proof body and `splice_proof` (`line 211`) fails.
  3. **`audit_axioms.lean:52, 56` blind spots:**
     - `declName.toString.startsWith "OpenTheory"` lacks the trailing dot (`"OpenTheory."`) and silently skips any declaration placed in `namespace List` / `namespace Fin` / root namespace inside `formal/core/` (unless transitively used by an `OpenTheory.*` declaration).
     - `if info.isUnsafe then continue` (`line 56`) skips unsafe declarations, and `@[implemented_by]` / `@[extern]` overrides are NOT axioms so `audit_axioms.lean` never flags them (making compiled-only evaluation untrustworthy for verification!).
- **Proposed correction with Lean 4 justification:**
  1. Add explicit style invariants for `formal/core/*/Generative/`: never put unparenthesized `let`/`letI` in theorem statements; always write `:=` on `theorem`/`lemma` (never equation-compiler style); forbid `unsafe`, `partial`, `@[implemented_by]`, and `@[extern]` in `formal/core/`; keep every helper strictly inside `namespace OpenTheory.Generative` (no `namespace List` extensions).
  2. In Milestone 0 (`CODEOWNERS`), harden `audit_axioms.lean` to import `{ module := `Checks.Budget }` (covering `Checks.{Budget,Registry,MLP,PoolRate,Bits}`), audit every constant whose defining module (`env.getModuleIdxFor?`) is a local project module (not merely string prefix `"OpenTheory"`), and fail if any `Core` module contains an `unsafe` user declaration.
- **Recommended disposition:** `Must fix before freeze`

---

### LT-13 — Critical TCB & Provenance Hole: `atlas/graph.json` Built by Untrusted Python Without Kernel-Checked Lean Alignment
- **Severity:** `Critical`
- **Source location:** `docs/design/SPEC.md` §1 (line 18), §5 (lines 255–287), §6 (lines 290–299); `docs/design/ROADMAP.md:35, 50` (M1.5, M2.4)
- **Precise objection:** `SPEC.md` delegates constructing `atlas/graph.json` — including `propositions[].lean_prop`, `assumption_sets[].consistency_status`/`consistency_lean`, `sequents[].status`, `sequents[].proof.{lean_decl, axioms, used_library_decls}`, and `counterexample` — to Python scripts (`tools/generative/{registry,deduce,views}.py`) with **no Lean kernel or `MetaM` verification** ensuring that `atlas/graph.json` actually matches the compiled `.olean` environment.
- **Counterexample / exact technical failure mode:**
  - `AUDIT.md:136` (B2) rightly flagged `check_atlas.py` for trusting a regex match for `region_lean = "statement"`. Yet `SPEC.md §5–§6` allows Python to write `status: "proved-nonvacuous"` on a sequent `(premise_ids, conclusion_id)` while pointing `proof.lean_decl` at an unrelated proved theorem (e.g., `True.intro` or a theorem with extra hidden hypotheses or a different `Interp`), or pointing `consistency_lean` at `∃ n : Nat, n = n` instead of `∃ ρ : Env I Γ, ⋀ a ∈ A, a.denote ρ`!
  - Similarly, nothing verifies that `propositions[].ast` denotes to `propositions[].lean_prop`, or that `proof.axioms[]` matches `Lean.collectAxioms`, or that `used_library_decls[]` matches `cinfo.getUsedConstantsAsSet`.
  - If `deduce.py` (Python) searches and writes `atlas/graph.json`, any bug in Python's AST-to-Lean serializer or premise tracker silently mints false `proved-nonvacuous` entries!
- **Proposed correction with Lean 4 justification:** **Remove Python from the TCB entirely.** Make a compiled Lean verifier (`tools/generative/CertifyGraph.lean`, analogous to `audit_axioms.lean` and `verifier/backends/formal/kernel_check.lean`) the **sole** authority permitted to stamp verified fields in `atlas/graph.json`:
  - **Python (`deduce.py`, `views.py`) is 100% untrusted:** `deduce.py` emits candidate certificates (`derivation_tree` or `(sequent_ast, lean_decl)` claims); `views.py` only renders treemaps/DAGs/Markdown from an already-certified `atlas/graph.json`.
  - **Lean `CertifyGraph.lean` (on compiled `.olean`s):**
    1. Reconstructs the exact Lean `RawForm`/`Form` AST from each JSON `ast`, computes `expectedType := Sequent.denote I Γ premises concl` (or witness/refutation/countermodel type) inside Lean.
    2. For **direct Lean declarations**: verifies `cinfo ← env.find? lean_decl`, checks `Meta.isDefEq cinfo.type expectedType` (or submits a kernel-checked wrapper `env.addDeclCore` witnessing `expectedType` from `lean_decl`), and extracts `axioms[]` via `collectAxioms` and `used_library_decls[]` via `cinfo.getUsedConstantsAsSet` directly from the environment.
    3. For **reflective derivations**: builds `@Eq Bool (checkDeriv sig rules deriv) true` and submits `Eq.refl true` directly to `env.addDeclCore` (bypassing parser, elaborator, and `@[implemented_by]`, exactly as `kernel_check.lean:74–78` does!), while auditing `checkDeriv_sound` and `interpSound` to the 3 standard axioms.
    4. Fails CI (`check_generative.py`) if any `proved-*`/`disproved`/`witnessed`/`refuted-inconsistent` entry in `atlas/graph.json` lacks Lean certifier verification!
- **Recommended disposition:** `Must fix before freeze`

---

### LT-14 — Unresolved Proof-Production Architecture Fork (`SPEC.md:246`) With Kernel Reduction & `noncomputable` Traps
- **Severity:** `High`
- **Source location:** `docs/design/SPEC.md` §4.1 (line 246), §6 (line 295); `docs/design/ROADMAP.md:50` (M2.4)
- **Precise objection:** `SPEC.md:246` defers the fundamental architectural choice between reflective proof checking vs. emitting `.lean` theorems, without addressing the severe Lean 4 kernel traps of each path.
- **Counterexample / exact technical failure mode:**
  1. **Reflection trap 1 (`noncomputable` contagion):** Because `Interp` over Mathlib `ℝ`, `Measure`, `Kernel` is `noncomputable` (depends on `Classical.choice`), if a reflective rule checker touches `Interp`, `Env`, or `Prop`, kernel reduction (`Eq.refl true` / `decide`) immediately gets stuck on `Classical.choice`!
  2. **Reflection trap 2 (Kernel cost of `String` ASTs):** Lean 4's kernel reduces lazily without sharing at ~1.5 µs/step (measured in this repo's own `formal/core/Checks/MLP.lean:25`). Comparing `String`-keyed `OpDecl`/`PredDecl`/`Ty` names (`SPEC.md:38–61`) inside kernel-reduced `checkDeriv` incurs massive `List Char` / `ByteArray` reduction overhead.
  3. **Emission trap (scaling & lock conflict):** Emitting concrete `.lean` `theorem`s for $10^3$–$10^5$ auto-derived sequents causes `lake build` elaboration bottlenecks, collides with `check_statement_lock.py` (`LT-11`), and contradicts `SPEC.md:295` (`comparator_credited = false`).
- **Proposed correction with Lean 4 justification:** Freeze the hybrid split explicitly in `SPEC.md v1`:
  - **Bulk auto-derived sequents → Purely syntactic computable reflective checker (`checkDeriv`):** Operates solely on `Nat`/`Fin`-indexed `Sig`, `RawForm`, and `RuleId` (zero `String` comparisons in the hot path, zero dependence on `noncomputable Interp` — can even live in `Foundations/Generative/` or core-only `Checks/`!). Backed by ONE locked, comparator-checked soundness theorem `checkDeriv_sound` + per-context `InterpSound` theorems (`Theory/Generative/Rules.lean`). Verified by direct kernel reduction (`env.addDeclCore` with `Eq.refl true`).
  - **Foundational theorems, witnesses, countermodels & promoted research theorems → Handwritten `.lean` declarations:** Checked by `lake build`, `audit_axioms.lean`, and the zero-`sorry` two-PR `lake comparator` workflow (`LT-9`).
- **Recommended disposition:** `Must fix before freeze`

---

### LT-15 — `plausible` Counterexample Search Cannot Execute on `noncomputable` Real / Measure-Theoretic Semantics
- **Severity:** `Medium`
- **Source location:** `docs/design/SPEC.md:251`, `docs/design/ROADMAP.md:50` (M2.4), `docs/design/AUDIT.md:87`
- **Precise objection:** `SPEC.md:251` proposes using `plausible` to generate `counterexample-candidate` witnesses over `Form.denote`, overlooking that `Plausible` only supports computable `SampleableExt` types and `Decidable` predicates.
- **Counterexample / exact technical failure mode:**
  - Invoking `plausible` on a goal mentioning `ℝ`, `NNReal`, `ENNReal`, `Measure X`, `Kernel X Y`, `LipschitzWith L f`, `Continuous f`, or `Setting.risk` immediately fails typeclass synthesis (`failed to synthesize Decidable ...` / `failed to synthesize SampleableExt ...`).
  - Furthermore, falsifying a sequent `(A, C)` in a finite computable proxy interpretation `I_fin` (e.g., `Fin 3` with discrete metric) only refutes **universal validity across all models of `Sig`** — it does NOT refute `(A, C)` in a specific target interpretation `I_real` (e.g., over `ℝ` or `ZMod p`) unless the finite model embeds into `I_real`!
- **Proposed correction with Lean 4 justification:** Clarify in `SPEC.md v1` that `plausible` runs strictly on (a) finite computable domains (e.g., `ZMod p` in Milestone 3, finite discrete spaces `Fin m`, `ℚ`-valued metrics/PMFs), or (b) signature-level universal-validity filtering over finite models. Require an explicit kernel-checked Lean witness `∃ ρ : Env I Γ, (⋀ a ∈ A, a.denote ρ) ∧ ¬ C.denote ρ` in the **actual** target interpretation `I` before promoting any candidate to `disproved`.
- **Recommended disposition:** `Clarify in v1`

---

### LT-16 — `Core` Not a Default Build Target & Missing Transitive-Import Reachability Check
- **Severity:** `Medium`
- **Source location:** `docs/design/SPEC.md:19`, `docs/design/AUDIT.md:73, 137` (B3), `docs/design/ROADMAP.md:17, 19` (M0.2, M0.4); cross-checked against `lakefile.lean:11–23`, `formal/OpenTheory.lean`, `tests/regression/check_layers.py`
- **Precise objection:** `SPEC.md:19` relies on manual discipline to import every new module into `formal/OpenTheory.lean`, despite `lakefile.lean` already demonstrating how easily modules get silently dropped from both `lake build` and `audit_axioms.lean` (the exact root cause of bug B3 on `Checks.{Budget,MLP,Registry}`).
- **Counterexample / exact technical failure mode:** In `lakefile.lean:11–23`, `@[default_target]` applies ONLY to `«OpenTheory»` and `«CertifiedDigits»`, NOT `«Core»`. Any newly added file under `formal/core/{Foundations,Assumptions,Theory}/Generative/*.lean` that is omitted from `formal/OpenTheory.lean` will silently be skipped by both `lake build` and `audit_axioms.lean` (while still passing `check_layers.py` and `check_lean_decls.py`!).
- **Proposed correction with Lean 4 justification:** Extend `tests/regression/check_layers.py` (in Milestone 0, under `CODEOWNERS`) with a transitive-import reachability check asserting that **every** `.lean` file in `formal/core/` is transitively imported by `formal/OpenTheory.lean` (and include `Checks.Budget` in `formal/OpenTheory.lean` so `Checks.*` is covered by both `lake build` and `audit_axioms.lean`). This turns `SPEC.md:19` from a manual convention into a mechanical CI invariant.
- **Recommended disposition:** `Clarify in v1`

---

## Concrete Recommended Lean 4 Blueprint for `SPEC.md v1` (§2 Core)

To make Milestone 1 genuinely watertight and cleanly elaborable on Lean 4.35 with zero `sorry`s, zero `mutual`, zero `HEq` pain, and fast kernel reflection:

```lean
namespace OpenTheory.Generative

inductive Ty (nSorts : Nat) where
  | base (i : Fin nSorts)
  | prod (a b : Ty nSorts)
  | arrow (a b : Ty nSorts)
  | set (a : Ty nSorts)        -- enables compositional Measure events `{x | φ x}`
  deriving DecidableEq, Repr

structure OpDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  retTy : Ty nSorts
  extraCost : Nat              -- cost := extraCost + 1 (always ≥ 1, no Prop field!)
  deriving DecidableEq, Repr

structure PredDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  extraCost : Nat
  deriving DecidableEq, Repr

structure Sig where
  baseSorts : List String
  ops : List (OpDecl baseSorts.length)
  preds : List (PredDecl baseSorts.length)
  quantTys : List (Ty baseSorts.length)
  eqTys : List (Ty baseSorts.length)
  deriving DecidableEq, Repr   -- ZERO Prop fields! `Sig.WF` is a separate `Prop`.

-- Extrinsic canonical de Bruijn AST (no `mutual`, no dependent indices, instant DecidableEq/Repr/JSON)
-- Curried op/pred application (or explicit `ArgList` non-nested) avoids nested `List` deriving issues:
inductive RawTerm (nSorts : Nat) where
  | var (idx : Nat)
  | op (opIdx : Nat)           -- applied to args via `app`, or fixed `RawArgs`
  | app (argTy : Ty nSorts) (f x : RawTerm nSorts)
  | lam (argTy : Ty nSorts) (body : RawTerm nSorts)
  | pair (x y : RawTerm nSorts)
  | fst (sndTy : Ty nSorts) (p : RawTerm nSorts)
  | snd (fstTy : Ty nSorts) (p : RawTerm nSorts)
  deriving DecidableEq, Repr
```
(If set comprehension `sep : RawForm nSorts → RawTerm nSorts` is included in M1, represent `RawTerm`/`RawForm` inside a single `Bool`-indexed or non-mutual unified `RawExpr (nSorts : Nat)` with a `SortKind := term | form` tag — zero `mutual`, instant `deriving DecidableEq, Repr`, exact-size `enumExprExact` with well-founded `termination_by s` giving `Nodup` and prefix monotonicity `<+:`, and `Interp.{u}` mapping `Fin nSorts → Type u` so `Arch : Type 1` is representable!)

---

## Summary of Freeze-Blocking Prerequisites (Must Resolve Before v1 Freeze)

1. **Fix `SPEC.md §2` Lean definitions** (`LT-1`–`LT-4`): rename `Σ`, switch to `Fin nSorts`-indexed `Ty`, drop `Prop` fields from `Sig`/`OpDecl`/`PredDecl`, eliminate `mutual`, choose extrinsic canonical `RawExpr` + decidable typing (or `Var`-indexed intrinsic + `erase_injective`), and replace the false structural-termination claim with exact-size well-founded enumerators giving `Nodup` and `<+:`.
2. **Fix the Dependent-Type Semantics Architecture** (`LT-5`, `LT-6`): explicitly bridge `Type 1` (`Arch`), value-dependent types (`Setting ... n`, `ZMod p`, `Tensor ℝ [d]`) via DML-style indexed types in $\mathcal{G}_1$, set comprehension for probability events, `Prop`-class premise convention, and fix all misnamed Lean declarations & the raw $\preceq_{\mathcal{R}}$ preorder definition.
3. **Fix Metaprogramming & CI Gate Collisions** (`LT-7`–`LT-12`): replace `Enumerate.lean` extension with a context-directed `MetaM` specializer; split generative rule files across `Theory`/`Bridge`/`Specs` layers (`check_layers.py`); document the zero-`sorry` two-PR comparator protocol (`audit_axioms.lean` `openTargets = []`); fix `statement_gate.py` directory/false-positive bugs before gating; resolve `check_statement_lock.py` + `claims.py` `GENERATED` scope; guard against `lean_source.py`'s `let`/`letI` bug.
4. **Close the TCB / Provenance Gap** (`LT-13`, `LT-14`): commit to a purely syntactic `Nat`/`Fin`-indexed computable `checkDeriv` + locked `checkDeriv_sound` for bulk derivations, and make a Lean `.olean` certifier (`CertifyGraph.lean`) the sole authority stamping verified statuses, axioms, and witnesses into `atlas/graph.json`.
