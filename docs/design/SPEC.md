# OpenTheory Formal & Technical Specification (`SPEC.md`)

**Status:** Specification v1.0 (Approved & Active) · **Date:** 2026-12-02  
**Companion documents:** [`FOUNDATIONS.md`](FOUNDATIONS.md), [`AUDIT.md`](AUDIT.md), [`ROADMAP.md`](ROADMAP.md), [`AGENTS.reconciled.md`](AGENTS.reconciled.md), [`RECONCILIATION.md`](RECONCILIATION.md).

---

## 1. Module Architecture Mirrored onto Existing 9-Layer DAG

> **Architecture Pivot (2026-12-02 — Native Lean + Extensible Templates + Frontier/Bracket Map for M2–M5):** Milestone 1's deep-embedded mini-logic (`RawNode`, `enumFormExact`, `checkDeriv`, `InterpretedSig`) is **kept frozen and intact** as OpenTheory's formal-logic and bijection-invariance isolation foundation. For **Milestones 2–5 (Deep Learning & Statistical Learning Theory)**, do **NOT** translate ML concepts into `RawNode` de Bruijn ASTs. Instead, Lean 4 + Mathlib *is* the logic and proof language: assumptions are native Lean predicates (jointly-measurable `WellPosedSetting` with `isProbabilityMeasure_learningLaw`, `Models.Grammar.Arch` composition + preservation laws, sibling L3 contexts, Mathlib/TorchLean/`StatLean`/`SLT`/Hironaka), theorem zones emerge mechanically from Lean target symbols/observables via extensible templates (never hard-coded to `T1`–`T6`), compressed via **Frontier Tracking** (proved ceilings, disproved floors, zoomable open frontier) and quantitative **`[L_R, U_R]` sharp-rate brackets**. `tools/generative/SpecializeSig.lean` extracts exact Lean `Expr` typeclass/hypothesis guards inside an isolated abstract `LocalContext` with argument-preserving canonical `prop_id`s, and `tools/generative/CertifyGraph.lean` certifies both frozen M1 reflective derivations and native Lean declarations/DAG compositions directly via `env.addDeclCore` + `Meta.isDefEq` alignment (0% Python TCB) into `atlas/graph.json`, feeding 3 linked views (`Assumption Space`, `Theorem Space`, `Bridge`) plus an **Audit toggle**.

To preserve **zero changes to `lakefile.lean` and `check_layers.py`'s layer order** (`Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs`), the generative engine **mirrors the existing 9-layer DAG** rather than collapsing `Bridge`/`Specs` imports into `Theory/`:

| Responsibility | Target Path in Existing Repo | Existing Layer | Notes |
| --- | --- | --- | --- |
| **M1 (frozen foundation):** Closed grammar AST (`Ty`, `StructDecl`, `Sig`, `RawNode`), decidable typing, exact-size enumerators ($G_{k,b} = \mathcal{P}_{k,b}$), de Bruijn `rename`/`subst0`, reflective checker `checkDeriv`. **M2–M5 (native Lean):** Probability foundations (`TotalVariation`, `Pinsker`, `Wasserstein` reusing Mathlib `InformationTheory.klDiv` & `SignedMeasure.totalVariation`) | `formal/core/Foundations/Generative/*.lean` *(frozen M1)*; `formal/core/Foundations/Probability/{TotalVariation,Pinsker,Wasserstein}.lean` *(active native Lean)* | `Foundations` | Keep M1 files intact without extending `RawNode` for DL; write M2–M5 math directly in native Lean/Mathlib |
| **M1 (frozen):** Structural extension DAG, `InterpretedSig.{u}`, `CtxModels`, `Isolation`, `Tier1Sound`, `InitialSig`. **M2–M5 (active native Lean):** `WellPosedSetting`/`ennRisk`, guarded primitives, additive sibling L3 contexts closing COLT misfits (`Contexts.lean`), TorchLean `Optimizers.lean` wrapper, `Instances/RelabelledModularAddition.lean` | `formal/core/Assumptions/Generative/{Semantics,Isolation,Tier1Sound,InitialSig}.lean` *(frozen M1)*; `Assumptions/Generative/{WellPosed,Contexts,Optimizers}.lean` & `Assumptions/Instances/RelabelledModularAddition.lean` *(active native Lean)* | `Assumptions` | Reuses `Assumptions.*`, `Models.Grammar`, and `Foundations/Optimization/Optimizers` without editing any locked declaration |
| **M1 (frozen):** `Rules`, `Milestone1`. **M2–M5 (active native Lean):** Native Lean `Witnesses`, `Countermodels`, Milestone 3 (`FiniteWithoutReplacement`, `RelabelledModAdd`, `RelabelledModAddNeural`) | `formal/core/Theory/Generative/{Rules,Milestone1}.lean` *(frozen M1)*; `Theory/Generative/{Witnesses,Countermodels,FiniteWithoutReplacement,RelabelledModAdd,RelabelledModAddNeural}.lean` *(active native Lean)* | `Theory` | Native Mathlib/OpenTheory proofs; imports only `Foundations`..`Theory` (never `Bridge` or `Specs`!) |
| Bridge-backed Tier-2 rules (`OpenTheory.Bridge.Holds.near` fixed-parameter transfer), systematic Bridge registry (`Registry.lean`), and $\pi$-invariant `GroupLawTester.lean` | `formal/core/Bridge/Generative/{Rules,Registry,GroupLawTester}.lean` | `Bridge` | Respects `Theory < Bridge` layer order |
| Top-layer seed aggregator indexing frozen M1 + native Lean `Theory`, `Bridge`, `Specs` declarations and systematic claim templates | `formal/core/Specs/Generative/SeedTheory.lean` | `Specs` | Top layer (`Specs`), permitted to import `Theory`, `Bridge`, and `Specs` |
| Native Lean `MetaM` proposition, claim-template & multi-premise rule extractor (operating directly on Lean `Expr`) | `tools/generative/SpecializeSig.lean` | `tools/` | Captures exact `req_typeclasses` & side-condition hypotheses directly from Lean `Expr` inside an isolated abstract `LocalContext` (`forallMetaTelescope`, `isDefEq`, `synthInstance?`, `Meta.check`) with argument-preserving canonical `prop_id`s |
| **Lean `.olean` Graph Certifier (SOLE TCB authority for `atlas/graph.json`)** | `tools/generative/CertifyGraph.lean` | `tools/` | Certifies frozen M1 reflective/direct items AND native Lean declarations/DAG compositions directly via `env.addDeclCore` + `Meta.isDefEq` alignment, stamping `lean_prop`, `axioms[]`, `used_library_decls[]`, Frontier records, `[L_R, U_R]` sharp brackets, and composition recipes |
| Untrusted lattice/frontier search orchestrator, 3-view + Audit projector, regression suite | `tools/generative/{deduce,views}.py` + `tests/regression/check_generative.py` | `tools/`, `tests/` | **100% outside the TCB** — computes Frontier boundaries, `[L_R, U_R]` brackets, and DAG composition recipes on canonical M1 & native Lean prop IDs, rendering deterministic tag-invariant views + Audit toggle |
| Transitive root import (mechanically enforced by `check_layers.py` reachability check) | `formal/OpenTheory.lean` | Root | Every `.lean` module under `formal/core/` MUST be transitively imported here so `lake build` and `audit_axioms.lean` cover it |

### Mandatory Lean 4.35 Coding & Parser Safety Invariants (`formal/core/*/Generative/`)
1. **Namespace rule:** Every declaration MUST live strictly inside `namespace OpenTheory.Generative` (never `namespace List` / `namespace Fin` / root namespace).
2. **Parser & lock safety (B5 + `LT-12`):** Until `interfaces/mcp/opentheory_mcp/lean_source.py` is upgraded, declarations MUST NOT use:
   - `Σ` as a variable/parameter identifier (reserved Lean 4 `Sigma` keyword — always use `sig`),
   - explicit universe-level syntax `foo.{u}` (use file-level `universe u`),
   - `mutual ... end` blocks (`end` pops `namespace` in `lean_source.py` and `check_lean_decls.py`),
   - guillemet `«…»` identifiers,
   - unparenthesized top-level `let` / `letI` inside theorem statements (`top_level_assign` stops at the first depth-0 `:=`),
   - equation-compiler style `theorem foo : ... | pat => ...` (always write explicit `:= by` / `:= ...`),
   - `scoped` or `local` modifiers on locked declarations.
3. **Kernel integrity:** Strictly forbid `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, and `native_decide` anywhere in `formal/core/`.

---

## 2. Formal Grammar $\mathcal{G}$, Encodings, and Complexity Budgets

### 2.1 Plain Computable Signature `Sig` (Zero `Prop` Fields) & Sort-Indexed Capabilities

To guarantee clean `deriving DecidableEq, Repr`, fast `Nat`/`Fin`-indexed kernel reflection (zero `String` comparisons in the hot path), zero ghost sorts, and real syntactic isolation across the structural extension DAG:

```lean
namespace OpenTheory.Generative

/-- Base + compound types indexed intrinsically by `Fin nSorts` (zero ghost sorts!). -/
inductive Ty (nSorts : Nat) where
  | base  (i : Fin nSorts)
  | prod  (a b : Ty nSorts)
  | arrow (a b : Ty nSorts)
  | set   (a : Ty nSorts)       -- enables compositional Measure events `{x | φ x}`
  deriving DecidableEq, Repr

/-- Explicit mathematical capability kinds declared in contexts. -/
inductive StructKind where
  | nonempty | topological | metric | measurable | borel
  | measurableSingleton | probSpace | costModel | group | normed
  | paramScaling | initLaw | evalMetric | flowDynamics | singular | whiteBoxRep | oracleClass
  deriving DecidableEq, Repr

/-- Sort-indexed capability requirement (e.g., `Metric [X]` vs `Metric [Z]`). -/
structure StructDecl (nSorts : Nat) where
  kind : StructKind
  targetSorts : List (Ty nSorts)
  deriving DecidableEq, Repr

structure OpDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  retTy : Ty nSorts
  extraCost : Nat                        -- definitional `cost := extraCost + 1 ≥ 1` (zero Prop field!)
  reqStructs : List (StructDecl nSorts)  -- required capabilities active in Γ
  deriving DecidableEq, Repr

def OpDecl.cost {n : Nat} (d : OpDecl n) : Nat := d.extraCost + 1

structure PredDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  extraCost : Nat
  reqStructs : List (StructDecl nSorts)
  deriving DecidableEq, Repr

def PredDecl.cost {n : Nat} (d : PredDecl n) : Nat := d.extraCost + 1

/-- Plain computable signature data (zero Prop fields → instant DecidableEq, Repr, JSON). -/
structure Sig where
  baseSorts : List String                -- e.g., ["X", "Y", "Z", "Nat", "Real", "NNReal", "ENNReal"]
  ops : List (OpDecl baseSorts.length)   -- includes finite budgeted literals, coercions, eval/comp
  preds : List (PredDecl baseSorts.length)
  quantTys : List (Ty baseSorts.length)  -- explicit finite pool of quantifiable types
  eqTys : List (Ty baseSorts.length)     -- explicit finite pool of types permitting `=`
  sepTys : List (Ty baseSorts.length)    -- explicit finite pool of types permitting `{x : τ | φ}`
  deriving DecidableEq, Repr

/-- Well-formedness invariants live in a separate Prop structure. -/
structure Sig.WF (sig : Sig) : Prop where
  nodup_base  : sig.baseSorts.Nodup
  nodup_ops   : (sig.ops.map OpDecl.id).Nodup
  nodup_preds : (sig.preds.map PredDecl.id).Nodup
  nodup_quant : sig.quantTys.Nodup
  nodup_eq    : sig.eqTys.Nodup
  nodup_sep   : sig.sepTys.Nodup
```

**Base-sort scalar discipline:** `Nat`, `Real` ($\mathbb{R}$), `NNReal` ($\mathbb{R}_{\ge 0}$, required for `LipschitzWith`), `ENNReal` ($\mathbb{R}_{\ge 0}^\infty$, required for `Measure`, `ennRisk`, `InformationTheory.klDiv`, `taskDist`), and `UnitInterval` ($[0,1]$) are distinct base sorts connected by explicit coercion `OpDecl`s (`nnrealToReal`, `ofReal`), eliminating negative-number clamping errors.

### 2.2 Frozen M1 $\mathcal{G}_0$ vs. Active M2–M5 Native Lean + Systematic Claim Templates

- **$\mathcal{G}_0$ (Milestone 1 — FROZEN):** Fixed-sort monomorphic `Ty nSorts` (`base`, `prod`, `arrow`, `set`) with finite sort-indexed operator schemas and `RawNode` exact-size enumeration ($G_{k,b} = \mathcal{P}_{k,b}$). Kept intact as the formal-logic/isolation foundation; **do NOT build $\mathcal{G}_1$ DML AST plumbing or translate Deep Learning into `RawNode`**.
- **Native Lean + Systematic Templates (Milestones 2–5 — ACTIVE):**
  - **Assumption vocabulary:** Real native Lean predicates on `Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`, `WellPosedSetting`, and sibling L3 contexts (`Contexts.lean`), reusing Mathlib, TorchLean, Hironaka, `StatLean`, and `SLT` directly.
  - **Systematic claim templates:** Predefined native Lean claim templates over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`) crossed systematically with assumption regions.
  - **`MetaM` extraction (`SpecializeSig.lean`):** Directly inspects Lean `Expr` telescopes (`forallMetaTelescope`, `isDefEq`, `synthInstance?`, `Meta.check`) across all existing OpenTheory theorems and pinned libraries to emit canonical native proposition IDs, guarded multi-premise rules `(req_typeclasses, premises, conclusion, lean_rule_decl)`, and template instances without string round-trips.
  - **Domain-specific syntax exception:** Deep ASTs remain strictly where syntax *is* the mathematical object (such as `Models.Grammar.Arch` and `ot_kernel` certificates).

### 2.3 Two-Sided de Bruijn Contexts & Structural Extension DAG

To preserve every de Bruijn index across context extensions $\Gamma \triangleleft \Delta$ even under arbitrary nested quantifiers and set comprehensions:
- A context `Γ` splits cleanly into:
  - `freeVars : List (Ty sig.nSorts)` — **free telescope growing on the right** (`freeVars ++ Δ.addedVars`), oldest free variable at index `0`,
  - `boundVars : List (Ty sig.nSorts)` — **local binder stack growing on the left** (`τ :: boundVars`), innermost bound variable at index `0`,
  - `activeStructs : List (StructDecl sig.nSorts)` — **explicit active sort-indexed structures**.
- Combined variable lookup indexes into `boundVars ++ freeVars`. Appending `Δ.addedVars` to `freeVars` gives `(B ++ Γ_free) ++ Δ = B ++ (Γ_free ++ Δ)`, **provably preserving every variable index without shifting**!

```lean
structure Ctx (sig : Sig) where
  id : String
  freeVars : List (String × Ty sig.nSorts)      -- grows on the right (index invariant!)
  activeStructs : List (StructDecl sig.nSorts)  -- sort-indexed capabilities active in Γ
  parentIds : List String                       -- DAG parents (supports multi-parent joins!)
  deriving DecidableEq, Repr

structure CtxExtension (sig : Sig) where
  reqStructs : List (StructDecl sig.nSorts)     -- prerequisites that MUST exist in parent(s)
  addedVars : List (String × Ty sig.nSorts)     -- appended on the right to freeVars
  addedStructs : List (StructDecl sig.nSorts)   -- capabilities unlocked by this extension
  deriving DecidableEq, Repr
```

**Structural Extension DAG (Milestone 1):** Rooted at $\Gamma_{\mathrm{bare}}$ (`baseSorts = ["X", "Y", "Z", "NNReal", "ENNReal", "Real", "Nat"]`, `freeVars = [f : X → Y, g : Y → Z, x : X]`, `activeStructs = []`):
- Orthogonal branches: $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{top}} \triangleleft \Gamma_{\mathrm{metric}}$, $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{meas}} \triangleleft \Gamma_{\mathrm{prob}}$, $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{cost}}$, $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{group}}$.
- Explicit compatibility joins: $\Gamma_{\mathrm{metric}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{prob}}$ (adds `[BorelSpace X, BorelSpace Y]`, unlocking `Continuous → Measurable`!), $\Gamma_{\mathrm{prob}} \vee \Gamma_{\mathrm{cost}}$.
- **Dual Isolation Theorems (proved in Lean in Milestone 1):**
  1. *Syntactic isolation:* Any `OpDecl`/`PredDecl` whose `reqStructs ⊄ Γ.activeStructs` fails `checkTerm`/`checkForm` and NEVER appears in `enumForm sig Γ k b`. (In $\Gamma_{\mathrm{bare}}$, valid terms over `[f, g, x]` are `x, f, g, eval(f, x), eval(g, eval(f, x)), comp(g, f)` and equalities — `Continuous`, `LipschitzWith`, `Measurable`, `Risk`, and `Cost` are unformable!)
  2. *Semantic isolation (automorphism invariance):* For every `φ` well-formed in $\Gamma_{\mathrm{bare}}$ and every triple of bijections $e_X : X \simeq X'$, $e_Y : Y \simeq Y'$, $e_Z : Z \simeq Z'$, `φ.denote` is invariant under transport along $(e_X, e_Y, e_Z)$ — proving that `Continuous`, `LipschitzWith`, and `Measurable` are **semantically undefinable** in $\Gamma_{\mathrm{bare}}$.

### 2.4 Extrinsic Canonical AST (`RawNode`) & Decidable Typing (Zero `mutual`, Zero `HEq`)

To eliminate `mutual` blocks (B5 / `LT-2`), eliminate GADT `DecidableEq`/`HEq` cast failures (`LT-3`), enable compositional set comprehension `sep` (`LT-5`), and keep reflective checking fast (`LT-14`), $\mathcal{G}_0$ uses ONE plain unindexed inductive `RawNode (nSorts : Nat)`:

```lean
/-- Single non-mutual canonical de Bruijn AST covering terms, arg spines, and formulas. -/
inductive RawNode (nSorts : Nat) where
  -- Terms
  | var     (idx : Nat)
  | op      (opIdx : Nat) (args : RawNode nSorts)   -- `args` must be an arg-spine (`argNil`/`argCons`)
  | sep     (elemTy : Ty nSorts) (body : RawNode nSorts) -- `{x : elemTy | body}` : `Ty.set elemTy`
  -- Argument spines (non-mutual, zero nested `List`!)
  | argNil
  | argCons (head tail : RawNode nSorts)
  -- Atomic/relational formulas (boolDepth = 0)
  | eq      (ty : Ty nSorts) (lhs rhs : RawNode nSorts)
  | pred    (predIdx : Nat) (args : RawNode nSorts)
  -- Boolean & quantifier formulas (increment boolDepth by 1)
  | top
  | bot
  | not     (φ : RawNode nSorts)
  | and     (φ ψ : RawNode nSorts)
  | or      (φ ψ : RawNode nSorts)
  | imp     (φ ψ : RawNode nSorts)
  | iff     (φ ψ : RawNode nSorts)
  | all     (ty : Ty nSorts) (body : RawNode nSorts)
  | ex      (ty : Ty nSorts) (body : RawNode nSorts)
  deriving DecidableEq, Repr
```

**Decidable typing & equivalence to inductive typing judgments:**
- Define computable checkers `checkTerm (sig : Sig) (structs : List (StructDecl sig.nSorts)) (envTys : List (Ty sig.nSorts)) (t : RawNode sig.nSorts) (τ : Ty sig.nSorts) : Bool`, `checkArgs ... (ts : List (Ty sig.nSorts)) : Bool`, and `checkForm ... : Bool` verifying:
  - `var idx`: `envTys[idx]? = some τ`,
  - `op opIdx args`: `sig.ops[opIdx]? = some d`, `d.reqStructs ⊆ structs`, `d.retTy = τ`, and `checkArgs args d.argTys`,
  - `sep elemTy body`: `τ = .set elemTy`, `elemTy ∈ sig.sepTys`, and `checkForm (elemTy :: envTys) body`,
  - `eq ty l r`: `ty ∈ sig.eqTys` and `checkTerm l ty` and `checkTerm r ty`,
  - `pred predIdx args`: `sig.preds[predIdx]? = some d`, `d.reqStructs ⊆ structs`, and `checkArgs args d.argTys`,
  - `all ty body` / `ex ty body`: `ty ∈ sig.quantTys` and `checkForm (ty :: envTys) body`.
- Prove exact equivalence theorems: `checkTerm ... = true ↔ HasType ...` and `checkForm ... = true ↔ FormWF ...`.

### 2.5 Strictly Positive `size`, Stratification Budget `boolDepth`, and Exact-Size Enumerators

Every node constructor has strictly positive size (except `argNil` of size `0`, since every `op`/`pred` adds `d.cost ≥ 1`):
- `tySize (.base _) = 1`, `tySize (.prod a b) = 1 + tySize a + tySize b`, `tySize (.arrow a b) = 1 + tySize a + tySize b`, `tySize (.set a) = 1 + tySize a`.
- `nodeSize sig`:
  - `var _` $\mapsto 1$, `argNil` $\mapsto 0$, `argCons h t` $\mapsto \mathrm{nodeSize}\ h + \mathrm{nodeSize}\ t$,
  - `op i args` $\mapsto d.\mathrm{cost} + \mathrm{nodeSize}\ \mathrm{args}$ (with $d.\mathrm{cost} = d.\mathrm{extraCost} + 1 \ge 1$),
  - `sep τ body` $\mapsto 1 + \mathrm{nodeSize}\ \mathrm{body}$ (`τ` ranges over finite `sig.sepTys`),
  - `eq τ l r` $\mapsto 1 + \mathrm{nodeSize}\ l + \mathrm{nodeSize}\ r$ (`τ` ranges over finite `sig.eqTys`),
  - `pred i args` $\mapsto d.\mathrm{cost} + \mathrm{nodeSize}\ \mathrm{args}$,
  - `top`, `bot` $\mapsto 1$, `not φ` $\mapsto 1 + \mathrm{nodeSize}\ \varphi$, `and`/`or`/`imp`/`iff φ ψ` $\mapsto 1 + \mathrm{nodeSize}\ \varphi + \mathrm{nodeSize}\ \psi$, `all`/`ex τ body` $\mapsto 1 + \mathrm{nodeSize}\ \mathrm{body}$ (`τ` ranges over finite `sig.quantTys`).
- `boolDepth` (anti-tautology stratification, `DL-1`): `0` for `eq`, `pred`, `var`, `argNil`; `max` across arguments for `op`/`argCons`; `boolDepth body` for `sep`; `1` for `top`/`bot`; `1 + boolDepth φ` for `not`/`all`/`ex`; `1 + max (boolDepth φ) (boolDepth ψ)` for `and`/`or`/`imp`/`iff`.
  - Setting $b = 0$ enumerates the pure **atomic/relational proposition space** $\mathcal{P}_k^{\mathrm{atom}}$ (zero boolean tautology blowup!); $b \ge 1$ enumerates bounded first-order formulas up to connective nesting $b$.

**Well-founded exact-size enumeration (`LT-4`, `ML-4`):**
Define exact-size enumerators `enumTermExact`, `enumArgsExact`, `enumFormExact` parameterized by **exact** `(s : Nat)` and **exact** `(b : Nat)` using well-founded recursion `termination_by (s, goalRank)` with `List.finRange` + `decreasing_by omega`. Define cumulative enumeration as disjoint flatMap over exact buckets:
```lean
def enumForm (sig : Sig) (Γ : Ctx sig) (k b : Nat) : List (RawNode sig.nSorts) :=
  (List.range (k + 1)).flatMap fun s =>
    (List.range (b + 1)).flatMap fun d =>
      enumFormExact sig Γ.activeStructs (Γ.freeVars.map Prod.snd) s d
```

### 2.6 Formal Enumeration & Monotonicity Theorem Obligations (Zero `sorry`s)

All of the following theorems MUST be proved in `Foundations/Generative/Soundness.lean` (zero `sorry`s, 3 standard axioms):
```lean
theorem enumFormExact_mem_iff (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (s d : Nat) (φ : RawNode sig.nSorts) :
    φ ∈ enumFormExact sig Γ.activeStructs (Γ.freeVars.map Prod.snd) s d ↔
      FormWF sig Γ.activeStructs (Γ.freeVars.map Prod.snd) φ ∧
      nodeSize sig φ = s ∧ boolDepth φ = d

theorem enumFormExact_nodup (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (s d : Nat) :
    (enumFormExact sig Γ.activeStructs (Γ.freeVars.map Prod.snd) s d).Nodup

theorem enumForm_mem_iff (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (k b : Nat) (φ : RawNode sig.nSorts) :
    φ ∈ enumForm sig Γ k b ↔
      FormWF sig Γ.activeStructs (Γ.freeVars.map Prod.snd) φ ∧
      nodeSize sig φ ≤ k ∧ boolDepth φ ≤ b

theorem enumForm_nodup (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (k b : Nat) :
    (enumForm sig Γ k b).Nodup

theorem enumForm_prefix_mono (sig : Sig) (Γ : Ctx sig) {k₁ k₂ b : Nat} (hk : k₁ ≤ k₂) :
    enumForm sig Γ k₁ b <+: enumForm sig Γ k₂ b
```
Plus the inductive companion lemmas (`enumTermExact_mem_iff`, `enumTermExact_nodup`, `enumArgsExact_mem_iff`, `enumArgsExact_nodup`), `SubSig` monotonicity (`liftNode_injective`, `liftNode_size`, `liftNode_enum`, `liftNode_denote`), and context weakening (`weakenNode_size`, `weakenNode_enum`, `weakenNode_denote`).

### 2.7 Universe-Polymorphic Semantics `InterpretedSig.{u}` & `CtxModels`

```lean
structure InterpretedSig.{u} (sig : Sig) where
  tyVal   : Fin sig.nSorts → Type u        -- supports Type 0 AND Type 1 (e.g., `Models.Grammar.Arch`)!
  opVal   : (i : Fin sig.ops.length) → ... -- Fin-indexed (no List.Mem matching!)
  predVal : (i : Fin sig.preds.length) → ...
```
- `Ty.denote I (.set a) := Set (Ty.denote I a)` so `RawNode.sep` denotes literally `{x : τ.denote I | φ.denote (x :: ρ)}`.
- **`CtxModels (Γ : Ctx sig) : Type (u + 1)`** packages all interpretations `I : InterpretedSig.{u} sig` instantiated from the exact Lean types and data-carrying typeclasses declared in `Γ.activeStructs` (e.g., `BareCtx.{u}` carries ONLY `(X Y Z : Type u)` with zero typeclasses; `MetricCtx` extends `BareCtx` with `[PseudoEMetricSpace X] ...`; `BorelProbCtx` joins `MetricCtx` and `MeasCtx` with `[BorelSpace X]`).
- **`Prop`-typeclass convention (`LT-5`):** `Prop`-valued typeclasses (`IsProbabilityMeasure`, `IsMarkovKernel`, `NeZero`, `Finite`, `Nonempty`) are ordinary `Form` premises in sequents and are brought into scope via local `haveI` inside `Interp` / rule soundness proofs.
- **Four judgments (`ML-1`, `MS-5`):** `Sequent.Valid Γ A C` (`∀ M : CtxModels Γ, ∀ ρ, ...`), `Sequent.Disproved Γ A C` (`∃ M ρ, (⋀ A) ∧ ¬ C`), `Assumptions.Witnessed Γ A` (`∃ M ρ, ⋀ A`), `Assumptions.Inconsistent Γ A` (`∀ M ρ, ¬ ⋀ A`), plus `Sequent.NonVacuous Γ A C` requiring `Assumptions.Witnessed` on EVERY branch of `unpack(Γ, A, C)` (`ML-2`).

---

## 3. Conjecture Generation, Assumption Combinations & Deduplication Policy

### 3.1 Bounded Conjecture Space $\mathcal{C}_{k, b, m}(\Sigma, \Gamma)$

- Given budgets `(k, b)` ($G_{k,b} = \mathcal{P}_{k,b}$) and premise-cardinality budget $m \in \mathbb{N}$:
  - Bounded assumption-combination space: duplicate-free premise lists $A \subseteq G_{k,b}(\Sigma, \Gamma)$ with $|A| \le m$, ordered by the $k$-stable prefix order of `enumForm` (and a budget-independent total `Ord (RawNode nSorts)`).
  - Bounded conjecture space: $\mathcal{C}_{k,b,m}(\Sigma, \Gamma) = \{ (A, C) \mid A \subseteq G_{k,b},\ |A| \le m,\ C \in G_{k,b} \}$.
  - Exhaustiveness follows from `enumForm_mem_iff` and a proved `sublistsLenLE_mem_iff` lemma.

### 3.2 Honest Separation of Generation vs. Triage / Quotient / Ranking

1. The raw generator $G_{k,b}$ **never** silently drops admissible elements.
2. Proved redundancy elimination (e.g., trivial $A \vdash a$ for $a \in A$, weakening suppression, Moore-closure quotienting $A \equiv_{\mathcal{R}} B$) operates strictly as a **downstream layer** with formal provenance.
3. Never assume decidable semantic equivalence; heuristic search priority queues operate strictly over `uninvestigated` sequents.

---

## 4. Compositional Deduction, Reflective Proof Checking & Counterexample Search

### 4.1 Complete Tier-1 Calculus $\mathcal{D}_{\mathrm{logic}}$ & Reusable Tier-2 Rules $\mathcal{D}_{\mathrm{math}}$

- **Complete Tier-1 Calculus (`Foundations/Generative/CheckDeriv.lean`, proved sound in `Assumptions/Generative/Tier1Sound.lean`):**
  - Structural: `rule_id`, `rule_weaken`, `rule_cut` (all with `Nonempty` guards on any context strengthening!).
  - Propositional (classical): `top_intro`, `bot_elim`, `not_intro`, `not_elim`, `and_intro`, `and_elim_l`, `and_elim_r`, `or_intro_l`, `or_intro_r`, `or_elim`, `imp_intro` (**blocked from promoting `proved-vacuous` to `proved-nonvacuous`**!), `imp_elim`, `iff_intro`, `iff_elim_l`, `iff_elim_r`, `by_contra` / `em`.
  - Equality: `eq_refl`, `eq_symm`, `eq_trans`, `eq_congr` (for ops & preds).
  - Quantifiers (over possibly-empty domains + proved de Bruijn `rename`/`subst0` + `denote_subst0`): `all_intro`, `all_elim` (instantiating with a well-typed term `t`), `ex_intro` (with well-typed term `t`), `ex_elim`, plus `all_to_ex_of_nonempty` (requiring explicit `Nonempty τ` premise!).
  - Region algebra: `OpenTheory.Assumptions.Holds.{mono,inter,union,pullback,mp}`.
- **Tier-2 Mathematical Composition Rules (with exact verified Lean names and full side conditions):**
  - *`Theory/Generative/Rules.lean` (`Theory` layer):*
    - `rule_lipschitz_comp` (`LipschitzWith.comp`): requires matching intermediate `PseudoEMetricSpace Y` instance, `L₁ L₂ : ℝ≥0` (`NNReal`), and matching domain/codomain types (composes pairs; $L$-layer product requires explicit induction rule over lists/depth `L` in $\mathcal{G}_1$).
    - `rule_continuous_comp` (`Continuous.comp`), `rule_lipschitz_continuous` (`LipschitzWith.continuous`, coherent topology).
    - `rule_continuous_measurable` (`Continuous.measurable`): requires explicit `[BorelSpace]` join $\Gamma_{\mathrm{metric}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{meas}}$!
    - `rule_union_bound` (`measure_union_le`): upper-tail failure events $\mu(B_1) \le \delta_1, \mu(B_2) \le \delta_2 \vdash \mu(B_1 \cup B_2) \le \delta_1 + \delta_2$ on a **shared measure space** (with `0 ≤ δ₁, δ₂` for `ENNReal.ofReal`); complementary good-event form (`≥ 1 - δ`) additionally requires `NullMeasurableSet` + `IsProbabilityMeasure` (avoiding Bernstein-set outer-measure failure!).
    - `rule_add_cost` (`OpenTheory.Grammar.Arch.numParams_append` / `CostModel`): requires untied parameter lists or explicit `SubadditiveCost` axiom on `CostModel` + matching intermediate types; multiplicative/horizon rules added for multi-resource `CostModel`.
    - `rule_finite_class_hoeffding` (`OpenTheory.Regions.uniformDeviation_le`): requires `[IsProbabilityMeasure s.law]`, `Sampling.IID`, `Objective.Bounded01`, `Finite Θ`, `1 ≤ n`, `0 < ε`, and `hmeas : ∀ θ, Measurable (s.pointLoss θ)`.
    - `rule_indistinguishable_minimax_lb` (`OpenTheory.Regions.minimaxExcess_ge_of_sampling_eq`, **renamed** from `rule_le_cam_two_point` since it covers the $\mathrm{TV}=0$ case only): requires `s₁.sampling = s₂.sampling`, `Measurable s₁.risk`, and `∀ A ∈ 𝒜, IsProbabilityMeasure ((s₁.withAlgorithm A).learningLaw t)`.
    - *Non-exploding deep-learning Tier-2 rules (M2/M4/M5):* true TV/KL Le Cam + Pinsker & KL chain rule / DPI (reusing Mathlib `InformationTheory.klDiv`), residual $1/L$ scaling (`DeepResidualScaling`, `TransformerGeneralization`), contractive-recurrence propagation, Catoni PAC-Bayes (`PACBayes.catoni_pacBayes`), stability-to-generalization, Rademacher contraction, surrogate-to-eval excess-risk transfer.
  - *`Bridge/Generative/Rules.lean` (`Bridge` layer):*
    - `rule_near_transfer` (`OpenTheory.Bridge.Holds.near`): **fixed-parameter deterministic-task risk transfer only**, requiring deterministic target set `T ⊆ (X → Y)`, `hT : ∀ g ∈ T, Measurable g`, `0 ≤ B`, `ε ≠ ⊤`, `Near ε T`, `RiskRegular B θ`, and `RetaskBound T θ b` (explicitly does NOT transfer trained-parameter risk, which degrades as $1 - (1 - \varepsilon)^n$).
  - *`Specs/Generative/SeedTheory.lean` (`Specs` layer):* Top-layer seed aggregator registering verified `Theory`, `Bridge`, and `Specs` lemmas with their exact restrictive hypotheses mechanically exposed (`DL-11`).
- **Tier-3 (Structural):** Registered with status `conjecture` / `open` unless proved in Lean.

### 4.2 Resolved Proof-Production Architecture (`LT-11`, `LT-13`, `LT-14`, Native-Lean-First Pivot)

OpenTheory freezes a clean **hybrid proof architecture** with zero mutable auto-generated `.lean` files in locked directories:
1. **Frozen M1 bulk auto-derived sequents → Purely syntactic computable reflective checker (`checkDeriv`):**
   - `checkDeriv (sig : Sig) (rules : List RuleSpec) (deriv : Deriv) : Bool` operates on M1 `Nat`/`Fin`-indexed `Sig`, `RawNode`, and `RuleId`, backed by locked `checkDeriv_sound` + `InterpSound` and certified via `env.addDeclCore` with `Eq.refl true` inside `CertifyGraph.lean`.
2. **M2–M5 Native Lean proofs & composed chains → Direct Lean kernel verification (`env.addDeclCore`):**
   - Foundational theorems, witnesses, countermodels, Tier-2 rules, Bridge testers/transfers, and M3–M5 research theorems are written directly in native Lean/Mathlib `.lean` modules (zero `RawNode` encoding), checked by `lake build`, hardened `audit_axioms.lean`, and the **zero-`sorry` two-PR `lake comparator` workflow** (§6).
   - Composed multi-step derivations proposed by untrusted `deduce.py` over native Lean rules are assembled into real Lean proof terms in `MetaM` inside `CertifyGraph.lean` and submitted directly to `env.addDeclCore` (0% Python in the TCB, zero mutable `.lean` files).

### 4.3 Counterexample & Non-Vacuity Engine (`LT-15`, `ML-13`)

- **Non-vacuity check:** Proves `Assumptions.Witnessed Γ A` (`∃ M ρ, ⋀ A`, checking all branches of `unpack(Γ, A, C)`) or `Assumptions.Inconsistent Γ A` (`∀ M ρ, ¬ ⋀ A`), recording non-degeneracy witnesses (`Nonempty`, `Nontrivial`, `IsProbabilityMeasure`).
- **Counterexample search:** `plausible` and finite-model evaluators run **strictly** on finite computable domains (e.g., `ZMod p`, `Fin m`, `ℚ`-valued metrics/PMFs) or signature-level universal-validity filtering over finite models — never directly on `noncomputable` `ℝ`/`Measure`/`Kernel` goals! Every empirical falsification is tagged `counterexample-candidate` with `model_fidelity: "exact-submodel" | "surrogate"` and NEVER enters formal propagation or suppresses proof search. Promotion to `disproved` requires a kernel-checked Lean proof of `Sequent.Disproved Γ A C` in the **actual** target `CtxModels Γ`.

---

## 5. Unified Proposition & Theorem Registry Schema (`atlas/graph.json`)

All mathematical objects, contexts, propositions, assumptions, sequents, proofs, countermodels, and descriptive tags live in **one canonical Lean-certified JSON graph** (`atlas/graph.json`, schema `v1`).

### 5.1 Core Entity Schemas

1. **`signatures[]`**: `{ id, version, lean_decl, base_sorts[], ops[{id, arg_tys, ret_ty, cost, req_structs}], preds[{id, arg_tys, cost, req_structs}], quant_tys[], eq_tys[], sep_tys[], library_pins{} }`
2. **`contexts[]`**: `{ id, signature_id, parent_ids[], semantics_mode: "polymorphic" | "fibered", free_vars[{name, ty}], active_structs[], extension_delta{req_structs, added_vars, added_structs}, lean_ctx_models_decl }`
3. **`propositions[]`** *(unified — serves as both assumption and conclusion)*:
   - `id`: deterministic canonical ID keyed to its **minimal introducing `(min_sig_id, min_ctx_id)` + full 64-hex SHA-256 of canonical AST** (`prop:<min_sig>:<min_ctx>:<sha256_full>`), with explicit formal transport morphisms `transport_links[{target_ctx_id, morphism: "lift" | "weaken"}]` so propositions retain canonical identity across $\Gamma \triangleleft \Delta$ (`ML-10`)!
   - `min_signature_id`, `min_context_id`, `ast`, `size`, `bool_depth`, `pretty`, `lean_prop` (exported directly by `CertifyGraph.lean`), `origin` (`"enumerated"` with `min_budget_k`/`bool_depth` | `"imported"` | `"manual-formal"` | `"informal-target"`), `tags[]` (optional descriptive overlays only).
4. **`assumption_sets[]`**:
   - `id`, `context_id`, `prop_ids[]` (sorted unique canonical IDs)
   - `consistency_status`: `"witnessed"` | `"refuted-inconsistent"` | `"unknown"`
   - `consistency_lean`: Lean declaration certified by `CertifyGraph.lean` (with non-degeneracy flags)
   - `closure_class_id`: Moore-closure equivalence class $\mathrm{Cl}_{\mathcal{R}}(A)$ in $\mathcal{L}_{\mathcal{R}}(\Gamma, k, b)$
5. **`sequents[]`**:
   - `id`, `signature_id`, `context_id`, `premise_ids[]` (all premises + side conditions), `conclusion_id`
   - `status`: `"proved-nonvacuous"` | `"proved-antecedent-vacuous"` | `"proved-unwitnessed"` | `"proved-vacuous"` | `"disproved"` | `"counterexample-candidate"` | `"unresolved"` | `"uninvestigated"` | `"informal-target"`
   - `tier`: `"tier1-logical"` | `"tier2-substantive"` | `"tier3-structural"` | `"none"` (anti-tautology accounting, `DL-1`)
   - `search_budget`: `{ calculus_id, max_size_k, max_bool_depth_b, max_steps }` (required when `status == "unresolved"`)
   - `proof`: `{ kind: "direct-lean" | "reflective-deriv", lean_decl?, deriv_cert?, rule_id, used_sequent_ids[], used_library_decls[], axioms[], certified_by_lean: bool, comparator_credited: bool }` (ALL verified fields stamped solely by `CertifyGraph.lean`!)
   - `counterexample`: `{ kind: "formal" | "empirical", model_fidelity?: "exact-submodel" | "surrogate", lean_decl?, witness_summary? }`
   - **Three explicit minimality fields (`ML-9`):**
     - `currently_subset_minimal_in_R : bool` (defeasible; evaluated under Horn closure $\vdash_{\mathcal{R}}^{\mathrm{Horn}}$),
     - `currently_weakest_class_in_R : bool` (defeasible; true iff $[A]$ is maximal in $\mathcal{L}_{\mathcal{R}}$ entailing $C$),
     - `proved_subset_minimal : bool` (**permanent/monotone**: true iff every dropped-premise sequent $(A \setminus \{a\} \vdash C)$ is formally `disproved` with kernel-checked countermodels).
   - `tags[]`: optional descriptive overlays (never constrains generation or membership).
6. **`bridge_regions[]`, `bridge_transfers[]` & `spec_claims[]`** *(Systematic Quantitative Bridge Layer, `FOUNDATIONS.md §5.4`)*:
   - **`bridge_regions[]`** (one systematic status record per equivalence class in $\mathcal{L}_{\mathcal{R}}(\Gamma, k, b)$ and access model): `{ closure_class_id, access_model: "white-box" | "samples" | "queries" | "adaptive" | "coupled", distance_metric, bridge_status: "white-box-checkable" | "black-box-testable" | "provably-untestable" | "bridge-open", tester_lean_decl?, nogo_lean_decl?, sample_query_complexity?, certified_by_lean: bool }`
   - **`bridge_transfers[]`**: `{ sequent_id, distance_metric, transfer_scope: "fixed-param" | "trained-stability" | "dataset-dist" | "heldout-posttrain", penalty_formula, regularity_lemmas[], lean_decl, certified_by_lean: bool }`
   - **`bridge_cards[]` & `spec_claims[]`**: empirical task localizations (recording certified $(\vec{\varepsilon}^*, \delta_{\mathrm{loc}})$ per region, white-box certificates, transferred end-to-end guarantees, and explicit residual untestable assumptions) linked directly to `assumption_sets[]`, `sequents[]`, and `bridge_transfers[]` via canonical IDs (preserving all 16 existing bridge cards and 9 existing spec claims).

### 5.2 Formal Consistency & Propagation Invariants (Checked by `CertifyGraph.lean` & `check_generative.py`)

1. **Zero contradictions (fatal error):** No assumption set may be both `witnessed` and `refuted-inconsistent`; no sequent may be both `proved-*` and formally `disproved`. (If a Lean proof refutes an `"exact-submodel"` empirical candidate, emit a tooling-bug alert.)
2. **Monotonic propagation:** `witnessed` is upward-closed under $\preceq_{\mathcal{R}}^*$; `refuted-inconsistent` is downward-closed under $\preceq_{\mathcal{R}}^*$; a formal `disproved` witness $(M, \rho) \models A \wedge \neg C$ witnesses $A$ and propagates `disproved` upward to every weaker $B$ ($A \preceq_{\mathcal{R}}^* B$).

---

## 6. Trust Boundary, Verification & Zero-`sorry` Two-PR Comparator Policy

1. **Zero-Python TCB (`LT-13`, `ML-11`):** Python scripts (`deduce.py`, `views.py`) are 100% untrusted. Only the compiled Lean verifier `tools/generative/CertifyGraph.lean` (executing against compiled `.olean`s) may stamp `certified_by_lean = true`, `status ∈ {proved-*, disproved}`, `consistency_status ∈ {witnessed, refuted-inconsistent}`, `lean_prop`, `axioms[]` (`collectAxioms`), and `used_library_decls[]` (`getUsedConstantsAsSet`) into `atlas/graph.json`:
   - For **direct Lean declarations** (including `origin = "imported"` adapters): `CertifyGraph.lean` computes `expectedType := Sequent.Valid Γ A C` (or `Disproved`/`Witnessed`/`Inconsistent`) from the exact JSON AST and verifies `Meta.isDefEq cinfo.type expectedType` (or submits a kernel wrapper via `env.addDeclCore`).
   - For **reflective derivations**: `CertifyGraph.lean` builds `@Eq Bool (checkDeriv sig rules deriv) true` and submits `Eq.refl true` directly to `env.addDeclCore` (bypassing parser, elaborator, and `@[implemented_by]`, identically to `kernel_check.lean:74–78`), auditing `checkDeriv_sound` and `InterpSound` to the 3 standard axioms.
   - `check_generative.py` fails CI if any verified status in `atlas/graph.json` lacks Lean certifier attestation or carries unauthorized axioms.
2. **Zero-`sorry` Two-PR Comparator Workflow (`LT-9`):** Because `verify.yml` runs `audit_axioms.lean` with `openTargets = []` on every PR:
   - **PR 1:** Lands Lean definitions and **fully proved** foundational theorems (zero `sorry` → `audit_axioms.lean` passes cleanly without editing `CODEOWNERS`-locked `verifier/backends/formal/audit_axioms.lean`), with statement-only `\leanok` in `blueprint/src/content.tex` (no `\leanok` inside `\begin{proof}`, so `claims.py` does not claim them yet).
   - **PR 2:** Adds `\leanok` inside `\begin{proof}` + `% proved-by:` in `content.tex` and regenerates `blueprint.json`; `lake comparator` finds the theorem declared on `base` and kernel-replays it against `base`.
   - `sorry` + `openTargets` is reserved strictly for genuinely open conjectures (explicitly requiring `CODEOWNERS` review on `audit_axioms.lean`).
3. **Statement lock & generated-certificate separation (`LT-11`):** Existing locked declarations under `formal/core/` are never modified without maintainer `statement-change` approval. Bulk auto-derived sequents live as certified data in `atlas/graph.json` (`comparator_credited = false`), never as mutable `.lean` theorems in locked `Theory/Generative/`.
4. **Anti-hollowness gate (`LT-10`):** Run `tests/regression/statement_gate.py` in report mode until Milestone 0 patches its directory-argument no-op bug and false positives (`trivial-exists` on required `∃ M ρ` witnesses, `closure` in `BUNDLE_NAME`, `Bool`+`rfl` on `checkTerm` lemmas), after which `--fail` is enforced on handwritten `Generative/` files.

---

## 7. Derived Navigational Views (Strict Single-Source Projection)

Every view is **deterministically projected** from Lean-certified `atlas/graph.json` (`tools/generative/views.py`):

1. **Assumption-Space Treemap** (`atlas/views/assumptions-treemap.json` + Markdown):
   - Primary hierarchy: `Context` $\to$ `Structural Extension` $\to$ `Moore-Closure Equivalence Class` (outward = weaker, inward = stronger).
   - **Canonical spanning-tree parent rule (`ML-14`):** Because $\mathcal{L}_{\mathcal{R}}(\Gamma, k, b)$ is a lattice/DAG rather than a tree, each equivalence class appears **exactly once** under a deterministic, tag-independent structural parent (the lowest canonical `closure_class_id` among its immediate upper covers in the Hasse diagram); all non-tree Hasse edges are exported in the companion DAG view.
2. **Theorem-Space Treemap** (`atlas/views/theorems-treemap.json` + Markdown):
   - Primary hierarchy strictly from formal structure: `Context` $\to$ `Moore-Closure Assumption Region` (canonical Hasse parent) $\to$ `Conclusion Head / Structure` $\to$ `Sequent Card`, with single-occurrence invariant `treemap_leaf_count == |sequents|`.
   - **Non-constraining invariant (`check_generative.py`):** Stripping ALL optional tags (`tags = []`, including all `T1`–`T6` / `T1`–`T4` overlays) leaves generated counts and treemap node/leaf counts **100% identical**.
3. **Assumption Moore-Lattice Hypergraph DAG:** Proved guarded hyperedges $(A \cup S) \xrightarrow{\Delta_{\text{edge}}} b$ preserving every side condition and structural requirement (fixing expanded B1).
4. **Theorem Proof-Dependency DAG:** `used_sequent_ids` + `used_library_decls`, linked to `blueprint/blueprint.json` acyclic `\uses`.
5. **Theorem Cards & Coverage Matrix:** Exact context, canonical premises, conclusion, consistency status, hereditary non-vacuity status, proof/countermodel provenance, axioms, three minimality indicators, `tier1-logical` vs `tier2-substantive` classification, and generalization/specialization neighbors.
6. **Bridge Localization & End-to-End Guarantee Overlay** (`atlas/views/bridge-overlay.json` + Markdown): Projects `bridge_regions[]`, `bridge_transfers[]`, and empirical `bridge_cards[]` directly onto the Assumption & Theorem Treemaps — showing for every region whether it is `white-box-checkable`, `black-box-testable` (with tightest proved $m(\varepsilon,\delta)$), `provably-untestable` (`Bridge/Limits`), or `bridge-open`, and for any empirical task $s_{\mathrm{emp}}$ its tightest certified localization frontier $(A^*, \vec{\varepsilon}^*, \delta_{\mathrm{loc}})$, transferred quantitative guarantees $C(\vec{\varepsilon}^*)$, and explicit residual untestable hypotheses.

---

## 8. Milestone 1 Acceptance Criteria (Minimal Watertight Generative Kernel)

Milestone 1 MUST deliver and pass **all** of the following machine-checkable criteria before scaling to Milestones 2–5:

1. **Closed stratified grammar & finite budgeted signature $\Sigma_0$:** Plain computable `Sig` (zero `Prop` fields, `Fin nSorts`-indexed `Ty`, `RawNode`, `checkTerm`/`checkForm`) covering bare functions, topology/metric/Lipschitz/continuity, measurable/probability/0-1 loss (with `set` comprehension), Borel compatibility join, and subadditive cost — denoting via `InterpretedSig.{u}` / `CtxModels` into real Mathlib + `Assumptions.*` objects with zero `sorry`s, zero `mutual`, zero `foo.{u}`, zero `letI` in statements, zero `native_decide`.
2. **Explicit structural extension DAG (not a linear chain!):** $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{top}} \triangleleft \Gamma_{\mathrm{metric}}$, $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{meas}} \triangleleft \Gamma_{\mathrm{prob}}$, $\Gamma_{\mathrm{bare}} \triangleleft \Gamma_{\mathrm{cost}}$, and compatibility join $\Gamma_{\mathrm{metric}} \vee_{\mathrm{Borel}} \Gamma_{\mathrm{prob}}$, with BOTH **syntactic isolation** (`¬ FormWF` prior to extension) AND **semantic bijection-invariance isolation** proved in Lean!
3. **Kernel-checked enumeration & monotonicity theorems (zero `sorry`s, 3 standard axioms):** `enumFormExact_mem_iff`, `enumFormExact_nodup`, `enumForm_mem_iff` ($G_{k,b} = \mathcal{P}_{k,b}$), `enumForm_nodup`, `enumForm_prefix_mono` (`<+:`), `denote_sound`, `SubSig`/`liftNode`, and `weakenNode` all compile and pass hardened `audit_axioms.lean`.
4. **Shared proposition registry & reflective checker demonstration:** `checkDeriv` + locked `checkDeriv_sound` + `CertifyGraph.lean` certify `atlas/graph.json` directly from `.olean`s; at least one canonical proposition (`LipschitzWith L f`) appears with the **same canonical `prop_id`** as the conclusion of a proved `tier2-substantive` composed theorem (`LipschitzWith.comp`) AND as an assumption of a downstream proved theorem (`Continuous f` $\to$ `Measurable f` across $\vee_{\mathrm{Borel}}$!).
5. **Hereditary non-vacuity & refutation discipline:** Demonstrates distinct certified entries for `proved-nonvacuous` (with non-degenerate Lean witness on every `unpack` branch), `proved-antecedent-vacuous` or `proved-vacuous` (confirming `rule_imp_intro` cannot launder vacuity!), `refuted-inconsistent`, `disproved` (with kernel-checked polymorphic countermodel $\exists M\ \rho$), `unresolved` (budget-scoped), and `uninvestigated` — plus all 3 minimality indicators (`currently_subset_minimal_in_R`, `currently_weakest_class_in_R`, `proved_subset_minimal`).
6. **Automatic single-source view projection:** Both linked treemaps (canonical Hasse-cover spanning tree, single-occurrence invariant), Moore-closure lattice DAG, and proof DAG regenerate deterministically from Lean-certified `atlas/graph.json`, with a regression test asserting that removing all `T1`–`T6` / `T1`–`T4` tags leaves all generated counts and treemap node counts **100% unchanged**.
7. **Zero regression on existing repo gates:** All existing checks (`check_layers` + transitive reachability, `check_lean_decls`, `check_catalog`, `check_atlas`, `check_specs`, `check_references`, `check_statement_lock`, `export_blueprint --check`, hardened `audit_axioms`, `lake build`, `unittest`, and patched `statement_gate`) pass cleanly.
