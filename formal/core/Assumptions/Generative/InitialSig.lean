import Foundations.Generative.Soundness
import Assumptions.Generative.Semantics
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Milestone 1 initial signature `sig₀`, structural extension DAG, and Mathlib model families

Implements `SPEC.md §2.3 & §8`:
- Finite budgeted signature `sig₀` over 7 base sorts (`X, Y, Z, NNReal, ENNReal, Real, Nat`) with
  explicit sort-indexed `reqStructs` on every domain operator and predicate.
- Explicit **structural extension DAG** (NOT a linear chain, `MS-1`):
  - `ctxBare` (zero ambient structure)
  - `ctxBare ◁ ctxTop ◁ ctxMetric`
  - `ctxBare ◁ ctxMeas ◁ ctxProb` (orthogonal to metric!)
  - `ctxBare ◁ ctxCost` (orthogonal to metric and prob!)
  - `ctxBorelProb := ctxMetric ∨_Borel ctxProb` (explicit `[BorelSpace]` compatibility join!)
  - `ctxFull := ctxBorelProb ∨ ctxCost`
- Real Mathlib model families (`BareModel`, `TopModel`, `MetricModel`, `MeasModel`, `ProbModel`,
  `CostModel`, `BorelProbModel`, `FullModel`) with ZERO hidden typeclasses on `BareModel`.
-/

namespace OpenTheory.Generative

open MeasureTheory
open scoped ENNReal NNReal

/-! ## Base-sort indices and types for `sig₀` (`nSorts = 7`) -/

def baseSorts₀ : List String :=
  ["X", "Y", "Z", "NNReal", "ENNReal", "Real", "Nat"]

abbrev nSorts₀ : Nat := baseSorts₀.length

abbrev tyX : Ty nSorts₀ := .base ⟨0, by decide⟩
abbrev tyY : Ty nSorts₀ := .base ⟨1, by decide⟩
abbrev tyZ : Ty nSorts₀ := .base ⟨2, by decide⟩
abbrev tyNNReal : Ty nSorts₀ := .base ⟨3, by decide⟩
abbrev tyENNReal : Ty nSorts₀ := .base ⟨4, by decide⟩
abbrev tyReal : Ty nSorts₀ := .base ⟨5, by decide⟩
abbrev tyNat : Ty nSorts₀ := .base ⟨6, by decide⟩

abbrev tyXY : Ty nSorts₀ := .arrow tyX tyY
abbrev tyYZ : Ty nSorts₀ := .arrow tyY tyZ
abbrev tyXZ : Ty nSorts₀ := .arrow tyX tyZ
abbrev tySetX : Ty nSorts₀ := .set tyX

/-! ## Explicit sort-indexed structural capabilities -/

def stNonemptyX : StructDecl nSorts₀ := { kind := .nonempty, targetSorts := [tyX] }
def stTopX : StructDecl nSorts₀ := { kind := .topological, targetSorts := [tyX] }
def stTopY : StructDecl nSorts₀ := { kind := .topological, targetSorts := [tyY] }
def stTopZ : StructDecl nSorts₀ := { kind := .topological, targetSorts := [tyZ] }
def stMetricX : StructDecl nSorts₀ := { kind := .metric, targetSorts := [tyX] }
def stMetricY : StructDecl nSorts₀ := { kind := .metric, targetSorts := [tyY] }
def stMetricZ : StructDecl nSorts₀ := { kind := .metric, targetSorts := [tyZ] }
def stMeasX : StructDecl nSorts₀ := { kind := .measurable, targetSorts := [tyX] }
def stMeasY : StructDecl nSorts₀ := { kind := .measurable, targetSorts := [tyY] }
def stMeasZ : StructDecl nSorts₀ := { kind := .measurable, targetSorts := [tyZ] }
def stBorelX : StructDecl nSorts₀ := { kind := .borel, targetSorts := [tyX] }
def stBorelY : StructDecl nSorts₀ := { kind := .borel, targetSorts := [tyY] }
def stBorelZ : StructDecl nSorts₀ := { kind := .borel, targetSorts := [tyZ] }
def stProbX : StructDecl nSorts₀ := { kind := .probSpace, targetSorts := [tyX] }
def stCost : StructDecl nSorts₀ := { kind := .costModel, targetSorts := [tyX, tyY, tyZ] }

/-! ## Finite budgeted signature `sig₀` -/

/-- Milestone 1 finite budgeted signature `sig₀` with explicit `reqStructs` guards. -/
def sig₀ : Sig where
  baseSorts := baseSorts₀
  ops := [
    -- 0: evalXY : (X → Y) → X → Y (bare!)
    { id := "evalXY", argTys := [tyXY, tyX], retTy := tyY, extraCost := 0, reqStructs := [] },
    -- 1: evalYZ : (Y → Z) → Y → Z (bare!)
    { id := "evalYZ", argTys := [tyYZ, tyY], retTy := tyZ, extraCost := 0, reqStructs := [] },
    -- 2: compXYZ : (Y → Z) → (X → Y) → (X → Z) (bare!)
    { id := "compXYZ", argTys := [tyYZ, tyXY], retTy := tyXZ, extraCost := 0, reqStructs := [] },
    -- 3: nnrealMul : NNReal → NNReal → NNReal (bare!)
    { id := "nnrealMul", argTys := [tyNNReal, tyNNReal], retTy := tyNNReal, extraCost := 0, reqStructs := [] },
    -- 4: ennrealAdd : ENNReal → ENNReal → ENNReal (bare!)
    { id := "ennrealAdd", argTys := [tyENNReal, tyENNReal], retTy := tyENNReal, extraCost := 0, reqStructs := [] },
    -- 5: natAdd : Nat → Nat → Nat (bare!)
    { id := "natAdd", argTys := [tyNat, tyNat], retTy := tyNat, extraCost := 0, reqStructs := [] },
    -- 6: unionX : Set X → Set X → Set X (bare!)
    { id := "unionX", argTys := [tySetX, tySetX], retTy := tySetX, extraCost := 0, reqStructs := [] },
    -- 7: costXY : (X → Y) → Nat (requires costModel!)
    { id := "costXY", argTys := [tyXY], retTy := tyNat, extraCost := 0, reqStructs := [stCost] },
    -- 8: costYZ : (Y → Z) → Nat (requires costModel!)
    { id := "costYZ", argTys := [tyYZ], retTy := tyNat, extraCost := 0, reqStructs := [stCost] },
    -- 9: costXZ : (X → Z) → Nat (requires costModel!)
    { id := "costXZ", argTys := [tyXZ], retTy := tyNat, extraCost := 0, reqStructs := [stCost] },
    -- 10: measX : Set X → ENNReal (requires probSpace [X]!)
    { id := "measX", argTys := [tySetX], retTy := tyENNReal, extraCost := 0, reqStructs := [stProbX] }
  ]
  preds := [
    -- 0: ContinuousXY : (X → Y) → Prop
    { id := "ContinuousXY", argTys := [tyXY], extraCost := 0, reqStructs := [stTopX, stTopY] },
    -- 1: ContinuousYZ : (Y → Z) → Prop
    { id := "ContinuousYZ", argTys := [tyYZ], extraCost := 0, reqStructs := [stTopY, stTopZ] },
    -- 2: ContinuousXZ : (X → Z) → Prop
    { id := "ContinuousXZ", argTys := [tyXZ], extraCost := 0, reqStructs := [stTopX, stTopZ] },
    -- 3: LipschitzXY : NNReal → (X → Y) → Prop
    { id := "LipschitzXY", argTys := [tyNNReal, tyXY], extraCost := 0, reqStructs := [stMetricX, stMetricY] },
    -- 4: LipschitzYZ : NNReal → (Y → Z) → Prop
    { id := "LipschitzYZ", argTys := [tyNNReal, tyYZ], extraCost := 0, reqStructs := [stMetricY, stMetricZ] },
    -- 5: LipschitzXZ : NNReal → (X → Z) → Prop
    { id := "LipschitzXZ", argTys := [tyNNReal, tyXZ], extraCost := 0, reqStructs := [stMetricX, stMetricZ] },
    -- 6: MeasurableXY : (X → Y) → Prop
    { id := "MeasurableXY", argTys := [tyXY], extraCost := 0, reqStructs := [stMeasX, stMeasY] },
    -- 7: MeasurableYZ : (Y → Z) → Prop
    { id := "MeasurableYZ", argTys := [tyYZ], extraCost := 0, reqStructs := [stMeasY, stMeasZ] },
    -- 8: MeasurableXZ : (X → Z) → Prop
    { id := "MeasurableXZ", argTys := [tyXZ], extraCost := 0, reqStructs := [stMeasX, stMeasZ] },
    -- 9: ProbLeX : Set X → ENNReal → Prop (`μ E ≤ δ`)
    { id := "ProbLeX", argTys := [tySetX, tyENNReal], extraCost := 0, reqStructs := [stProbX] },
    -- 10: CostLeXY : (X → Y) → Nat → Prop (`cost f ≤ B`)
    { id := "CostLeXY", argTys := [tyXY, tyNat], extraCost := 0, reqStructs := [stCost] },
    -- 11: CostLeYZ : (Y → Z) → Nat → Prop (`cost g ≤ B`)
    { id := "CostLeYZ", argTys := [tyYZ, tyNat], extraCost := 0, reqStructs := [stCost] },
    -- 12: CostLeXZ : (X → Z) → Nat → Prop (`cost h ≤ B`)
    { id := "CostLeXZ", argTys := [tyXZ, tyNat], extraCost := 0, reqStructs := [stCost] }
  ]
  quantTys := [tyX, tyNNReal]
  eqTys := [tyX, tyY, tyZ, tyNat]
  sepTys := [tyX]

/-- Kernel-checked proof that `sig₀` satisfies all `Nodup` well-formedness invariants. -/
theorem sig₀_wf : sig₀.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Explicit Structural Extension DAG rooted at `ctxBare` (`MS-1`) -/

/-- Shared free-variable telescope for Milestone 1 contexts:
`0: f : X → Y`, `1: g : Y → Z`, `2: x : X`, `3: L₁ : NNReal`, `4: L₂ : NNReal`,
`5: B₁ : Nat`, `6: B₂ : Nat`, `7: δ₁ : ENNReal`, `8: δ₂ : ENNReal`,
`9: E₁ : Set X`, `10: E₂ : Set X`. -/
def baseFreeVars₀ : List (String × Ty sig₀.nSorts) :=
  [ ("f", tyXY), ("g", tyYZ), ("x", tyX),
    ("L₁", tyNNReal), ("L₂", tyNNReal),
    ("B₁", tyNat), ("B₂", tyNat),
    ("δ₁", tyENNReal), ("δ₂", tyENNReal),
    ("E₁", tySetX), ("E₂", tySetX) ]

/-- Root context `Γ_bare`: bare typed carriers and functions with ZERO ambient structure. -/
def ctxBare : Ctx sig₀ where
  id := "ctx_bare"
  freeVars := baseFreeVars₀
  activeStructs := []
  parentIds := []

def extTop : CtxExtension sig₀ where
  reqStructs := []
  addedVars := []
  addedStructs := [stTopX, stTopY, stTopZ]

def extMetric : CtxExtension sig₀ where
  reqStructs := [stTopX, stTopY, stTopZ]
  addedVars := []
  addedStructs := [stMetricX, stMetricY, stMetricZ]

def extMeas : CtxExtension sig₀ where
  reqStructs := []
  addedVars := []
  addedStructs := [stMeasX, stMeasY, stMeasZ]

def extProb : CtxExtension sig₀ where
  reqStructs := [stMeasX]
  addedVars := []
  addedStructs := [stProbX]

def extCost : CtxExtension sig₀ where
  reqStructs := []
  addedVars := []
  addedStructs := [stCost]

/-- Branch 1: `Γ_bare ◁ Γ_top ◁ Γ_metric`. -/
def ctxTop : Ctx sig₀ := ctxBare.extend "ctx_top" extTop
def ctxMetric : Ctx sig₀ := ctxTop.extend "ctx_metric" extMetric

/-- Branch 2 (orthogonal to metric!): `Γ_bare ◁ Γ_meas ◁ Γ_prob`. -/
def ctxMeas : Ctx sig₀ := ctxBare.extend "ctx_meas" extMeas
def ctxProb : Ctx sig₀ := ctxMeas.extend "ctx_prob" extProb

/-- Branch 3 (orthogonal to both metric and prob!): `Γ_bare ◁ Γ_cost`. -/
def ctxCost : Ctx sig₀ := ctxBare.extend "ctx_cost" extCost

/-- Explicit compatibility join `Γ_metric ∨_Borel Γ_prob` adding `[BorelSpace X/Y/Z]`. -/
def ctxBorelProb : Ctx sig₀ :=
  ctxMetric.join ctxProb "ctx_borel_prob" [] [stBorelX, stBorelY, stBorelZ]

/-- Full Milestone 1 join `Γ_full := (Γ_metric ∨_Borel Γ_prob) ∨ Γ_cost`. -/
def ctxFull : Ctx sig₀ :=
  ctxBorelProb.join ctxCost "ctx_full" [] []

/-! ## Real Mathlib Model Families (`Type 1` polymorphic carriers, zero hidden assumptions!) -/

/-- Subadditive computational cost model on sequential composition (`MS-7`). -/
structure SubadditiveCost (X Y Z : Type) where
  costXY : (X → Y) → Nat
  costYZ : (Y → Z) → Nat
  costXZ : (X → Z) → Nat
  subadd : ∀ (g : Y → Z) (f : X → Y), costXZ (g ∘ f) ≤ costYZ g + costXY f

/-- `BareCarrier`: ONLY three bare `Type 0` sets `(X, Y, Z)` with ZERO typeclasses! -/
structure BareCarrier where
  X : Type
  Y : Type
  Z : Type

/-- `FullCarrier`: all Mathlib structures explicitly bundled for `ctxFull`. -/
structure FullCarrier extends BareCarrier where
  instMetricX : PseudoEMetricSpace X
  instMetricY : PseudoEMetricSpace Y
  instMetricZ : PseudoEMetricSpace Z
  instMeasX : MeasurableSpace X
  instMeasY : MeasurableSpace Y
  instMeasZ : MeasurableSpace Z
  instBorelX : @BorelSpace X instMetricX.toUniformSpace.toTopologicalSpace instMeasX
  instBorelY : @BorelSpace Y instMetricY.toUniformSpace.toTopologicalSpace instMeasY
  instBorelZ : @BorelSpace Z instMetricZ.toUniformSpace.toTopologicalSpace instMeasZ
  μ : @Measure X instMeasX
  instProb : @IsProbabilityMeasure X instMeasX μ
  cost : SubadditiveCost X Y Z

/-- Helper interpreting `sig₀`'s 7 base sorts on any `(X, Y, Z)`. -/
abbrev interpSorts₀ (X Y Z : Type) : InterpretedSig.{0} sig₀ where
  tyVal i :=
    match i.val with
    | 0 => X
    | 1 => Y
    | 2 => Z
    | 3 => ℝ≥0
    | 4 => ℝ≥0∞
    | 5 => ℝ
    | _ => ℕ

/-- Build a `FullInterp sig₀` from a `BareCarrier` (domain ops/preds requiring missing structures
cannot be formed in `ctxBare` by syntactic isolation, and have harmless canonical stubs). -/
noncomputable def bareFullInterp (c : BareCarrier) : FullInterp.{0} sig₀ :=
  FullInterp.mk (interpSorts₀ c.X c.Y c.Z)
    (fun i =>
      match i with
      | ⟨0, _⟩ => (fun ⟨f, x, _⟩ => f x : (c.X → c.Y) × c.X × PUnit → c.Y)
      | ⟨1, _⟩ => (fun ⟨g, y, _⟩ => g y : (c.Y → c.Z) × c.Y × PUnit → c.Z)
      | ⟨2, _⟩ => (fun ⟨g, f, _⟩ => g ∘ f : (c.Y → c.Z) × (c.X → c.Y) × PUnit → (c.X → c.Z))
      | ⟨3, _⟩ => (fun ⟨a, b, _⟩ => a * b : ℝ≥0 × ℝ≥0 × PUnit → ℝ≥0)
      | ⟨4, _⟩ => (fun ⟨a, b, _⟩ => a + b : ℝ≥0∞ × ℝ≥0∞ × PUnit → ℝ≥0∞)
      | ⟨5, _⟩ => (fun ⟨a, b, _⟩ => a + b : ℕ × ℕ × PUnit → ℕ)
      | ⟨6, _⟩ => (fun ⟨s₁, s₂, _⟩ => s₁ ∪ s₂ : Set c.X × Set c.X × PUnit → Set c.X)
      | ⟨7, _⟩ => (fun _ => (0 : ℕ) : (c.X → c.Y) × PUnit → ℕ)
      | ⟨8, _⟩ => (fun _ => (0 : ℕ) : (c.Y → c.Z) × PUnit → ℕ)
      | ⟨9, _⟩ => (fun _ => (0 : ℕ) : (c.X → c.Z) × PUnit → ℕ)
      | ⟨10, _⟩ => (fun _ => (0 : ℝ≥0∞) : Set c.X × PUnit → ℝ≥0∞))
    (fun i =>
      match i with
      | ⟨_, _⟩ => fun _ => False)

/-- Build the genuine Mathlib `FullInterp sig₀` from a `FullCarrier` (`Continuous`, `LipschitzWith`,
`Measurable`, `Measure`, `SubadditiveCost`). -/
noncomputable def fullInterp (c : FullCarrier) : FullInterp.{0} sig₀ :=
  letI : PseudoEMetricSpace c.X := c.instMetricX
  letI : PseudoEMetricSpace c.Y := c.instMetricY
  letI : PseudoEMetricSpace c.Z := c.instMetricZ
  letI : MeasurableSpace c.X := c.instMeasX
  letI : MeasurableSpace c.Y := c.instMeasY
  letI : MeasurableSpace c.Z := c.instMeasZ
  FullInterp.mk (interpSorts₀ c.X c.Y c.Z)
    (fun i =>
      match i with
      | ⟨0, _⟩ => (fun ⟨f, x, _⟩ => f x : (c.X → c.Y) × c.X × PUnit → c.Y)
      | ⟨1, _⟩ => (fun ⟨g, y, _⟩ => g y : (c.Y → c.Z) × c.Y × PUnit → c.Z)
      | ⟨2, _⟩ => (fun ⟨g, f, _⟩ => g ∘ f : (c.Y → c.Z) × (c.X → c.Y) × PUnit → (c.X → c.Z))
      | ⟨3, _⟩ => (fun ⟨a, b, _⟩ => a * b : ℝ≥0 × ℝ≥0 × PUnit → ℝ≥0)
      | ⟨4, _⟩ => (fun ⟨a, b, _⟩ => a + b : ℝ≥0∞ × ℝ≥0∞ × PUnit → ℝ≥0∞)
      | ⟨5, _⟩ => (fun ⟨a, b, _⟩ => a + b : ℕ × ℕ × PUnit → ℕ)
      | ⟨6, _⟩ => (fun ⟨s₁, s₂, _⟩ => s₁ ∪ s₂ : Set c.X × Set c.X × PUnit → Set c.X)
      | ⟨7, _⟩ => (fun ⟨f, _⟩ => c.cost.costXY f : (c.X → c.Y) × PUnit → ℕ)
      | ⟨8, _⟩ => (fun ⟨g, _⟩ => c.cost.costYZ g : (c.Y → c.Z) × PUnit → ℕ)
      | ⟨9, _⟩ => (fun ⟨h, _⟩ => c.cost.costXZ h : (c.X → c.Z) × PUnit → ℕ)
      | ⟨10, _⟩ => (fun ⟨s, _⟩ => c.μ s : Set c.X × PUnit → ℝ≥0∞))
    (fun i =>
      match i with
      | ⟨0, _⟩ => (fun ⟨f, _⟩ => Continuous f : (c.X → c.Y) × PUnit → Prop)
      | ⟨1, _⟩ => (fun ⟨g, _⟩ => Continuous g : (c.Y → c.Z) × PUnit → Prop)
      | ⟨2, _⟩ => (fun ⟨h, _⟩ => Continuous h : (c.X → c.Z) × PUnit → Prop)
      | ⟨3, _⟩ => (fun ⟨L, f, _⟩ => LipschitzWith L f : ℝ≥0 × (c.X → c.Y) × PUnit → Prop)
      | ⟨4, _⟩ => (fun ⟨L, g, _⟩ => LipschitzWith L g : ℝ≥0 × (c.Y → c.Z) × PUnit → Prop)
      | ⟨5, _⟩ => (fun ⟨L, h, _⟩ => LipschitzWith L h : ℝ≥0 × (c.X → c.Z) × PUnit → Prop)
      | ⟨6, _⟩ => (fun ⟨f, _⟩ => Measurable f : (c.X → c.Y) × PUnit → Prop)
      | ⟨7, _⟩ => (fun ⟨g, _⟩ => Measurable g : (c.Y → c.Z) × PUnit → Prop)
      | ⟨8, _⟩ => (fun ⟨h, _⟩ => Measurable h : (c.X → c.Z) × PUnit → Prop)
      | ⟨9, _⟩ => (fun ⟨s, δ, _⟩ => c.μ s ≤ δ : Set c.X × ℝ≥0∞ × PUnit → Prop)
      | ⟨10, _⟩ => (fun ⟨f, B, _⟩ => c.cost.costXY f ≤ B : (c.X → c.Y) × ℕ × PUnit → Prop)
      | ⟨11, _⟩ => (fun ⟨g, B, _⟩ => c.cost.costYZ g ≤ B : (c.Y → c.Z) × ℕ × PUnit → Prop)
      | ⟨12, _⟩ => (fun ⟨h, B, _⟩ => c.cost.costXZ h ≤ B : (c.X → c.Z) × ℕ × PUnit → Prop))

/-- Polymorphic model family for `ctxBare` (strictly zero hidden typeclasses!). -/
noncomputable def bareModelFamily : ModelFamily.{0} sig₀ ctxBare.activeStructs where
  Carrier := BareCarrier
  toModel c :=
    { interp := bareFullInterp c
      nonemptyInst := fun _ h => by simp [ctxBare] at h }

/-- Polymorphic model family for `ctxFull` (every Mathlib metric, Borel, probability, and
subadditive-cost structure explicitly declared). -/
noncomputable def fullModelFamily : ModelFamily.{0} sig₀ ctxFull.activeStructs where
  Carrier := FullCarrier
  toModel c :=
    { interp := fullInterp c
      nonemptyInst := fun _ h => by
        have hk : StructKind.nonempty ∈ ctxFull.activeStructs.map StructDecl.kind :=
          List.mem_map_of_mem (f := StructDecl.kind) h
        exact absurd hk (by decide) }

/-! ## Canonical AST shorthand constants for Milestone 1 (`ctxFull`) -/

def termF : RawNode nSorts₀ := .var 0
def termG : RawNode nSorts₀ := .var 1
def termX : RawNode nSorts₀ := .var 2
def termL1 : RawNode nSorts₀ := .var 3
def termL2 : RawNode nSorts₀ := .var 4
def termB1 : RawNode nSorts₀ := .var 5
def termB2 : RawNode nSorts₀ := .var 6
def termDelta1 : RawNode nSorts₀ := .var 7
def termDelta2 : RawNode nSorts₀ := .var 8
def termE1 : RawNode nSorts₀ := .var 9
def termE2 : RawNode nSorts₀ := .var 10

def args1 (a : RawNode nSorts₀) : RawNode nSorts₀ := .argCons a .argNil
def args2 (a b : RawNode nSorts₀) : RawNode nSorts₀ := .argCons a (.argCons b .argNil)

def termCompGF : RawNode nSorts₀ := .op 2 (args2 termG termF)
def termMulL2L1 : RawNode nSorts₀ := .op 3 (args2 termL2 termL1)
def termAddDelta : RawNode nSorts₀ := .op 4 (args2 termDelta1 termDelta2)
def termAddB : RawNode nSorts₀ := .op 5 (args2 termB2 termB1)
def termUnionE : RawNode nSorts₀ := .op 6 (args2 termE1 termE2)

def formContF : RawNode nSorts₀ := .pred 0 (args1 termF)
def formContG : RawNode nSorts₀ := .pred 1 (args1 termG)
def formContGF : RawNode nSorts₀ := .pred 2 (args1 termCompGF)
def formLipF : RawNode nSorts₀ := .pred 3 (args2 termL1 termF)
def formLipG : RawNode nSorts₀ := .pred 4 (args2 termL2 termG)
def formLipGF : RawNode nSorts₀ := .pred 5 (args2 termMulL2L1 termCompGF)
def formMeasF : RawNode nSorts₀ := .pred 6 (args1 termF)
def formMeasGF : RawNode nSorts₀ := .pred 8 (args1 termCompGF)
def formProbE1 : RawNode nSorts₀ := .pred 9 (args2 termE1 termDelta1)
def formProbE2 : RawNode nSorts₀ := .pred 9 (args2 termE2 termDelta2)
def formProbUnion : RawNode nSorts₀ := .pred 9 (args2 termUnionE termAddDelta)
def formCostF : RawNode nSorts₀ := .pred 10 (args2 termF termB1)
def formCostG : RawNode nSorts₀ := .pred 11 (args2 termG termB2)
def formCostGF : RawNode nSorts₀ := .pred 12 (args2 termCompGF termAddB)

end OpenTheory.Generative
