import Assumptions.Generative.InitialSig
import Assumptions.Generative.Tier1Sound

/-! # Milestone 1 Tier-2 Mathematical Rules (`Theory/Generative/Rules.lean`)

Registers concrete Tier-2 mathematical rules on `sig₀` / `ctxFull` and proves `RuleSound fullModelFamily`
for every rule using genuine Mathlib theorems (`LipschitzWith.comp`, `LipschitzWith.continuous`,
`Continuous.comp`, `Continuous.measurable` across `[BorelSpace]`, `MeasureTheory.measure_union_le`,
and `SubadditiveCost.subadd`).
-/

namespace OpenTheory.Generative

open MeasureTheory
open scoped ENNReal NNReal

/-! ## Explicit `FormWF` derivations for Milestone 1 canonical ASTs on `ctxFull` -/

theorem hwf_termF : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termF tyXY :=
  NodeWF.var (by decide)

theorem hwf_termG : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termG tyYZ :=
  NodeWF.var (by decide)

theorem hwf_termX : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termX tyX :=
  NodeWF.var (by decide)

theorem hwf_termL1 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termL1 tyNNReal :=
  NodeWF.var (by decide)

theorem hwf_termL2 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termL2 tyNNReal :=
  NodeWF.var (by decide)

theorem hwf_termB1 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termB1 tyNat :=
  NodeWF.var (by decide)

theorem hwf_termB2 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termB2 tyNat :=
  NodeWF.var (by decide)

theorem hwf_termDelta1 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termDelta1 tyENNReal :=
  NodeWF.var (by decide)

theorem hwf_termDelta2 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termDelta2 tyENNReal :=
  NodeWF.var (by decide)

theorem hwf_termE1 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termE1 tySetX :=
  NodeWF.var (by decide)

theorem hwf_termE2 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termE2 tySetX :=
  NodeWF.var (by decide)

theorem hwf_termCompGF : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termCompGF tyXZ :=
  NodeWF.op (d := sig₀.ops[2]) (by decide) (by intro s hs; cases hs)
    (NodeWF.argCons hwf_termG (NodeWF.argCons hwf_termF NodeWF.argNil))

theorem hwf_termMulL2L1 : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termMulL2L1 tyNNReal :=
  NodeWF.op (d := sig₀.ops[3]) (by decide) (by intro s hs; cases hs)
    (NodeWF.argCons hwf_termL2 (NodeWF.argCons hwf_termL1 NodeWF.argNil))

theorem hwf_termAddDelta : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termAddDelta tyENNReal :=
  NodeWF.op (d := sig₀.ops[4]) (by decide) (by intro s hs; cases hs)
    (NodeWF.argCons hwf_termDelta1 (NodeWF.argCons hwf_termDelta2 NodeWF.argNil))

theorem hwf_termAddB : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termAddB tyNat :=
  NodeWF.op (d := sig₀.ops[5]) (by decide) (by intro s hs; cases hs)
    (NodeWF.argCons hwf_termB2 (NodeWF.argCons hwf_termB1 NodeWF.argNil))

theorem hwf_termUnionE : HasType sig₀ ctxFull.activeStructs ctxFull.freeTys termUnionE tySetX :=
  NodeWF.op (d := sig₀.ops[6]) (by decide) (by intro s hs; cases hs)
    (NodeWF.argCons hwf_termE1 (NodeWF.argCons hwf_termE2 NodeWF.argNil))

private theorem req_mem_full (i : Fin sig₀.preds.length) :
    ∀ s ∈ sig₀.preds[i].reqStructs, s ∈ ctxFull.activeStructs :=
  (structsSatisfied_eq_true_iff _ _).mp (by fin_cases i <;> decide)

theorem hwf_formContF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formContF :=
  NodeWF.pred (d := sig₀.preds[0]) (by decide) (req_mem_full ⟨0, by decide⟩)
    (NodeWF.argCons hwf_termF NodeWF.argNil)

theorem hwf_formContG : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formContG :=
  NodeWF.pred (d := sig₀.preds[1]) (by decide) (req_mem_full ⟨1, by decide⟩)
    (NodeWF.argCons hwf_termG NodeWF.argNil)

theorem hwf_formContGF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formContGF :=
  NodeWF.pred (d := sig₀.preds[2]) (by decide) (req_mem_full ⟨2, by decide⟩)
    (NodeWF.argCons hwf_termCompGF NodeWF.argNil)

theorem hwf_formLipF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formLipF :=
  NodeWF.pred (d := sig₀.preds[3]) (by decide) (req_mem_full ⟨3, by decide⟩)
    (NodeWF.argCons hwf_termL1 (NodeWF.argCons hwf_termF NodeWF.argNil))

theorem hwf_formLipG : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formLipG :=
  NodeWF.pred (d := sig₀.preds[4]) (by decide) (req_mem_full ⟨4, by decide⟩)
    (NodeWF.argCons hwf_termL2 (NodeWF.argCons hwf_termG NodeWF.argNil))

theorem hwf_formLipGF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formLipGF :=
  NodeWF.pred (d := sig₀.preds[5]) (by decide) (req_mem_full ⟨5, by decide⟩)
    (NodeWF.argCons hwf_termMulL2L1 (NodeWF.argCons hwf_termCompGF NodeWF.argNil))

theorem hwf_formMeasF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formMeasF :=
  NodeWF.pred (d := sig₀.preds[6]) (by decide) (req_mem_full ⟨6, by decide⟩)
    (NodeWF.argCons hwf_termF NodeWF.argNil)

theorem hwf_formMeasGF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formMeasGF :=
  NodeWF.pred (d := sig₀.preds[8]) (by decide) (req_mem_full ⟨8, by decide⟩)
    (NodeWF.argCons hwf_termCompGF NodeWF.argNil)

theorem hwf_formProbE1 : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formProbE1 :=
  NodeWF.pred (d := sig₀.preds[9]) (by decide) (req_mem_full ⟨9, by decide⟩)
    (NodeWF.argCons hwf_termE1 (NodeWF.argCons hwf_termDelta1 NodeWF.argNil))

theorem hwf_formProbE2 : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formProbE2 :=
  NodeWF.pred (d := sig₀.preds[9]) (by decide) (req_mem_full ⟨9, by decide⟩)
    (NodeWF.argCons hwf_termE2 (NodeWF.argCons hwf_termDelta2 NodeWF.argNil))

theorem hwf_formProbUnion : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formProbUnion :=
  NodeWF.pred (d := sig₀.preds[9]) (by decide) (req_mem_full ⟨9, by decide⟩)
    (NodeWF.argCons hwf_termUnionE (NodeWF.argCons hwf_termAddDelta NodeWF.argNil))

theorem hwf_formCostF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formCostF :=
  NodeWF.pred (d := sig₀.preds[10]) (by decide) (req_mem_full ⟨10, by decide⟩)
    (NodeWF.argCons hwf_termF (NodeWF.argCons hwf_termB1 NodeWF.argNil))

theorem hwf_formCostG : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formCostG :=
  NodeWF.pred (d := sig₀.preds[11]) (by decide) (req_mem_full ⟨11, by decide⟩)
    (NodeWF.argCons hwf_termG (NodeWF.argCons hwf_termB2 NodeWF.argNil))

theorem hwf_formCostGF : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys formCostGF :=
  NodeWF.pred (d := sig₀.preds[12]) (by decide) (req_mem_full ⟨12, by decide⟩)
    (NodeWF.argCons hwf_termCompGF (NodeWF.argCons hwf_termAddB NodeWF.argNil))

/-! ## Helper: denotation unfolding lemmas for `fullInterp` -/

abbrev mkEnvFull (c : FullCarrier)
    (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    Env (fullInterp c).toInterpretedSig ctxFull.freeTys :=
  (f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, PUnit.unit)

theorem denote_formContF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formContF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @Continuous c.X c.Y c.instMetricX.toUniformSpace.toTopologicalSpace
      c.instMetricY.toUniformSpace.toTopologicalSpace f := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formContF]
  rfl

theorem denote_formContG (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formContG
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @Continuous c.Y c.Z c.instMetricY.toUniformSpace.toTopologicalSpace
      c.instMetricZ.toUniformSpace.toTopologicalSpace g := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formContG]
  rfl

theorem denote_formContGF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formContGF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @Continuous c.X c.Z c.instMetricX.toUniformSpace.toTopologicalSpace
      c.instMetricZ.toUniformSpace.toTopologicalSpace (g ∘ f) := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formContGF]
  rfl

theorem denote_formLipF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formLipF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @LipschitzWith c.X c.Y c.instMetricX c.instMetricY L1 f := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formLipF]
  rfl

theorem denote_formLipG (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formLipG
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @LipschitzWith c.Y c.Z c.instMetricY c.instMetricZ L2 g := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formLipG]
  rfl

theorem denote_formLipGF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formLipGF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @LipschitzWith c.X c.Z c.instMetricX c.instMetricZ (L2 * L1) (g ∘ f) := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formLipGF]
  rfl

theorem denote_formMeasF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formMeasF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @Measurable c.X c.Y c.instMeasX c.instMeasY f := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formMeasF]
  rfl

theorem denote_formMeasGF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formMeasGF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    @Measurable c.X c.Z c.instMeasX c.instMeasZ (g ∘ f) := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formMeasGF]
  rfl

theorem denote_formProbE1 (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formProbE1
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.μ E1 ≤ d1 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formProbE1]
  rfl

theorem denote_formProbE2 (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formProbE2
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.μ E2 ≤ d2 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formProbE2]
  rfl

theorem denote_formProbUnion (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formProbUnion
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.μ (E1 ∪ E2) ≤ d1 + d2 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formProbUnion]
  rfl

theorem denote_formCostF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formCostF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.cost.costXY f ≤ B1 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formCostF]
  rfl

theorem denote_formCostG (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formCostG
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.cost.costYZ g ≤ B2 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formCostG]
  rfl

theorem denote_formCostGF (c : FullCarrier) (f : c.X → c.Y) (g : c.Y → c.Z) (x : c.X)
    (L1 L2 : ℝ≥0) (B1 B2 : ℕ) (d1 d2 : ℝ≥0∞) (E1 E2 : Set c.X) :
    denoteFormOrFalse (fullInterp c) ctxFull.activeStructs ctxFull.freeTys formCostGF
      (mkEnvFull c f g x L1 L2 B1 B2 d1 d2 E1 E2) ↔
    c.cost.costXZ (g ∘ f) ≤ B2 + B1 := by
  rw [denoteFormOrFalse_iff (fullInterp c) hwf_formCostGF]
  rfl

/-! ## Registered Milestone 1 Tier-2 Mathematical Rules (`m1Rules`) -/

def ruleLipComp : RuleSpec nSorts₀ where
  reqStructs := [stMetricX, stMetricY, stMetricZ]
  envTys := ctxFull.freeTys
  premises := [formLipF, formLipG]
  concl := formLipGF

def ruleLipContF : RuleSpec nSorts₀ where
  reqStructs := [stMetricX, stMetricY, stTopX, stTopY]
  envTys := ctxFull.freeTys
  premises := [formLipF]
  concl := formContF

def ruleLipContGF : RuleSpec nSorts₀ where
  reqStructs := [stMetricX, stMetricZ, stTopX, stTopZ]
  envTys := ctxFull.freeTys
  premises := [formLipGF]
  concl := formContGF

def ruleContComp : RuleSpec nSorts₀ where
  reqStructs := [stTopX, stTopY, stTopZ]
  envTys := ctxFull.freeTys
  premises := [formContF, formContG]
  concl := formContGF

def ruleContMeasF : RuleSpec nSorts₀ where
  reqStructs := [stTopX, stTopY, stMeasX, stMeasY, stBorelX, stBorelY]
  envTys := ctxFull.freeTys
  premises := [formContF]
  concl := formMeasF

def ruleContMeasGF : RuleSpec nSorts₀ where
  reqStructs := [stTopX, stTopZ, stMeasX, stMeasZ, stBorelX, stBorelZ]
  envTys := ctxFull.freeTys
  premises := [formContGF]
  concl := formMeasGF

def ruleProbUnion : RuleSpec nSorts₀ where
  reqStructs := [stProbX]
  envTys := ctxFull.freeTys
  premises := [formProbE1, formProbE2]
  concl := formProbUnion

def ruleCostComp : RuleSpec nSorts₀ where
  reqStructs := [stCost]
  envTys := ctxFull.freeTys
  premises := [formCostF, formCostG]
  concl := formCostGF

/-- Complete Milestone 1 registered Tier-2 rule table (indices 0..7). -/
def m1Rules : List (RuleSpec nSorts₀) :=
  [ ruleLipComp, ruleLipContF, ruleLipContGF, ruleContComp,
    ruleContMeasF, ruleContMeasGF, ruleProbUnion, ruleCostComp ]

/-! ## Soundness proofs against `fullModelFamily` (Mathlib-backed!) -/

theorem ruleLipComp_sound : RuleSound fullModelFamily ruleLipComp := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Y := c.instMetricY
  let _ : PseudoEMetricSpace c.Z := c.instMetricZ
  have hf : LipschitzWith L1 f :=
    (denote_formLipF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formLipF (List.Mem.head _))
  have hg : LipschitzWith L2 g :=
    (denote_formLipG c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formLipG (List.Mem.tail _ (List.Mem.head _)))
  exact (denote_formLipGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr (hg.comp hf)

theorem ruleLipContF_sound : RuleSound fullModelFamily ruleLipContF := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Y := c.instMetricY
  have hf : LipschitzWith L1 f :=
    (denote_formLipF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formLipF (List.Mem.head _))
  exact (denote_formContF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr hf.continuous

theorem ruleLipContGF_sound : RuleSound fullModelFamily ruleLipContGF := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Z := c.instMetricZ
  have hgf : LipschitzWith (L2 * L1) (g ∘ f) :=
    (denote_formLipGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formLipGF (List.Mem.head _))
  exact (denote_formContGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr hgf.continuous

theorem ruleContComp_sound : RuleSound fullModelFamily ruleContComp := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Y := c.instMetricY
  let _ : PseudoEMetricSpace c.Z := c.instMetricZ
  have hf : Continuous f :=
    (denote_formContF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formContF (List.Mem.head _))
  have hg : Continuous g :=
    (denote_formContG c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formContG (List.Mem.tail _ (List.Mem.head _)))
  exact (denote_formContGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr (hg.comp hf)

theorem ruleContMeasF_sound : RuleSound fullModelFamily ruleContMeasF := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Y := c.instMetricY
  let _ : MeasurableSpace c.X := c.instMeasX
  let _ : MeasurableSpace c.Y := c.instMeasY
  let _ : BorelSpace c.X := c.instBorelX
  let _ : BorelSpace c.Y := c.instBorelY
  have hf : Continuous f :=
    (denote_formContF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formContF (List.Mem.head _))
  exact (denote_formMeasF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr hf.measurable

theorem ruleContMeasGF_sound : RuleSound fullModelFamily ruleContMeasGF := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : PseudoEMetricSpace c.X := c.instMetricX
  let _ : PseudoEMetricSpace c.Z := c.instMetricZ
  let _ : MeasurableSpace c.X := c.instMeasX
  let _ : MeasurableSpace c.Z := c.instMeasZ
  let _ : BorelSpace c.X := c.instBorelX
  let _ : BorelSpace c.Z := c.instBorelZ
  have hgf : Continuous (g ∘ f) :=
    (denote_formContGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formContGF (List.Mem.head _))
  exact (denote_formMeasGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr hgf.measurable

theorem ruleProbUnion_sound : RuleSound fullModelFamily ruleProbUnion := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  let _ : MeasurableSpace c.X := c.instMeasX
  have h1 : c.μ E1 ≤ d1 :=
    (denote_formProbE1 c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formProbE1 (List.Mem.head _))
  have h2 : c.μ E2 ≤ d2 :=
    (denote_formProbE2 c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formProbE2 (List.Mem.tail _ (List.Mem.head _)))
  exact (denote_formProbUnion c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr
    ((measure_union_le E1 E2).trans (add_le_add h1 h2))

theorem ruleCostComp_sound : RuleSound fullModelFamily ruleCostComp := by
  intro _ c ρ hhyps
  change (c.X → c.Y) × (c.Y → c.Z) × c.X × ℝ≥0 × ℝ≥0 × ℕ × ℕ × ℝ≥0∞ × ℝ≥0∞ × Set c.X × Set c.X × PUnit at ρ
  rcases ρ with ⟨f, g, x, L1, L2, B1, B2, d1, d2, E1, E2, ⟨⟩⟩
  have h1 : c.cost.costXY f ≤ B1 :=
    (denote_formCostF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formCostF (List.Mem.head _))
  have h2 : c.cost.costYZ g ≤ B2 :=
    (denote_formCostG c f g x L1 L2 B1 B2 d1 d2 E1 E2).mp (hhyps formCostG (List.Mem.tail _ (List.Mem.head _)))
  exact (denote_formCostGF c f g x L1 L2 B1 B2 d1 d2 E1 E2).mpr
    ((c.cost.subadd g f).trans (Nat.add_le_add h2 h1))

/-- Unified soundness of the entire Milestone 1 Tier-2 rule table `m1Rules`. -/
theorem m1Rules_sound : ∀ r ∈ m1Rules, RuleSound fullModelFamily r := by
  intro r hr
  simp only [m1Rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruleLipComp_sound
  · exact ruleLipContF_sound
  · exact ruleLipContGF_sound
  · exact ruleContComp_sound
  · exact ruleContMeasF_sound
  · exact ruleContMeasGF_sound
  · exact ruleProbUnion_sound
  · exact ruleCostComp_sound

end OpenTheory.Generative

