import Foundations.Generative.AtlasMeta
import Theory.Generative.Milestone1
import Checks.MLP
import Scopes.OnRegion
import Specs.HeldOut
import Specs.PoolRate
import Specs.JudgedRate
import Specs.RateGap
import Specs.Regions
import Specs.QuantizedMLP.Occam
import Specs.QuantizedMLP.PACBayes

/-! # Specification Claims & Frozen M1 Manifest (`Specs/Generative/SpecClaimsManifest.lean`)

Provides:
1. Frozen Milestone 1 canonical context/proposition lists and well-formedness summary
   (`m1Contexts`, `m1CorePropositions`, `m1CorePropositions_all_wf`).
2. Decentralized `specClaimsManifest : AtlasModuleManifest` indexing all 9 formal specification
   claim cards in `specs/claims/*.md` for direct `.olean` auditing by `tools/generative/Engine/`.
-/

namespace OpenTheory.Specs.Generative

open OpenTheory.Generative

/-- Canonical list of all Milestone 1 structural extension DAG contexts rooted at `ctxBare`. -/
def m1Contexts : List (Ctx sig₀) :=
  [ ctxBare, ctxTop, ctxMetric, ctxMeas, ctxProb, ctxCost, ctxBorelProb, ctxFull ]

/-- Canonical list of Milestone 1 distinguished propositions on `ctxFull`. -/
def m1CorePropositions : List (String × RawNode sig₀.nSorts) :=
  [ ("formContF", formContF),
    ("formContG", formContG),
    ("formContGF", formContGF),
    ("formLipF", formLipF),
    ("formLipG", formLipG),
    ("formLipGF", formLipGF),
    ("formMeasF", formMeasF),
    ("formMeasGF", formMeasGF),
    ("formProbE1", formProbE1),
    ("formProbE2", formProbE2),
    ("formProbUnion", formProbUnion),
    ("formCostF", formCostF),
    ("formCostG", formCostG),
    ("formCostGF", formCostGF) ]

/-- Every Milestone 1 distinguished proposition is kernel-checked well-formed on `ctxFull`. -/
theorem m1CorePropositions_all_wf :
    ∀ p ∈ m1CorePropositions, FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys p.2 := by
  intro p hp
  simp only [m1CorePropositions, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hwf_formContF
  · exact hwf_formContG
  · exact hwf_formContGF
  · exact hwf_formLipF
  · exact hwf_formLipG
  · exact hwf_formLipGF
  · exact hwf_formMeasF
  · exact hwf_formMeasGF
  · exact hwf_formProbE1
  · exact hwf_formProbE2
  · exact hwf_formProbUnion
  · exact hwf_formCostF
  · exact hwf_formCostG
  · exact hwf_formCostGF

/-- Decentralized manifest covering all 9 formal specification claim cards in `specs/claims/*.md`. -/
def specClaimsManifest : AtlasModuleManifest :=
  { manifestId := "core-spec-claims"
    scope := .coreGeneral
    coveredModules :=
      [ "Specs.HeldOut", "Specs.PoolRate", "Specs.JudgedRate", "Specs.RateGap",
        "Specs.QuantizedMLP.Occam", "Specs.QuantizedMLP.PACBayes",
        "Scopes.OnRegion", "Checks.MLP", "Specs.Generative.SpecClaimsManifest" ]
    specClaims :=
      [ { id := "heldout-error",
          cardPath := "specs/claims/heldout-error.md",
          observable := "wrong",
          domain := "distribution",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["iid"],
          regionLean := "statement",
          atlasCards := ["demo-heldout-certificate"],
          soundLeanDecls := ["OpenTheory.heldOut_sound", "OpenTheory.heldOut_sound_setting"],
          leanDecls :=
            [ "OpenTheory.HeldOut.Claim", "OpenTheory.HeldOut.Claim.of_tail",
              "OpenTheory.heldOut_sound", "OpenTheory.heldOut_sound_setting" ],
          sequentDecls := ["OpenTheory.heldOut_sound_setting", "OpenTheory.heldOut_sound"] },
        { id := "judged-rate",
          cardPath := "specs/claims/judged-rate.md",
          observable := "event",
          domain := "pool",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "informal",
          atlasCards := ["design-judged-rate"],
          soundLeanDecls := ["OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound"],
          leanDecls :=
            [ "OpenTheory.JudgedRate.Claim", "OpenTheory.JudgedRate.Claim.sound",
              "OpenTheory.JudgedRate.Claim.sound_alarms", "OpenTheory.JudgedRate.bad_frac",
              "OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound" ],
          sequentDecls := ["OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound"] },
        { id := "mlp-exact",
          cardPath := "specs/claims/mlp-exact.md",
          observable := "exact-output",
          domain := "region",
          aggregate := "all",
          assuranceLevel := "experimental",
          region := [],
          regionLean := "statement",
          atlasCards := [],
          soundLeanDecls := [],
          leanDecls := ["OpenTheory.Checks.MLP.check"],
          sequentDecls := [] },
        { id := "occam-code-error",
          cardPath := "specs/claims/occam-code-error.md",
          observable := "wrong",
          domain := "distribution",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["iid"],
          regionLean := "informal",
          atlasCards := ["occam-binomial"],
          soundLeanDecls := [],
          leanDecls := ["OpenTheory.QuantizedMLP.selected_code_certificate"],
          sequentDecls := ["OpenTheory.QuantizedMLP.selected_code_certificate"] },
        { id := "pacbayes-error",
          cardPath := "specs/claims/pacbayes-error.md",
          observable := "wrong",
          domain := "distribution",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["iid"],
          regionLean := "informal",
          atlasCards := ["catoni-pac-bayes"],
          soundLeanDecls := [],
          leanDecls := ["OpenTheory.PACBayes.catoni_pacBayes", "OpenTheory.QuantizedMLP.mlp_pacBayes"],
          sequentDecls := ["OpenTheory.PACBayes.catoni_pacBayes", "OpenTheory.QuantizedMLP.mlp_pacBayes"] },
        { id := "pool-rate",
          cardPath := "specs/claims/pool-rate.md",
          observable := "event",
          domain := "pool",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "informal",
          atlasCards := ["design-pool-rate"],
          soundLeanDecls := ["OpenTheory.poolRate_sound"],
          leanDecls :=
            [ "OpenTheory.PoolRate.Claim", "OpenTheory.PoolRate.Claim.of_poolCheck",
              "OpenTheory.DesignSampling.rate_sound", "OpenTheory.poolRate_sound" ],
          sequentDecls := ["OpenTheory.poolRate_sound", "OpenTheory.DesignSampling.rate_sound"] },
        { id := "rate-gap",
          cardPath := "specs/claims/rate-gap.md",
          observable := "event",
          domain := "pool × pool",
          aggregate := "gapLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "informal",
          atlasCards := [],
          soundLeanDecls := ["OpenTheory.RateGap.gap_sound"],
          leanDecls :=
            [ "OpenTheory.RateGap.Claim", "OpenTheory.RateGap.target_gap",
              "OpenTheory.PoolRate.Claim.of_poolCheck", "OpenTheory.RateGap.gap_sound" ],
          sequentDecls := ["OpenTheory.RateGap.gap_sound"] },
        { id := "rate-ratio",
          cardPath := "specs/claims/rate-ratio.md",
          observable := "event",
          domain := "pool × pool",
          aggregate := "ratioGe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "informal",
          atlasCards := [],
          soundLeanDecls := ["OpenTheory.RateGap.ratio_sound"],
          leanDecls :=
            [ "OpenTheory.RateGap.Claim", "OpenTheory.RateGap.target_ratio",
              "OpenTheory.PoolRate.Claim.of_poolCheck", "OpenTheory.RateGap.ratio_sound" ],
          sequentDecls := ["OpenTheory.RateGap.ratio_sound"] },
        { id := "robust-region",
          cardPath := "specs/claims/robust-region.md",
          observable := "predicts",
          domain := "region",
          aggregate := "all",
          assuranceLevel := "theorem",
          region := [],
          regionLean := "statement",
          atlasCards := [],
          soundLeanDecls := ["OpenTheory.onRegion_sound"],
          leanDecls :=
            [ "OpenTheory.OnRegion.certify", "OpenTheory.OnRegion.certify_sound",
              "OpenTheory.OnRegion.robust_of_certify", "OpenTheory.onRegion_sound" ],
          sequentDecls := ["OpenTheory.onRegion_sound", "OpenTheory.OnRegion.certify_sound"] } ] }

/-- Additive manifest upgrading the 6 formerly-informal `specs/claims/` cards with their proved
`Sound` bridges and `region_lean = "statement"` theorems from `Specs.Regions`. Keeps the locked
`specClaimsManifest` untouched; `BridgeClassify.buildSpecClaimsJson` unions entries by claim id. -/
def specClaimsRegionsManifest : AtlasModuleManifest :=
  { manifestId := "core-spec-claims-regions"
    scope := .coreGeneral
    coveredModules := ["Specs.Regions", "Specs.Cells"]
    specClaims :=
      [ { id := "judged-rate",
          cardPath := "specs/claims/judged-rate.md",
          observable := "event",
          domain := "pool",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "statement",
          atlasCards := ["design-judged-rate"],
          soundLeanDecls :=
            [ "OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound",
              "OpenTheory.judgedRate_sound_design", "OpenTheory.judgedRate_alarms_sound_design" ],
          leanDecls :=
            [ "OpenTheory.judgedRate_sound_design", "OpenTheory.judgedRate_alarms_sound_design" ],
          sequentDecls :=
            [ "OpenTheory.judgedRate_sound_design", "OpenTheory.judgedRate_alarms_sound_design" ] },
        { id := "occam-code-error",
          cardPath := "specs/claims/occam-code-error.md",
          observable := "wrong",
          domain := "distribution",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["iid"],
          regionLean := "statement",
          atlasCards := ["occam-binomial"],
          soundLeanDecls := ["OpenTheory.occamCode_sound", "OpenTheory.occamCode_sound_setting"],
          leanDecls := ["OpenTheory.occamCode_sound", "OpenTheory.occamCode_sound_setting"],
          sequentDecls := ["OpenTheory.occamCode_sound", "OpenTheory.occamCode_sound_setting"] },
        { id := "pacbayes-error",
          cardPath := "specs/claims/pacbayes-error.md",
          observable := "wrong",
          domain := "distribution",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["iid"],
          regionLean := "statement",
          atlasCards := ["catoni-pac-bayes"],
          soundLeanDecls := ["OpenTheory.pacBayes_sound", "OpenTheory.pacBayes_sound_setting"],
          leanDecls := ["OpenTheory.pacBayes_sound", "OpenTheory.pacBayes_sound_setting"],
          sequentDecls := ["OpenTheory.pacBayes_sound", "OpenTheory.pacBayes_sound_setting"] },
        { id := "pool-rate",
          cardPath := "specs/claims/pool-rate.md",
          observable := "event",
          domain := "pool",
          aggregate := "meanLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "statement",
          atlasCards := ["design-pool-rate"],
          soundLeanDecls := ["OpenTheory.poolRate_sound", "OpenTheory.poolRate_sound_design"],
          leanDecls := ["OpenTheory.poolRate_sound_design"],
          sequentDecls := ["OpenTheory.poolRate_sound_design"] },
        { id := "rate-gap",
          cardPath := "specs/claims/rate-gap.md",
          observable := "event",
          domain := "pool × pool",
          aggregate := "gapLe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "statement",
          atlasCards := ["design-rate-gap"],
          soundLeanDecls := ["OpenTheory.RateGap.gap_sound", "OpenTheory.gap_sound_design"],
          leanDecls := ["OpenTheory.gap_sound_design"],
          sequentDecls := ["OpenTheory.gap_sound_design"] },
        { id := "rate-ratio",
          cardPath := "specs/claims/rate-ratio.md",
          observable := "event",
          domain := "pool × pool",
          aggregate := "ratioGe",
          assuranceLevel := "verified",
          region := ["design-based"],
          regionLean := "statement",
          atlasCards := ["design-rate-ratio"],
          soundLeanDecls := ["OpenTheory.RateGap.ratio_sound", "OpenTheory.ratio_sound_design"],
          leanDecls := ["OpenTheory.ratio_sound_design"],
          sequentDecls := ["OpenTheory.ratio_sound_design"] } ] }

end OpenTheory.Specs.Generative
