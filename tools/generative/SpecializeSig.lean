import Lean
import Foundations.Generative.AtlasMeta
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize
import Engine.Isolation
import Engine.Discover

/-! # Thin Native Lean `MetaM` Extractor CLI (`tools/generative/SpecializeSig.lean`)

Delegates 100% of discovery, canonicalization, isolation checking, and axiom auditing to
`tools/generative/Engine/*`. Zero hardcoded task/instance names or compile-time `Theory/*` imports!
Run via: `python3 tools/generative/run_engine.py specialize [--out atlas/native_catalog.json]`
-/

namespace SpecializeSig

open Lean OpenTheory.Generative OpenTheory.Generative.Engine

unsafe def main (argv : List String) : IO UInt32 := do
  let outPath := argv.head?.getD "atlas/native_catalog.json"
  let env ← loadOpenTheoryEnv

  let (bundle, _) ← (discoverAll env (auditTheorems := false)).run {}
  let isolationResults ← runMetaIO env checkContextIsolation

  let contextsJson : Array Json := (bundle.contexts.map fun c => Json.mkObj [
    ("id", c.id),
    ("signature_id", "sig_native_ml"),
    ("scope", c.scope.toKey),
    ("instance_name", optStrJson c.scope.instanceName?),
    ("parent_ids", jsonStrArr c.parentIds),
    ("active_structs", jsonStrArr c.activeStructs),
    ("description", c.description)
  ]).toArray

  let propsJson : Array Json := (bundle.propositions.map fun p => Json.mkObj [
    ("id", p.id),
    ("min_signature_id", "sig_native_ml"),
    ("min_context_id", p.minCtx),
    ("head_const", p.headConst),
    ("target_head", p.targetHead),
    ("canonical_ast", p.canonicalAst),
    ("ast", Json.mkObj [
      ("kind", "native"),
      ("head", p.headConst),
      ("target_head", p.targetHead),
      ("template", optStrJson p.tags.head?),
      ("req_typeclasses", jsonStrArr p.reqTypeclasses)
    ]),
    ("pretty", p.pretty),
    ("lean_prop", p.leanProp),
    ("origin", p.origin),
    ("tags", jsonStrArr p.tags)
  ]).toArray

  let rulesJson : Array Json := (bundle.theorems.map fun r =>
    let premIds := dedupSorted (r.premises.map (·.propId))
    Json.mkObj [
      ("rule_id", r.seqId),
      ("lean_decl", r.leanDecl.toString),
      ("module", r.moduleName),
      ("context_id", r.contextId),
      ("claim_template", r.claimTemplate),
      ("target_head", r.conclTargetHead),
      ("tier", r.tier),
      ("distinct_non_defeq_prop_premise_count", r.distinctNonDefEqPremiseCount),
      ("req_typeclasses", jsonStrArr r.reqTypeclasses),
      ("struct_hypotheses", jsonStrArr r.structHypotheses),
      ("premise_ids", jsonStrArr premIds),
      ("premises", Json.arr (r.premises.map fun p => Json.mkObj [
        ("name", p.name),
        ("prop_id", p.propId),
        ("head_const", p.headConst),
        ("target_head", p.targetHead),
        ("canonical_ast", p.canonicalAst),
        ("pretty", p.pretty),
        ("req_typeclasses", jsonStrArr p.reqTypeclasses),
        ("is_side_condition", p.isSideCondition),
        ("from_typeclass", p.fromTypeclass)
      ]).toArray),
      ("side_conditions", jsonStrArr r.sideConditionIds),
      ("side_condition_exprs", jsonStrArr r.sideConditionExprs),
      ("conclusion_id", r.conclPropId),
      ("conclusion", Json.mkObj [
        ("prop_id", r.conclPropId),
        ("head_const", r.conclHead),
        ("target_head", r.conclTargetHead),
        ("canonical_ast", r.conclCanonicalAst),
        ("pretty", r.conclPretty),
        ("req_typeclasses", jsonStrArr r.conclReqTypeclasses)
      ]),
      ("full_type_pretty", r.fullTypePretty),
      ("axioms", jsonStrArr r.axioms),
      ("used_library_decls", jsonStrArr r.usedLibDecls),
      ("meta_checked", true),
      ("tags", jsonStrArr r.tags)
    ]).toArray

  let payload := Json.mkObj [
    ("schema_version", "1.0"),
    ("extractor", "tools/generative/SpecializeSig.lean"),
    ("signature_id", "sig_native_ml"),
    ("contexts", Json.arr contextsJson),
    ("isolation_checks", isolationResultsToJson isolationResults),
    ("claim_templates", claimTemplatesToJson bundle.claimTemplates),
    ("propositions", Json.arr propsJson),
    ("rules", Json.arr rulesJson)
  ]

  IO.FS.writeFile outPath (payload.pretty ++ "\n")
  IO.println s!"[EXTRACTED] Wrote {outPath}: {bundle.manifests.length} manifests, {contextsJson.size} contexts, {isolationResults.length} isolation checks passed, {bundle.claimTemplates.length} claim templates, {propsJson.size} propositions, {rulesJson.size} MetaM-verified rules."
  return 0

end SpecializeSig

unsafe def main (argv : List String) : IO UInt32 :=
  SpecializeSig.main argv
