"""Unit tests for the kernel-driven Two-Lens Frontier Open-Theorem Queue (`tools/frontier_queue.py`)."""
from __future__ import annotations

import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

import frontier_queue as fq  # noqa: E402

FORBIDDEN_TASK_TOKENS = (
    "ModArith",
    "SparseParity",
    "RelabelledModAdd",
    "FoldedModAdd",
    "Digits8x8",
)


def _mini_taxonomy() -> dict:
    """Minimal kernel-exported `taxonomy_claim_forms` fixture."""
    return {
        "source": "formal/core/Problems/Taxonomy.lean",
        "families": ["identifiability", "generalization", "bridge"],
        "stages": ["worldData", "inferenceDeployment"],
        "settings": ["batch", "stream"],
        "operators": ["valueBound", "testabilityNoGo"],
        "quantifiers": ["deterministic", "highProb", "expectation", "asymptotic", "minimax", "existential"],
        "modalities": ["upper", "lower", "exact", "nogo"],
        "observables": [
            {
                "id": "identifiability",
                "family": "identifiability",
                "stage": "worldData",
                "primary_operator": "testabilityNoGo",
                "is_quantitative": False,
            },
            {
                "id": "generalization",
                "family": "generalization",
                "stage": "inferenceDeployment",
                "primary_operator": "valueBound",
                "is_quantitative": True,
            },
            {
                "id": "bridgeTestability",
                "family": "bridge",
                "stage": "worldData",
                "primary_operator": "testabilityNoGo",
                "is_quantitative": False,
            },
        ],
        "total_count": 6,
        "admissible_count": 5,
        "inadmissible_count": 1,
        "claim_forms": [
            ["batch", "generalization", "upper", True, None],
            ["batch", "generalization", "lower", True, None],
            ["stream", "generalization", "upper", True, None],
            ["batch", "identifiability", "exact", True, None],
            ["batch", "bridgeTestability", "upper", True, None],
            ["batch", "generalization", "exact", False, "generalization is not exact"],
        ],
    }


def _make_mini_atlas(tmpdir: Path, *, mutated: bool = False) -> Path:
    """Create a minimal synthetic 3-zoom atlas/ for testing kernel-driven self-draining behavior."""
    atlas_dir = tmpdir / "atlas"
    fam_dir = atlas_dir / "families"
    fam_dir.mkdir(parents=True, exist_ok=True)
    tax = _mini_taxonomy()

    bounded_const = "OpenTheory.Assumptions.Learner.Objective.Bounded01"
    iid_const = "OpenTheory.Assumptions.World.Sampling.IID"
    unbridged_const = "OpenTheory.Assumptions.World.Task.DemoProp"

    strategic = {
        "schema_version": "atlas-v3",
        "certified_by": "tools/atlas_engine/CertifyAtlas.lean",
        "totals": {
            "pareto_frontier_count": 1,
            "open_claims_count": 0,
            "bridge_matrix_cells": 1,
            "rate_brackets_total": 1,
            "rate_brackets_sharp": 1 if mutated else 0,
        },
    }
    (atlas_dir / "strategic.json").write_text(json.dumps(strategic), encoding="utf-8")

    discovered_families = [
        {
            "decl": "OpenTheory.Theorems.Generalization.Demo.sampleExp",
            "module": "Theorems.Generalization.Demo",
            "scope": "core-general",
            "family": "generalization",
            "observable": "generalization",
            "operator": "valueBound",
            "quantifier": "expectation",
            "modality": "upper",
            "setting": "batch",
            "setup_head": "OpenTheory.Objects.Setup.BatchSetup",
            "region_conjuncts": [
                {"const": bounded_const, "kind": "assumption"},
                {"const": iid_const, "kind": "assumption"},
                {"const": unbridged_const, "kind": "assumption"},
            ],
            "curated_id": "gen.sample_exp",
            "auto_pareto": True,
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
        },
        # Unregistered auto-discovered TheoremFamily (not in curated manifests!)
        {
            "decl": "OpenTheory.Theorems.Generalization.Demo.autoOnlyStream",
            "module": "Theorems.Generalization.Demo",
            "scope": "core-general",
            "family": "generalization",
            "observable": "generalization",
            "operator": "valueBound",
            "quantifier": "highProb",
            "modality": "upper",
            "setting": "stream",
            "setup_head": "OpenTheory.Objects.Setup.StreamSetup",
            "region_conjuncts": [
                {"const": unbridged_const, "kind": "assumption"},
                {"const": iid_const, "kind": "assumption"},
            ],
            "curated_id": None,
            "auto_pareto": True,
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
        },
    ]
    if mutated:
        discovered_families.append(
            {
                "decl": "OpenTheory.Theorems.Generalization.Demo.sampleHP",
                "module": "Theorems.Generalization.Demo",
                "scope": "core-general",
                "family": "generalization",
                "observable": "generalization",
                "operator": "valueBound",
                "quantifier": "highProb",
                "modality": "upper",
                "setting": "batch",
                "setup_head": "OpenTheory.Objects.Setup.BatchSetup",
                "region_conjuncts": [
                    {"const": bounded_const, "kind": "assumption"},
                    {"const": iid_const, "kind": "assumption"},
                ],
                "curated_id": "gen.sample_hp",
                "auto_pareto": True,
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
            }
        )

    formal_index = {
        "schema_version": "atlas-v3",
        "certified_by": "tools/atlas_engine/CertifyAtlas.lean",
        "axiom_table": ["Classical.choice", "Quot.sound", "propext"],
        "taxonomy_claim_forms": tax,
        "discovered_theorem_families": discovered_families,
        "discovered_dominance_edges": [],
        "modules": [],
    }
    (atlas_dir / "formal-index.json").write_text(json.dumps(formal_index), encoding="utf-8")

    for fam in tax["families"]:
        by_q = {q: [] for q in tax["quantifiers"]}
        brackets = []
        bridge_matrix = []

        if fam == "generalization":
            entry = {
                "id": "gen.sample_exp",
                "decl": "OpenTheory.Theorems.Generalization.Demo.sampleExp",
                "module": "Theorems.Generalization.Demo",
                "family": "generalization",
                "observable": "generalization",
                "operator": "valueBound",
                "quantifier": "expectation",
                "modality": "upper",
                "setting": "batch",
                "scope": "core-general",
                "region_primitives": ["Objective.Bounded01", "Sampling.IID"],
                "kernel_setup_head": "OpenTheory.Objects.Setup.BatchSetup",
                "kernel_region_conjuncts": [
                    {"const": bounded_const, "kind": "assumption"},
                    {"const": iid_const, "kind": "assumption"},
                    {"const": unbridged_const, "kind": "assumption"},
                ],
                "kernel_countermodel_consts": [bounded_const] if mutated else [],
                "countermodel_decls": (
                    ["OpenTheory.Theorems.Witnesses.Minimality.cm_demo"] if mutated else []
                ),
                "pareto": True,
                "statement_summary": "Demo expectation generalization bound.",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "verified": True,
            }
            by_q["expectation"].append(entry)
            if mutated:
                by_q["highProb"].append(
                    {
                        **entry,
                        "id": "gen.sample_hp",
                        "decl": "OpenTheory.Theorems.Generalization.Demo.sampleHP",
                        "quantifier": "highProb",
                    }
                )
            brackets.append(
                {
                    "id": "rb.gen.demo",
                    "observable": "generalization",
                    "scope": "core-general",
                    "region_label": "Demo bounded IID region",
                    "lower_decl": "OpenTheory.Theorems.Limits.Demo.lower" if mutated else None,
                    "lower_rate": "Omega(1/sqrt(n))" if mutated else "Open",
                    "upper_decl": "OpenTheory.Theorems.Generalization.Demo.sampleExp",
                    "upper_rate": "O(1/sqrt(n))",
                    "sharp": mutated,
                    "gap_note": "Demo bracket",
                    "axioms": ["Classical.choice", "Quot.sound", "propext"],
                    "verified": True,
                }
            )
        elif fam == "bridge":
            bridge_matrix.append(
                {
                    "id": "bm.demo_gap",
                    "axis": "task",
                    "primitive": "Task.DemoProp",
                    "access": "samples",
                    "metric": "tv",
                    "status": "testable" if mutated else "openGap",
                    "cert_decl": "OpenTheory.Theorems.Bridge.Demo.cert" if mutated else None,
                    "cert_kind": "blackBoxTesterCert" if mutated else None,
                    "kernel_cert_constants": [unbridged_const] if mutated else [],
                    "transfer_decl": None,
                    "transfer_channel": None,
                    "residual_assumptions": [],
                    "complexity": "O(1/eps^2)",
                    "scope": "core-general",
                    "notes": "Demo bridge cell.",
                    "axioms": ["Classical.choice", "Quot.sound", "propext"],
                    "verified": True,
                }
            )

        fdata = {
            "schema_version": "atlas-v3",
            "certified_by": "tools/atlas_engine/CertifyAtlas.lean",
            "family": fam,
            "summary": {
                "pareto_frontier_count": sum(len(v) for v in by_q.values()),
                "dominance_edges_count": 0,
                "dominance_max_depth": 0,
                "open_claims_count": 0,
            },
            "pareto_frontier": {"by_quantifier": by_q},
            "dominance_dag": {"max_depth": 0, "pareto_antichain_verified": True, "nodes": [], "edges": []},
            "rate_brackets": brackets,
            "open_frontiers": {
                "open_conjectures": [],
                "quantifier_gaps": [],
                "rate_bracket_gaps": [b for b in brackets if not b["sharp"]],
                "bridge_gaps": [c for c in bridge_matrix if c["status"] in {"openGap", "untestable"}],
            },
        }
        if fam == "bridge":
            fdata["systematic_bridge_matrix"] = bridge_matrix
        (fam_dir / f"{fam}.json").write_text(json.dumps(fdata), encoding="utf-8")

    return atlas_dir


class FrontierQueueTests(unittest.TestCase):
    def test_zero_duplicated_taxonomy_and_task_agnostic(self) -> None:
        src = (ROOT / "tools" / "frontier_queue.py").read_text(encoding="utf-8")
        pattern = re.compile(r"\b(?:" + "|".join(FORBIDDEN_TASK_TOKENS) + r")\b")
        self.assertEqual(pattern.findall(src), [])
        # Ensure `na_reason` is NOT duplicated in Python — comes strictly from Lean's formal-index.json
        self.assertNotIn("def na_reason(", src)

    def test_auto_discovery_and_kernel_constant_self_draining(self) -> None:
        with tempfile.TemporaryDirectory() as d1, tempfile.TemporaryDirectory() as d2:
            a_before = _make_mini_atlas(Path(d1), mutated=False)
            a_after = _make_mini_atlas(Path(d2), mutated=True)

            q_before = fq.generate_queue(a_before)
            q_after = fq.generate_queue(a_after)

            # Unregistered auto-discovered `autoOnlyStream` populates `(stream, generalization, upper)`!
            gt = q_before["outside_in"]["grid_totals"]
            self.assertEqual(gt["populated_by_pareto"], 2)
            self.assertEqual(gt["populated_by_curated"], 1)

            ids_before = {t.id for t in q_before["inside_out"]}
            ids_after = {t.id for t in q_after["inside_out"]}

            # 1. Exact Lean-constant countermodel (`kernel_countermodel_consts`) drains drop_one for Bounded01
            self.assertIn("io.drop1.gen_sample_exp.objective_bounded01", ids_before)
            self.assertNotIn("io.drop1.gen_sample_exp.objective_bounded01", ids_after)
            # 2. High-prob lift drains quantifier_lift target
            self.assertIn("io.qlift.gen_sample_exp.highprob", ids_before)
            self.assertNotIn("io.qlift.gen_sample_exp.highprob", ids_after)
            # 3. Sealing bracket drains open bracket target
            self.assertIn("io.bracket.rb_gen_demo", ids_before)
            self.assertNotIn("io.bracket.rb_gen_demo", ids_after)
            # 4. Closing openGap + kernel_cert_constants drains BOTH openGap AND unbridged-const target!
            self.assertIn("io.bridge.opengap.bm_demo_gap", ids_before)
            self.assertNotIn("io.bridge.opengap.bm_demo_gap", ids_after)
            self.assertIn("io.bridge.unbridged.task_demoprop", ids_before)
            self.assertNotIn("io.bridge.unbridged.task_demoprop", ids_after)

    def test_live_atlas_kernel_taxonomy_and_determinism(self) -> None:
        atlas_dir = ROOT / "atlas"
        if not (atlas_dir / "formal-index.json").is_file():
            self.skipTest("atlas/formal-index.json not present")

        r1 = fq.generate_queue(atlas_dir)
        r2 = fq.generate_queue(atlas_dir)
        tax: fq.TaxonomyData = r1["snapshot"].taxonomy

        # Exact 882-cell kernel-exported taxonomy partition
        self.assertEqual(len(tax.families), 9)
        self.assertEqual(len(tax.observables), 21)
        self.assertEqual(len(tax.settings), 7)
        self.assertEqual(len(tax.modalities), 6)
        self.assertEqual(len(tax.admissible_cells) + len(tax.inadmissible_cells), 882)
        self.assertEqual(len(tax.admissible_cells), 615)
        self.assertEqual(len(tax.inadmissible_cells), 267)

        # Deterministic ordering across runs
        self.assertEqual([t.id for t in r1["inside_out"]], [t.id for t in r2["inside_out"]])
        self.assertEqual(
            [t.id for t in r1["outside_in"]["blank_targets"]],
            [t.id for t in r2["outside_in"]["blank_targets"]],
        )

        # Zero-sorry Lean OpenClaim stub emission
        stub_io = fq.emit_open_claim_stub(r1["inside_out"][0], tax)
        stub_oi = fq.emit_open_claim_stub(r1["outside_in"]["blank_targets"][0], tax)
        for stub in (stub_io, stub_oi):
            self.assertIn("OpenClaim.ofWellPosedWitness", stub)
            self.assertNotIn("sorry", stub.split("def ", 1)[1])


if __name__ == "__main__":
    unittest.main()
