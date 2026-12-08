"""Unit tests for the untrusted Two-Lens Frontier Open-Theorem Queue (`tools/frontier_queue.py`)."""
from __future__ import annotations

import copy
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


def _make_mini_atlas(tmpdir: Path, *, mutated: bool = False) -> Path:
    """Create a minimal synthetic 3-zoom atlas/ for testing self-draining loop behavior."""
    atlas_dir = tmpdir / "atlas"
    fam_dir = atlas_dir / "families"
    fam_dir.mkdir(parents=True, exist_ok=True)

    strategic = {
        "schema_version": "atlas-v3",
        "certified_by": "tools/atlas_engine/CertifyAtlas.lean",
        "totals": {
            "pareto_frontier_count": 2,
            "open_claims_count": 0,
            "bridge_matrix_cells": 1,
            "rate_brackets_total": 1,
            "rate_brackets_sharp": 1 if mutated else 0,
        },
    }
    (atlas_dir / "strategic.json").write_text(json.dumps(strategic), encoding="utf-8")

    for fam in fq.PROBLEM_FAMILIES:
        by_q = {q: [] for q in fq.QUANTIFIERS}
        brackets = []
        q_gaps = []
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
                "countermodel_decls": (
                    ["OpenTheory.Theorems.Witnesses.Minimality.cm_demo_drop_bounded01"]
                    if mutated
                    else []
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
                        **copy.deepcopy(entry),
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
                    "lower_decl": (
                        "OpenTheory.Theorems.Limits.Demo.lower" if mutated else None
                    ),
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
                    "cert_decl": (
                        "OpenTheory.Theorems.Bridge.Demo.cert" if mutated else None
                    ),
                    "cert_kind": "blackBoxTesterCert" if mutated else None,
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
                "quantifier_gaps": q_gaps,
                "rate_bracket_gaps": [b for b in brackets if not b["sharp"]],
                "bridge_gaps": [c for c in bridge_matrix if c["status"] in {"openGap", "untestable"}],
            },
        }
        if fam == "bridge":
            fdata["systematic_bridge_matrix"] = bridge_matrix
        (fam_dir / f"{fam}.json").write_text(json.dumps(fdata), encoding="utf-8")

    return atlas_dir


class FrontierQueueTests(unittest.TestCase):
    def test_taxonomy_882_partition_exact(self) -> None:
        all_forms = fq.all_claim_forms()
        adm = fq.admissible_claim_forms()
        inadm = fq.inadmissible_claim_forms()
        self.assertEqual(len(fq.PROBLEM_FAMILIES), 9)
        self.assertEqual(len(fq.LIFECYCLE_STAGES), 4)
        self.assertEqual(len(fq.OBSERVABLES), 21)
        self.assertEqual(len(fq.SETTING_KINDS), 7)
        self.assertEqual(len(fq.CLAIM_OPERATORS), 5)
        self.assertEqual(len(fq.QUANTIFIERS), 6)
        self.assertEqual(len(fq.MODALITIES), 6)
        self.assertEqual(len(all_forms), 882)
        self.assertEqual(len(adm) + len(inadm), 882)
        for cell in inadm:
            reason = fq.na_reason(*cell)
            self.assertIsInstance(reason, str)
            self.assertTrue(reason and reason.strip())
        # Every family, stage, setting, modality has at least one admissible cell
        self.assertEqual({fq.OBSERVABLE_FAMILY[o] for _, o, _ in adm}, set(fq.PROBLEM_FAMILIES))
        self.assertEqual({fq.OBSERVABLE_STAGE[o] for _, o, _ in adm}, set(fq.LIFECYCLE_STAGES))
        self.assertEqual({s for s, _, _ in adm}, set(fq.SETTING_KINDS))
        self.assertEqual({m for _, _, m in adm}, set(fq.MODALITIES))

    def test_task_agnostic_proposer(self) -> None:
        src = (ROOT / "tools" / "frontier_queue.py").read_text(encoding="utf-8")
        pattern = re.compile(r"\b(?:" + "|".join(FORBIDDEN_TASK_TOKENS) + r")\b")
        hits = pattern.findall(src)
        self.assertEqual(hits, [], f"frontier_queue.py must stay task-agnostic, found: {hits}")

    def test_self_draining_closed_loop(self) -> None:
        with tempfile.TemporaryDirectory() as d1, tempfile.TemporaryDirectory() as d2:
            a_before = _make_mini_atlas(Path(d1), mutated=False)
            a_after = _make_mini_atlas(Path(d2), mutated=True)

            q_before = fq.generate_queue(a_before)
            q_after = fq.generate_queue(a_after)

            ids_before = {t.id for t in q_before["inside_out"]}
            ids_after = {t.id for t in q_after["inside_out"]}

            # 1. Countermodel drains drop-one target for Bounded01
            self.assertIn("io.drop1.gen_sample_exp.bounded01", ids_before)
            self.assertNotIn("io.drop1.gen_sample_exp.bounded01", ids_after)
            # 2. High-prob lift drains quantifier_lift target
            self.assertIn("io.qlift.gen_sample_exp.highprob", ids_before)
            self.assertNotIn("io.qlift.gen_sample_exp.highprob", ids_after)
            # 3. Sealing bracket drains bracket_completion target
            self.assertIn("io.bracket.rb_gen_demo", ids_before)
            self.assertNotIn("io.bracket.rb_gen_demo", ids_after)
            # 4. Closing openGap drains bridge openGap target
            self.assertIn("io.bridge.opengap.bm_demo_gap", ids_before)
            self.assertNotIn("io.bridge.opengap.bm_demo_gap", ids_after)

            # 5. Outside-In detects batch cell populated
            gt_before = q_before["outside_in"]["grid_totals"]
            self.assertEqual(gt_before["all_claim_forms"], 882)
            self.assertEqual(gt_before["populated_by_pareto"], 1)

    def test_live_atlas_determinism_and_stub_emission(self) -> None:
        atlas_dir = ROOT / "atlas"
        if not (atlas_dir / "strategic.json").is_file():
            self.skipTest("atlas/strategic.json not present")

        r1 = fq.generate_queue(atlas_dir)
        r2 = fq.generate_queue(atlas_dir)

        self.assertGreater(len(r1["inside_out"]), 50)
        self.assertGreater(len(r1["outside_in"]["blank_targets"]), 50)
        self.assertEqual([t.id for t in r1["inside_out"]], [t.id for t in r2["inside_out"]])
        self.assertEqual(
            [t.id for t in r1["outside_in"]["blank_targets"]],
            [t.id for t in r2["outside_in"]["blank_targets"]],
        )

        # Every emitted OpenClaim stub is zero-sorry and targets Problems.OpenClaim
        stub_io = fq.emit_open_claim_stub(r1["inside_out"][0])
        stub_oi = fq.emit_open_claim_stub(r1["outside_in"]["blank_targets"][0])
        for stub in (stub_io, stub_oi):
            self.assertIn("OpenClaim.ofWellPosedWitness", stub)
            self.assertNotIn("sorry", stub.split("def ", 1)[1])


if __name__ == "__main__":
    unittest.main()
