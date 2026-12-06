"""Unit tests for the unified 6+1 systematic atlas projector (`tools/generative/project_6axis.py`)."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))

import check_generative  # noqa: E402
import check_lean_decls  # noqa: E402
import project_6axis  # noqa: E402


class Unified6AxisProjectorTests(unittest.TestCase):
    def test_grammar_catalog_lean_decls_all_exist(self) -> None:
        decls = check_lean_decls.declared_names()
        gram = project_6axis.build_grammar_catalog()
        self.assertGreaterEqual(len(gram["atoms"]), 12)
        self.assertEqual(
            {c["id"] for c in gram["combinators"]},
            {"seq", "residual", "stack", "par", "scan", "tie"},
        )
        for atom in gram["atoms"]:
            for d in [atom["lean_op"], *atom["lean_proofs"]]:
                self.assertIn(d, decls, f"Grammar atom {atom['id']} references unknown Lean decl {d}")
        for comb in gram["combinators"]:
            for d in [comb["lean_decl"], *comb["lean_proofs"]]:
                self.assertIn(d, decls, f"Grammar combinator {comb['id']} references unknown Lean decl {d}")
        for rule in gram["property_to_primitive"]:
            self.assertIn(rule["lean_proof"], decls, f"Preservation rule {rule['property']} unknown decl")

    def test_unified_6axis_matches_disk_and_is_clean(self) -> None:
        on_disk = json.loads((ROOT / "atlas" / "unified-6axis.json").read_text(encoding="utf-8"))
        fresh = project_6axis.build_unified_6axis(ROOT)
        self.assertEqual(on_disk, fresh, "atlas/unified-6axis.json is out of date; rerun tools/generative/project_6axis.py")
        self.assertEqual(on_disk["schema_version"], "1.0")
        self.assertEqual(on_disk["kind"], "unified-6axis-atlas")
        self.assertGreater(on_disk["summary"]["implies_edges"], 2500)
        self.assertGreater(on_disk["summary"]["lean_6axis_theorems"], 100)
        self.assertGreaterEqual(on_disk["summary"]["lean_open_frontiers"], 9)
        self.assertGreaterEqual(on_disk["summary"]["atlas_open_cards"], 4)
        self.assertEqual(
            on_disk["summary"]["open_frontiers"],
            on_disk["summary"]["lean_open_frontiers"] + on_disk["summary"]["atlas_open_cards"],
        )
        self.assertEqual(on_disk["claim_grammar"]["total_forms"], 468)
        self.assertEqual(on_disk["claim_algebra_v2"]["total_forms"], 756)
        self.assertEqual(on_disk["claim_algebra_v2"]["stages_count"], 4)
        self.assertEqual(on_disk["claim_algebra_v2"]["operators_count"], 5)
        self.assertEqual(on_disk["claim_algebra_v2"]["observables_count"], 21)
        self.assertEqual(on_disk["systematic_open_grid_summary"]["total_cells"], 1014)
        self.assertLess(on_disk["summary"]["brackets_total"], 500)

        for of in on_disk["open_frontiers"]:
            self.assertTrue(of["primitives"], f"Open frontier {of['id']} has empty 6+1 primitives")

        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for thm in on_disk["lean_theorems"]:
            self.assertFalse(set(thm["axioms"]) - allowed, f"Unauthorized axiom on {thm['id']}")
            self.assertTrue(thm["primitives"], f"Theorem {thm['id']} has empty 6+1 primitives")
            self.assertFalse((thm.get("lean_decl") or "").startswith("OpenTheory.Assumptions."))

        # Zero task hardcoding across tools/generative/
        self.assertEqual(check_generative.check_task_agnostic_tools(), [])


if __name__ == "__main__":
    unittest.main()
