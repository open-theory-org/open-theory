import importlib.util
import unittest
from pathlib import Path


PATH = Path(__file__).resolve().parent / "programme.py"
SPEC = importlib.util.spec_from_file_location("atlas_programme", PATH)
PROGRAMME = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PROGRAMME)


class ProgrammeTest(unittest.TestCase):
    def setUp(self):
        self.scope = {
            "scope": {"id": "example-v1", "title": "Example", "description": "Fixture scope",
                      "boundary": "A small corpus", "literature": ["notes"]},
            "facet": [{"id": "task", "title": "Task", "description": "Observed task", "required": True}],
            "capability": [{"id": "risk", "description": "Evaluation risk"},
                           {"id": "trajectory", "description": "A time-indexed loss"}],
            "profile": [
                {"id": "finite", "title": "Finite predictor", "description": "A fixed predictor",
                 "example": "The zero function", "assumptions": ["bounded"], "capabilities": ["risk"]},
                {"id": "trained", "title": "Training", "description": "A fixed training rule",
                 "example": "A stationary trajectory", "assumptions": ["bounded", "fixed-step"],
                 "capabilities": ["risk", "trajectory"]},
            ],
            "source": [{"id": "paper", "title": "A paper", "url": "https://example.org/paper",
                        "scope": "Theorem 1"}],
            "literature_gap": [],
        }
        self.assumptions = {"assumption": [
            {"id": "bounded", "facet": "task", "description": "The label law is bounded"},
            {"id": "fixed-step", "facet": "task", "description": "The step size is fixed"},
        ]}
        self.claims = {
            "form": [
                {"id": "risk-bound", "area": "Risk", "subject": "Predictor", "observable": "Risk",
                 "mode": "upper", "quantity": "T4", "description": "Population risk",
                 "capabilities": ["risk"]},
                {"id": "rate", "area": "Training", "subject": "Trajectory", "observable": "Loss",
                 "mode": "upper", "quantity": "T3", "description": "Loss over time",
                 "capabilities": ["trajectory"]},
            ],
            "target": [
                {"id": "cite-proof", "profile": "finite", "form": "risk-bound", "status": "published",
                 "statement": "The statement from the paper.", "source": "paper", "locator": "Theorem 1",
                 "source_role": "proof"},
                {"id": "planned-risk", "profile": "trained", "form": "risk-bound",
                 "status": "conjecture", "statement": "The precise proposed risk."},
                {"id": "existing-rate", "profile": "trained", "form": "rate", "atlas": "gd-rate"},
            ],
        }
        self.literature = {"sources": [{"id": "notes", "fits": 1, "outside": 0, "misfits": {}}],
                           "entries": [{"id": "thm-1", "source": "notes", "outcome": "fits"}]}
        self.existing_card = {
            "quantity": "T3", "modality": "upper", "status": "proved", "region_lean": "informal",
            "region": ["fixed"], "lean": ["Example.rate"],
        }
        self.theorems = {"gd-rate": (Path("gd-rate.md"), self.existing_card, "GD", "Exact card statement.")}

    def compile(self):
        return PROGRAMME.compile_programme(self.scope, self.assumptions, self.claims, {},
                                           self.theorems, self.literature)

    def test_all_cells_have_a_target_or_a_named_missing_capability(self):
        result = self.compile()
        self.assertEqual(result["summary"]["total_slots"], 4)
        self.assertEqual(result["summary"]["compatible_slots"], 3)
        excluded = next(cell for cell in result["slots"] if not cell["targets"])
        self.assertEqual(excluded["missing_capabilities"], ["trajectory"])
        alias = next(target for target in result["targets"] if target["id"] == "existing-rate")
        self.assertEqual(alias["region_lean"], "informal")
        self.assertEqual(alias["region"], ["fixed"])
        self.assertEqual(alias["statement"], "Exact card statement.")
        self.assertEqual(alias["status"], "lean-proved")

    def test_missing_compatible_slot_is_an_error(self):
        self.claims["target"].pop()
        with self.assertRaisesRegex(ValueError, "trained/rate: compatible slot needs"):
            self.compile()

    def test_incompatible_slot_cannot_receive_a_target(self):
        self.claims["target"][-1]["profile"] = "finite"
        with self.assertRaisesRegex(ValueError, "finite/rate: an out-of-scope slot"):
            self.compile()

    def test_alias_requires_same_quantity_and_modality(self):
        self.existing_card["modality"] = "lower"
        with self.assertRaisesRegex(ValueError, "different quantity or modality"):
            self.compile()

    def test_alias_cannot_rewrite_an_existing_claim(self):
        self.claims["target"][-1]["statement"] = "A broader claim"
        with self.assertRaisesRegex(ValueError, "inherits the existing claim and region"):
            self.compile()

    def test_citation_background_does_not_credit_a_proof(self):
        self.claims["target"][0]["source_role"] = "background"
        with self.assertRaisesRegex(ValueError, "published needs source role proof"):
            self.compile()

    def test_missing_reference_is_rejected(self):
        self.scope["profile"][0]["assumptions"] = ["unknown"]
        with self.assertRaisesRegex(ValueError, "assumptions requires distinct known ids"):
            self.compile()

    def test_each_literature_misfit_category_gets_a_disposition(self):
        self.literature["entries"][0].update(outcome="misfit", need="relative-claim")
        with self.assertRaisesRegex(ValueError, "misfit categories require one disposition each"):
            self.compile()


class ProgrammeCorpusTest(unittest.TestCase):
    """Live validation of `atlas/programme/` and `atlas/literature/` TOML stress-test corpora,
    decoupled from retired legacy `atlas/{assumptions,theorems}/` markdown cards."""

    def test_live_programme_and_literature_tomls_are_consistent(self):
        root = Path(__file__).resolve().parents[2]
        result = PROGRAMME.validate_standalone(root / "atlas" / "programme", root / "atlas" / "literature")
        self.assertGreater(len(result["profiles"]), 0)
        self.assertGreater(len(result["assumptions"]), 0)
        self.assertGreater(len(result["forms"]), 0)
        self.assertGreater(len(result["targets"]), 0)
        self.assertGreater(result["summary"]["compatible_slots"], 0)
        self.assertGreater(len(result["literature_entries"]), 0)


if __name__ == "__main__":
    unittest.main()
