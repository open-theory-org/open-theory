"""The MCP server indexes formal/core/ declarations, splices proofs without touching statements,
and refuses proofs that could change anything else. (No Lean and no MCP SDK needed.)"""
import inspect
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/mcp"))
from opentheory_mcp import tools  # noqa: E402
from opentheory_mcp.lean_source import SpliceError, declarations, is_complete, splice_proof  # noqa: E402

SOURCE = """import Mathlib

/-! A module docstring that mentions sorry. -/

namespace OpenTheory

theorem easy (n : ℕ) (h : n = n := rfl) :
    n + 0 = n := by
  -- sorry, not yet
  sorry

/-- The next declaration. -/
def double (n : ℕ) : ℕ := 2 * n

namespace Inner

lemma pattern : ℕ → ℕ
  | 0 => 0
  | n + 1 => n

end Inner

end OpenTheory
"""
FAKE = Path("Fake.lean")


def decl(name):
    return next(d for d in declarations(FAKE, SOURCE) if d.name == name)


class Index(unittest.TestCase):
    def test_namespaces_spans_and_comments(self):
        self.assertEqual([d.name for d in declarations(FAKE, SOURCE)],
                         ["OpenTheory.easy", "OpenTheory.double", "OpenTheory.Inner.pattern"])
        easy = decl("OpenTheory.easy")
        self.assertTrue(SOURCE[easy.start:easy.end].endswith("  sorry"))
        self.assertFalse(is_complete(SOURCE[easy.start:easy.end]))
        self.assertTrue(is_complete("theorem t : True := by\n  -- sorry\n  /- admit /- nested -/ -/ trivial"))
        self.assertTrue(is_complete('def s : String := "sorry"'))

    def test_list_and_get_target_on_repo(self):
        report = tools.list_targets(include_verified=True)
        self.assertGreater(report["counts"]["complete"], 0)
        self.assertEqual(len(report["targets"]), report["counts"]["complete"] + report["counts"]["incomplete"])
        first = report["targets"][0]["name"]
        info = tools.get_target(first)
        self.assertEqual(info["lean"]["name"], first)
        self.assertIn("statement", info["lean"])

    def test_open_claims_reads_strategic_json_and_audit_uses_3zoom_atlas(self):
        self.assertEqual(tools.OPEN_CLAIMS_PATH, ROOT / "atlas" / "strategic.json")
        with tempfile.TemporaryDirectory() as tmp:
            strategic = Path(tmp) / "strategic.json"
            sample = [{"id": "open.test", "decl": "OpenTheory.Theorems.openClaim_test", "nonvacuous_verified": True}]
            strategic.write_text(json.dumps({"open_frontiers_summary": sample}), encoding="utf-8")
            with mock.patch.object(tools, "OPEN_CLAIMS_PATH", strategic):
                self.assertEqual(tools._open_frontier_claims(), sample)
        src = inspect.getsource(tools.audit_repository)
        self.assertIn("tests/regression/check_atlas.py", src)
        self.assertIn("certify_atlas", src)
        self.assertNotIn("check_generative.py", src)


class Splice(unittest.TestCase):
    def test_statement_and_rest_of_file_are_kept(self):
        easy = decl("OpenTheory.easy")
        out = splice_proof(SOURCE, easy, "by\n    simp\n    rfl\n")
        header = "theorem easy (n : ℕ) (h : n = n := rfl) :\n    n + 0 = n"
        self.assertIn(header + " := by\n  simp\n  rfl\n\n/-- The next declaration. -/", out)
        self.assertEqual(out[:easy.start], SOURCE[:easy.start])
        self.assertTrue(out.endswith(SOURCE[easy.end:]))
        self.assertEqual(splice_proof(SOURCE, easy, ":= Nat.add_zero n"),
                         splice_proof(SOURCE, easy, "Nat.add_zero n"))

    def test_refusals(self):
        easy = decl("OpenTheory.easy")
        for proof in ["by sorry", "by\n  admit", "", "by simp\n\naxiom cheat : False", "by simp\n#exit",
                      "by simp\nend OpenTheory", "by simp\n@[simp] theorem t : True := trivial"]:
            with self.subTest(proof=proof), self.assertRaises(SpliceError):
                splice_proof(SOURCE, easy, proof)
        with self.assertRaises(SpliceError):
            splice_proof(SOURCE, decl("OpenTheory.Inner.pattern"), "fun n => n")


if __name__ == "__main__":
    unittest.main()
