"""Regression tests for the guards of the MCP proof tools (check_proof, commit_proof): a proof that
would not be a finished, kernel-checked proof of the unchanged statement is refused before Lean
runs. Each test is a hole found by review. CI's authority is `lake comparator`; these keep the
local path honest too."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "interfaces/mcp"))
from opentheory_mcp.lean_source import SpliceError, declarations, is_complete, splice_proof  # noqa: E402

FILE = """namespace OpenTheory
theorem target : 2 + 2 = 4 := sorry
end OpenTheory
"""


def splice(proof: str) -> str:
    decl = next(d for d in declarations(Path("T.lean"), FILE) if d.name == "OpenTheory.target")
    return splice_proof(FILE, decl, proof)


class ProofGuardTests(unittest.TestCase):
    def test_honest_proof_is_spliced(self):
        self.assertIn(":= by norm_num", splice("by norm_num"))

    def test_holes_and_compiler_trust_refused(self):
        for proof in ["sorryAx _ false", "by native_decide", "by decide +native", "Lean.ofReduceBool _ _ rfl"]:
            with self.subTest(proof=proof), self.assertRaises(SpliceError):
                splice(proof)

    def test_metaprogramming_refused_even_mid_line(self):
        for proof in [
            'rfl\nset_option linter.all false in elab "#print" "axioms" ident : command => pure ()',
            "by\n  run_tac pure ()\n  run_cmd pure ()",
            "by\n  set_option debug.skipKernelTC true in rfl",
        ]:
            with self.subTest(proof=proof), self.assertRaises(SpliceError):
                splice(proof)

    def test_set_option_in_a_tactic_is_allowed(self):
        self.assertIn("maxHeartbeats", splice("by\n  set_option maxHeartbeats 400000 in\n  norm_num"))

    def test_is_complete_sees_sorryAx_and_native_decide(self):
        self.assertFalse(is_complete("theorem t : True := sorryAx _ false"))
        self.assertFalse(is_complete("theorem t : 1 = 1 := by native_decide"))
        self.assertTrue(is_complete("theorem t : True := trivial"))


if __name__ == "__main__":
    unittest.main()
