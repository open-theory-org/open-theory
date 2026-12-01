"""check_statement_lock.py: proofs may change, statements may not, and new proofs carry credit."""
import importlib.util
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
_spec = importlib.util.spec_from_file_location("check_statement_lock", ROOT / "tests/regression/check_statement_lock.py")
lock = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lock)
sys.path.insert(0, str(ROOT / "interfaces/mcp"))
from opentheory_mcp.lean_source import statement_text  # noqa: E402

BASE = """namespace OpenTheory

theorem easy (n : ℕ) :
    n + 0 = n := by
  sorry

def double (n : ℕ) : ℕ := 2 * n

end OpenTheory
"""


def check(head: str) -> list[str]:
    return lock.changed_statements(lock.statements({"formal/core/A.lean": BASE}),
                                   lock.statements({"formal/core/A.lean": head}))


class Statements(unittest.TestCase):
    def test_statement_text(self):
        self.assertEqual(statement_text("theorem t (h : a = b := rfl) : P := by\n  simp", "theorem"),
                         "theorem t (h : a = b := rfl) : P")
        self.assertEqual(statement_text("def d : ℕ := 2\n", "def"), "def d : ℕ := 2")

    def test_proving_and_adding_pass(self):
        proved = BASE.replace("by\n  sorry", "by\n  simp")
        self.assertEqual(check(proved), [])
        self.assertEqual(check(proved.replace("end OpenTheory", "lemma extra : True := trivial\n\nend OpenTheory")), [])

    def test_weakening_a_statement_fails(self):
        problems = check(BASE.replace("n + 0 = n", "True"))
        self.assertEqual(len(problems), 1)
        self.assertIn("the statement of OpenTheory.easy changed", problems[0])
        self.assertIn("-    n + 0 = n", problems[0])

    def test_changing_a_definition_body_fails(self):
        self.assertIn("OpenTheory.double", check(BASE.replace("2 * n", "0"))[0])

    def test_removing_or_renaming_fails(self):
        problems = check(BASE.replace("theorem easy", "theorem easier"))
        self.assertEqual(problems, ["formal/core/A.lean:3: OpenTheory.easy was removed or renamed"])

    def test_moving_to_another_file_passes(self):
        head = {"formal/core/A.lean": BASE.replace("def double (n : ℕ) : ℕ := 2 * n\n", ""),
                "formal/core/B.lean": "namespace OpenTheory\n\ndef double (n : ℕ) : ℕ := 2 * n\n\nend OpenTheory\n"}
        self.assertEqual(lock.changed_statements(lock.statements({"formal/core/A.lean": BASE}), lock.statements(head)), [])

    def test_generated_primitives_follow_mathlib(self):
        gen = "formal/core/Assumptions/Generated/Hom/Algebra.lean"
        base = {"formal/core/A.lean": BASE, gen: "namespace G\n\ndef IsOld (f : ℕ → ℕ) : Prop := True\n\nend G\n"}
        head = {"formal/core/A.lean": BASE, gen: "namespace G\n\ndef IsNew (f : ℕ → ℕ) : Prop := True\n\nend G\n"}
        self.assertEqual(lock.changed_statements(lock.statements(base), lock.statements(head)), [])
        # The exemption is only for the generated folder: the same change elsewhere is caught.
        moved = {k.replace("Assumptions/Generated/Hom/Algebra", "Theory/X"): v for k, v in base.items()}
        moved_head = {k.replace("Assumptions/Generated/Hom/Algebra", "Theory/X"): v for k, v in head.items()}
        self.assertEqual(len(lock.changed_statements(lock.statements(moved), lock.statements(moved_head))), 1)


class Credit(unittest.TestCase):
    def node(self, id, verified, **extra):
        return {"id": id, "kind": "theorem", "isVerified": verified, **extra}

    def test_newly_proved_needs_credit(self):
        base = [self.node("thm:a", False), self.node("thm:b", False), self.node("thm:c", True)]
        head = [self.node("thm:a", True), self.node("thm:b", True, provedBy={"author": "A", "date": "2026-11-30"}),
                self.node("thm:c", True)]
        self.assertEqual(lock.uncredited(base, head), ["thm:a"])

    def test_exemptions(self):
        base = [self.node("def:x", False, kind="definition"), self.node("thm:atlas", False)]
        head = [self.node("def:x", True, kind="definition"), self.node("thm:atlas", True, atlas={"pillar": "T4"}),
                self.node("thm:new", True)]
        self.assertEqual(lock.uncredited(base, head), [])


if __name__ == "__main__":
    unittest.main()
