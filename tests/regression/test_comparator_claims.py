"""Regression tests for the comparator glue: what claims.py judges and refuses, what prepare.py
refuses. Each test is one way a pull request could try to get a proof credited without judging."""
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLAIMS = ROOT / "tools/comparator/claims.py"
PREPARE = ROOT / "tools/comparator/prepare.py"

LEAN = """namespace OpenTheory
def Spec : Prop := True
theorem done : True := trivial
theorem open_target : 1 = 1 := sorry
private theorem helper : True := trivial
end OpenTheory
"""


def repo(path: Path, lean: str = LEAN, extra_files: dict[str, str] | None = None) -> Path:
    (path / "formal/core/Theory").mkdir(parents=True)
    (path / "formal/core/Theory/T.lean").write_text(lean)
    for rel, content in (extra_files or {}).items():
        p = path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)
    return path


def run(script: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(script), *args], capture_output=True, text=True)


class ClaimsTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-claims-"))
        self.base = repo(self.tmp / "base")
        self.out = self.tmp / "out"

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def claims(self, **head) -> subprocess.CompletedProcess:
        h = repo(self.tmp / "head", **head)
        return run(CLAIMS, "--base", str(self.base), "--head", str(h), "--out", str(self.out))

    def names(self) -> list[str]:
        return (self.out / "names.txt").read_text().split()

    def assertRefused(self, res, text):
        self.assertEqual(res.returncode, 1, res.stdout)
        self.assertIn(text, res.stdout)

    def test_unchanged_claims_the_proved_public_theorem_only(self):
        res = self.claims()
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done"])
        self.assertEqual(json.loads((self.out / "comparator.json").read_text())["permitted_axioms"],
                         ["propext", "Quot.sound", "Classical.choice"])
        self.assertEqual((self.out / "BaseRoot.lean").read_text(), "import Theory.T\n")
        self.assertEqual((self.out / "HeadRoot.lean").read_text(), "import Theory.T\n")

    def test_newly_proved_open_target_is_claimed(self):
        res = self.claims(lean=LEAN.replace("theorem open_target : 1 = 1 := sorry",
                                            "theorem open_target : 1 = 1 := rfl"))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done", "OpenTheory.open_target"])

    def test_theorem_turned_into_definition_is_still_judged(self):
        # Whether a name is a theorem comes from the base: comparator then rejects the kind change.
        res = self.claims(lean=LEAN.replace("theorem done : True := trivial", "def done : Prop := True"))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertIn("OpenTheory.done", self.names())

    def test_unproving_a_proved_theorem_is_refused(self):
        res = self.claims(lean=LEAN.replace("theorem done : True := trivial", "theorem done : True := sorry"))
        self.assertRefused(res, "was proved on the base and is incomplete on the head")

    def test_native_decide_on_proved_theorem_is_refused(self):
        res = self.claims(lean=LEAN.replace("theorem done : True := trivial",
                                            "theorem done : True := by native_decide"))
        self.assertRefused(res, "was proved on the base and is incomplete on the head")

    def test_removing_a_proved_theorem_is_refused(self):
        res = self.claims(lean=LEAN.replace("theorem done : True := trivial\n", ""))
        self.assertRefused(res, "was proved on the base and removed on the head")

    def test_generated_atlas_theorems_are_not_judged(self):
        gen = {"formal/core/Assumptions/Generated/Task/A.lean":
               "namespace OpenTheory.Assumptions.Generated.Task\ntheorem imp : True := trivial\nend OpenTheory.Assumptions.Generated.Task\n"}
        self.base = repo(self.tmp / "gbase", extra_files=gen)
        gen_head = {"formal/core/Assumptions/Generated/Task/B.lean":
                    "namespace OpenTheory.Assumptions.Generated.Task\ntheorem imp2 : True := trivial\nend OpenTheory.Assumptions.Generated.Task\n"}
        res = self.claims(extra_files=gen_head)
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done"])

    def test_fresh_theorem_not_on_base_is_not_claimed_against_base(self):
        lean = LEAN.replace("end OpenTheory", "theorem fresh : True := trivial\nend OpenTheory")
        res = self.claims(lean=lean)
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done"])

    def test_extra_duplicate_declaration_on_head_is_refused(self):
        extra = {"formal/core/Theory/Shadow.lean": "namespace OpenTheory\ntheorem done : True := trivial\nend OpenTheory\n"}
        res = self.claims(extra_files=extra)
        self.assertRefused(res, "gained extra duplicate declaration")

    def test_theorem_moved_to_another_module_updates_head_root(self):
        lean = LEAN.replace("theorem done : True := trivial\n", "")
        extra = {"formal/core/Theory/Moved.lean": "namespace OpenTheory\ntheorem done : True := trivial\nend OpenTheory\n"}
        res = self.claims(lean=lean, extra_files=extra)
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual((self.out / "BaseRoot.lean").read_text(), "import Theory.T\n")
        self.assertEqual((self.out / "HeadRoot.lean").read_text(), "import Theory.Moved\n")

    def test_nothing_claimed(self):
        lean = "namespace OpenTheory\ndef Spec : Prop := True\ntheorem open_target : 1 = 1 := sorry\nend OpenTheory\n"
        base = repo(self.tmp / "base2", lean=lean)
        h = repo(self.tmp / "head2", lean=lean)
        res = run(CLAIMS, "--base", str(base), "--head", str(h), "--out", str(self.out))
        self.assertRefused(res, "nothing is claimed")


class PrepareTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-prepare-"))
        self.root = self.tmp / "HeadRoot.lean"
        self.root.write_text("import Theory.T\n")
        for d in ("trusted", "project"):
            (self.tmp / d).mkdir()
            for f, text in (("lean-toolchain", "leanprover/lean4:v4.35.0\n"), ("lakefile.lean", "import Lake\n"),
                            ("lake-manifest.json", "{}\n")):
                (self.tmp / d / f).write_text(text)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def prepare(self, project="project"):
        return run(PREPARE, "--trusted", str(self.tmp / "trusted"), "--project", str(self.tmp / project),
                   "--root", str(self.root))

    def test_same_checkout(self):
        res = self.prepare("trusted")
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertIn("lean_lib ComparatorRoot", (self.tmp / "trusted/lakefile.lean").read_text())

    def test_project_gets_trusted_configuration(self):
        (self.tmp / "project/lakefile.toml").write_text('name = "evil"\n')
        (self.tmp / "project/.lake/build").mkdir(parents=True)
        res = self.prepare()
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertFalse((self.tmp / "project/lakefile.toml").exists())
        self.assertFalse((self.tmp / "project/.lake").exists())
        self.assertEqual((self.tmp / "project/.comparator/ComparatorRoot.lean").read_text(), "import Theory.T\n")

    def test_toolchain_change_refused(self):
        (self.tmp / "project/lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        res = self.prepare()
        self.assertEqual(res.returncode, 1)
        self.assertIn("lean-toolchain", res.stdout)

    def test_symlinked_configuration_refused(self):
        (self.tmp / "project/lakefile.lean").unlink()
        (self.tmp / "project/lakefile.lean").symlink_to(self.tmp / "trusted/lakefile.lean")
        self.assertEqual(self.prepare().returncode, 1)

    def test_trusted_lakefile_must_not_declare_the_root(self):
        (self.tmp / "trusted/lakefile.lean").write_text("lean_lib ComparatorRoot\n")
        self.assertEqual(self.prepare("trusted").returncode, 1)


if __name__ == "__main__":
    unittest.main()
