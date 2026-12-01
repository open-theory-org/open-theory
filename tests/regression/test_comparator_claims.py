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
CLAIMS = ROOT / "verifier/backends/formal/comparator/claims.py"
PREPARE = ROOT / "verifier/backends/formal/comparator/prepare.py"

LEAN = """namespace OpenTheory
def Spec : Prop := True
theorem done : True := trivial
theorem open_target : 1 = 1 := sorry
end OpenTheory
"""

TEX = r"""
\begin{definition}[Spec]\label{def:spec}\lean{OpenTheory.Spec}\leanok
A spec.
\end{definition}

\begin{theorem}[Done]\label{thm:done}\lean{OpenTheory.done}\leanok
% proved-by: {"author": "Ada"}
Done.
\end{theorem}
\begin{proof}\leanok
Trivial.
\end{proof}

\begin{theorem}[Open]\label{thm:open}\lean{OpenTheory.open_target}\leanok
Open.
\end{theorem}
\begin{proof}
Not yet.
\end{proof}
"""

METHOD = """id = "m"
level = "verified"
[lean]
spec = ["OpenTheory.Spec"]
correctness = ["OpenTheory.done"]
"""


def repo(path: Path, tex: str = TEX, lean: str = LEAN, method: str = METHOD) -> Path:
    (path / "blueprint/src").mkdir(parents=True)
    (path / "blueprint/src/content.tex").write_text(tex)
    (path / "catalog/methods").mkdir(parents=True)
    (path / "catalog/guarantees").mkdir(parents=True)
    (path / "catalog/methods/m.toml").write_text(method)
    (path / "formal/core/Theory").mkdir(parents=True)
    (path / "formal/core/Theory/T.lean").write_text(lean)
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

    def test_unchanged_claims_the_proved_theorem(self):
        res = self.claims()
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done"])
        self.assertEqual(json.loads((self.out / "comparator.json").read_text())["permitted_axioms"],
                         ["propext", "Quot.sound", "Classical.choice"])
        self.assertEqual((self.out / "BaseRoot.lean").read_text(), "import Theory.T\n")

    def test_new_proof_is_claimed(self):
        res = self.claims(tex=TEX.replace("\\begin{proof}\nNot yet.", "\\begin{proof}\\leanok\nNow."))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertIn("OpenTheory.open_target", self.names())

    def test_commented_leanok_is_judged_not_ignored(self):
        # The exporter would credit it, so it must be judged (and comparator rejects the sorry).
        res = self.claims(tex=TEX.replace("\\begin{proof}\nNot yet.", "\\begin{proof}\n% \\leanok\nx"))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertIn("OpenTheory.open_target", self.names())

    def test_theorem_turned_into_definition_is_still_judged(self):
        # Whether a name is a theorem comes from the base: comparator then rejects the kind change.
        res = self.claims(lean=LEAN.replace("theorem done : True := trivial", "def done : True := trivial"))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertIn("OpenTheory.done", self.names())

    def test_rebinding_lean_names(self):
        self.assertRefused(self.claims(tex=TEX.replace("\\lean{OpenTheory.open_target}", "\\lean{OpenTheory.done}")),
                           "changed its Lean names")

    GEN_DEF = (r"\begin{definition}[G]\label{atlas:task:gen:%s}\lean{OpenTheory.Assumptions.Generated.Task.%s}\leanok"
               "\nGenerated.\n" r"\end{definition}" "\n")
    GEN_LEMMA = (r"\begin{lemma}[G]\label{atlas:implies:task:gen:%s}\lean{OpenTheory.Assumptions.Generated.Task.%s}\leanok"
                 "\n%sInclusions.\n" r"\end{lemma}" "\n" r"\begin{proof}\leanok" "\nIn Lean.\n" r"\end{proof}" "\n")

    def test_regenerated_atlas_nodes_are_not_judged(self):
        # A Mathlib bump or a generator change renames and drops generated primitives and inclusions,
        # whose names need not be declared on the base: the generator's output is not claimed.
        self.base = repo(self.tmp / "gbase", tex=TEX + self.GEN_DEF % ("a", "A") + self.GEN_DEF % ("b", "B")
                         + self.GEN_LEMMA % ("a", "A.c", ""))
        res = self.claims(tex=TEX + self.GEN_DEF % ("a", "A2") + self.GEN_LEMMA % ("a", "A2.c2", "")
                          + self.GEN_LEMMA % ("d", "D.e", ""))
        self.assertEqual(res.returncode, 0, res.stdout)
        self.assertEqual(self.names(), ["OpenTheory.done"])

    def test_generated_node_credits_no_one(self):
        res = self.claims(tex=TEX + self.GEN_LEMMA % ("a", "A.c", '% proved-by: {"author": "Eve"}\n'))
        self.assertRefused(res, "it is not judged, so it credits no one")

    def test_generated_node_rebound_to_a_proof_is_locked(self):
        self.base = repo(self.tmp / "gbase", tex=TEX + self.GEN_LEMMA % ("a", "A.c", ""))
        tex = TEX + (self.GEN_LEMMA % ("a", "A.c", "")).replace("OpenTheory.Assumptions.Generated.Task.A.c", "OpenTheory.done")
        self.assertRefused(self.claims(tex=tex), "changed its Lean names")

    def test_generated_names_do_not_unlock_a_definition(self):
        tex = TEX.replace("\\lean{OpenTheory.Spec}", "\\lean{OpenTheory.Assumptions.Generated.Task.A}")
        self.assertRefused(self.claims(tex=tex), "changed its Lean names")

    def test_generated_names_do_not_unlock_a_theorem(self):
        tex = TEX.replace("\\lean{OpenTheory.open_target}", "\\lean{OpenTheory.Assumptions.Generated.Task.A}")
        self.assertRefused(self.claims(tex=tex), "changed its Lean names")

    def test_relabelling_kind(self):
        tex = TEX.replace("\\begin{theorem}[Open]", "\\begin{definition}[Open]", 1)
        tex = tex.replace("Open.\n\\end{theorem}", "Open.\n\\end{definition}", 1)
        self.assertRefused(self.claims(tex=tex), "changed kind")

    def test_unproving_a_node(self):
        self.assertRefused(self.claims(tex=TEX.replace("\\begin{proof}\\leanok\nTrivial", "\\begin{proof}\nTrivial")),
                           "was proved and no longer is")

    def test_proved_by_without_proof(self):
        tex = TEX.replace("\\leanok\nOpen.", '\\leanok\n% proved-by: {"author": "Eve"}\nOpen.')
        self.assertRefused(self.claims(tex=tex), "has a proved-by line but its proof is not")

    def test_changing_someone_elses_credit(self):
        self.assertRefused(self.claims(tex=TEX.replace('"Ada"', '"Eve"')), "its proved-by line changed")

    def test_detached_proof(self):
        self.assertRefused(self.claims(tex=TEX + "\n\\begin{proof}\\proves{thm:open}\\leanok\\end{proof}\n"),
                           "\\proves is not supported")

    def test_unparseable_environment(self):
        tex = TEX + "\n\\begin{theorem}\\lean{OpenTheory.open_target}\\label{thm:x}\\leanok x\\end{theorem}\n"
        self.assertRefused(self.claims(tex=tex), "could not be parsed")

    def test_duplicate_label(self):
        tex = TEX + "\n\\begin{lemma}\\label{thm:done}\\lean{OpenTheory.done}\\leanok x\\end{lemma}\n"
        self.assertRefused(self.claims(tex=tex), "is used twice")

    def test_claim_not_on_base(self):
        lean = LEAN.replace("end OpenTheory", "theorem fresh : True := trivial\nend OpenTheory")
        tex = TEX + ("\n\\begin{theorem}[F]\\label{thm:fresh}\\lean{OpenTheory.fresh}\\leanok\nF.\n\\end{theorem}\n"
                     "\\begin{proof}\\leanok\n\\end{proof}\n")
        self.assertRefused(self.claims(tex=tex, lean=lean), "is not declared on the base")

    def test_proved_node_naming_only_a_definition(self):
        tex = TEX + ("\n\\begin{theorem}[S]\\label{thm:spec}\\lean{OpenTheory.Spec}\\leanok\nS.\n\\end{theorem}\n"
                     "\\begin{proof}\\leanok\n\\end{proof}\n")
        self.assertRefused(self.claims(tex=tex), "names no theorem declared on the base")

    def test_catalog_lock(self):
        self.assertRefused(self.claims(method=METHOD.replace('"OpenTheory.done"', '"OpenTheory.open_target"')),
                           "changed its level or its [lean] table")
        shutil.rmtree(self.tmp / "head")
        self.assertRefused(self.claims(method=METHOD.replace("verified", "specified")),
                           "changed its level or its [lean] table")

    def test_exported_blueprint_must_match(self):
        h = repo(self.tmp / "head")
        (h / "blueprint/blueprint.json").write_text(json.dumps({"nodes": [
            {"id": "def:spec", "kind": "definition", "leanNames": ["OpenTheory.Spec"], "proofFormalized": False},
            {"id": "thm:done", "kind": "theorem", "leanNames": ["OpenTheory.done"], "proofFormalized": True,
             "isVerified": True},
            {"id": "thm:open", "kind": "theorem", "leanNames": ["OpenTheory.open_target"],
             "proofFormalized": True, "isVerified": True}]}))
        res = run(CLAIMS, "--base", str(self.base), "--head", str(h), "--out", str(self.out))
        self.assertRefused(res, "node thm:open does not match content.tex")

    def test_nothing_claimed(self):
        tex = TEX.replace("\\begin{proof}\\leanok\nTrivial", "\\begin{proof}\nTrivial").replace('% proved-by: {"author": "Ada"}\n', "")
        base = self.tmp / "base2"
        repo(base, tex=tex, method=METHOD.replace("verified", "specified"))
        h = repo(self.tmp / "head", tex=tex, method=METHOD.replace("verified", "specified"))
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
