"""Unit tests for OpenTheory's 3-zoom Lean-certified Atlas auditor (`check_atlas.py`).

Covers positive validation of a full synthetic 3-zoom Atlas fixture plus adversarial negative
rejection tests for every Zero-Python TCB, SHA-256 digest, coverage, grounding, axiom,
dominance/Pareto, Bridge 6-element poset, OpenClaim, size-budget, and task-agnostic guard.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("check_atlas", ROOT / "tests/regression/check_atlas.py")
assert SPEC is not None and SPEC.loader is not None
CHECK_ATLAS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECK_ATLAS)


def _write_json(path: Path, obj: Any) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(obj, indent=2, sort_keys=True).encode("utf-8")
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def _make_valid_fixture(base: Path) -> tuple[Path, set[str]]:
    """Build a minimal valid 3-zoom Atlas + Theorems tree + task-agnostic engine in `base`."""
    atlas_dir = base / "atlas"
    (atlas_dir / "families").mkdir(parents=True, exist_ok=True)
    (base / "formal" / "core" / "Theorems" / "Generalization").mkdir(parents=True, exist_ok=True)
    (base / "formal" / "core" / "Theorems" / "Generalization" / "Sample.lean").write_text(
        "namespace OpenTheory\nend OpenTheory\n", encoding="utf-8"
    )
    (base / "tools" / "atlas_engine").mkdir(parents=True, exist_ok=True)
    (base / "tools" / "atlas_engine" / "CertifyAtlas.lean").write_text(
        "-- task-agnostic kernel certifier\n", encoding="utf-8"
    )

    known_decls: set[str] = set()
    std_axioms = ["Classical.choice", "Quot.sound", "propext"]

    # Build 11 OpenClaims spread across families so default min_open_claims=11 passes too.
    open_claims_by_fam: dict[str, list[dict[str, Any]]] = {f: [] for f in CHECK_ATLAS.CANONICAL_FAMILIES}
    open_summary: list[dict[str, Any]] = []
    for idx in range(11):
        fam = CHECK_ATLAS.CANONICAL_FAMILIES[idx % len(CHECK_ATLAS.CANONICAL_FAMILIES)]
        oid = f"open.claim.{idx}"
        odecl = f"OpenTheory.Theorems.Sample.openClaim_{idx}"
        known_decls.add(odecl)
        entry = {
            "id": oid,
            "decl": odecl,
            "module": "Theorems.Generalization.Sample",
            "family": fam,
            "scope": "core-general",
            "nonvacuous_verified": True,
            "axioms": std_axioms,
            "summary": f"Open claim {idx}",
        }
        open_claims_by_fam[fam].append(entry)
        open_summary.append(entry)

    # Build Zoom 2 family files.
    digests: dict[str, str] = {}
    strategic_families: list[dict[str, Any]] = []

    for fam in CHECK_ATLAS.CANONICAL_FAMILIES:
        top_id = f"f.{fam}.top"
        sub_id = f"f.{fam}.sub"
        top_decl = f"OpenTheory.Theorems.Sample.{fam}_top"
        sub_decl = f"OpenTheory.Theorems.Sample.{fam}_sub"
        dom_decl = f"OpenTheory.Theorems.Sample.{fam}_dom"
        known_decls.update({top_decl, sub_decl, dom_decl})

        fam_obj: dict[str, Any] = {
            "schema_version": CHECK_ATLAS.SCHEMA_VERSION,
            "certified_by": CHECK_ATLAS.CERTIFIED_BY,
            "family": fam,
            "summary": {
                "pareto_frontier_count": 1,
                "dominance_edges_count": 1,
                "dominance_max_depth": 1,
                "open_claims_count": len(open_claims_by_fam[fam]),
            },
            "assumption_lattice": {"population": ["Population.UniformOn"]},
            "pareto_frontier": {
                "by_quantifier": {
                    "deterministic": [
                        {
                            "id": top_id,
                            "decl": top_decl,
                            "pareto": True,
                            "verified": True,
                            "axioms": std_axioms,
                            "countermodel_decls": [],
                        },
                        {
                            "id": sub_id,
                            "decl": sub_decl,
                            "pareto": False,
                            "verified": True,
                            "axioms": std_axioms,
                            "countermodel_decls": [],
                        },
                    ],
                    "highProb": [],
                    "expectation": [],
                    "asymptotic": [],
                    "minimax": [],
                    "existential": [],
                }
            },
            "dominance_dag": {
                "max_depth": 1,
                "pareto_antichain_verified": True,
                "nodes": [top_id, sub_id],
                "edges": [
                    {
                        "id": f"dom.{fam}.0",
                        "stronger_id": top_id,
                        "weaker_id": sub_id,
                        "kind": "strictlyDominates",
                        "proof_decl": dom_decl,
                        "module": "Theorems.Generalization.Sample",
                        "axioms": std_axioms,
                        "verified": True,
                    }
                ],
            },
            "rate_brackets": [],
            "open_frontiers": {
                "open_conjectures": open_claims_by_fam[fam],
                "quantifier_gaps": [],
                "rate_bracket_gaps": [],
                "bridge_gaps": [],
            },
        }
        if fam == "bridge":
            matrix = []
            for axis in sorted(CHECK_ATLAS.CANONICAL_AXES):
                cdecl = f"OpenTheory.Theorems.Bridge.{axis}_cert"
                tdecl = f"OpenTheory.Theorems.Bridge.{axis}_transfer"
                known_decls.update({cdecl, tdecl})
                cell: dict[str, Any] = {
                    "id": f"bridge.{axis}.cell",
                    "axis": axis,
                    "primitive": f"{axis.capitalize()}.Prim",
                    "access": "samples" if axis != "task" else "queries",
                    "metric": "tv",
                    "status": "testable",
                    "cert_decl": cdecl,
                    "cert_kind": "blackBoxTesterCert",
                    "transfer_decl": tdecl,
                    "transfer_channel": "trainedStability" if axis == "optimizer" else "fixedParam",
                    "residual_assumptions": ["stabilityTransfer"] if axis == "optimizer" else [],
                    "complexity": "O(eps^-2)",
                    "axioms": std_axioms,
                    "verified": True,
                }
                matrix.append(cell)
            fam_obj["systematic_bridge_matrix"] = matrix

        digests[f"atlas/families/{fam}.json"] = _write_json(atlas_dir / "families" / f"{fam}.json", fam_obj)
        strategic_families.append({
            "id": fam,
            "label": fam.capitalize(),
            "detail_file": f"atlas/families/{fam}.json",
            "pareto_frontier_count": 1,
            "dominance_edges_count": 1,
            "dominance_max_depth": 1,
            "open_claims_count": len(open_claims_by_fam[fam]),
        })

    # Zoom 3 formal-index.json
    formal_index = {
        "schema_version": CHECK_ATLAS.SCHEMA_VERSION,
        "certified_by": CHECK_ATLAS.CERTIFIED_BY,
        "axiom_table": std_axioms,
        "modules": [
            {
                "module": "Theorems.Generalization.Sample",
                "file": "formal/core/Theorems/Generalization/Sample.lean",
                "family": "generalization",
                "scope": "core-general",
                "grounded_layers": ["Foundations", "Objects", "Assumptions", "Problems"],
                "legacy_imports": [],
                "decls": [["OpenTheory.Theorems.Sample.generalization_top", "def", "theoremFamily", 7]],
            }
        ],
    }
    digests["atlas/formal-index.json"] = _write_json(atlas_dir / "formal-index.json", formal_index)

    # Zoom 1 strategic.json + summary.md
    strategic = {
        "schema_version": CHECK_ATLAS.SCHEMA_VERSION,
        "certified_by": CHECK_ATLAS.CERTIFIED_BY,
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "axiom_policy": std_axioms,
        "sorry_count": 0,
        "nonstandard_axiom_count": 0,
        "manifest_ids": ["core-atlas-v3"],
        "totals": {
            "theorems_modules": 1,
            "open_claims_count": len(open_summary),
            "grounding_rate": 1.0,
        },
        "families": strategic_families,
        "open_frontiers_summary": open_summary,
        "content_sha256": digests,
    }
    _write_json(atlas_dir / "strategic.json", strategic)
    (atlas_dir / "summary.md").write_text("# OpenTheory Atlas Summary\n", encoding="utf-8")
    return atlas_dir, known_decls


def _redigest(atlas_dir: Path, rel_key: str, data: dict[str, Any]) -> None:
    """Rewrite a Zoom 2/3 JSON file and update its digest in strategic.json."""
    target = atlas_dir.parent / rel_key
    new_hash = _write_json(target, data)
    strategic_path = atlas_dir / "strategic.json"
    strategic = json.loads(strategic_path.read_text(encoding="utf-8"))
    strategic["content_sha256"][rel_key] = new_hash
    _write_json(strategic_path, strategic)


class Atlas3ZoomTests(unittest.TestCase):
    def test_valid_fixture_passes_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            errors, summary = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertEqual(errors, [])
            self.assertEqual(summary["families_count"], 9)
            self.assertEqual(summary["open_claims_count"], 11)
            self.assertEqual(summary["bridge_matrix_cells"], 7)

    def test_access_model_6element_poset_laws(self):
        elems = sorted(CHECK_ATLAS.CANONICAL_ACCESS)
        for a in elems:
            self.assertTrue(CHECK_ATLAS.access_le(a, a))
            self.assertTrue(CHECK_ATLAS.access_le(a, "whiteBox"))
            for b in elems:
                if a != b and CHECK_ATLAS.access_le(a, b):
                    self.assertFalse(CHECK_ATLAS.access_le(b, a))
                for c in elems:
                    if CHECK_ATLAS.access_le(a, b) and CHECK_ATLAS.access_le(b, c):
                        self.assertTrue(CHECK_ATLAS.access_le(a, c))
        # Key incomparabilities in the 6-element poset:
        self.assertFalse(CHECK_ATLAS.access_le("fixedDesign", "samples"))
        self.assertFalse(CHECK_ATLAS.access_le("samples", "fixedDesign"))
        self.assertFalse(CHECK_ATLAS.access_le("twoSamples", "queries"))
        self.assertFalse(CHECK_ATLAS.access_le("queries", "twoSamples"))
        self.assertFalse(CHECK_ATLAS.access_le("twoSamples", "adaptive"))
        # Kebab-case aliases normalize cleanly:
        self.assertTrue(CHECK_ATLAS.access_le("samples", "two-samples"))
        self.assertTrue(CHECK_ATLAS.access_le("fixed-design", "white-box"))

    def test_rejects_missing_required_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            (atlas_dir / "families" / "limits.json").unlink()
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("missing required" in e and "limits.json" in e for e in errors))

    def test_rejects_retired_legacy_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            (atlas_dir / "graph.json").write_text("{}", encoding="utf-8")
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("retired legacy artifact" in e and "atlas/graph.json" in e for e in errors))

    def test_rejects_tampered_sha256_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            p = atlas_dir / "families" / "generalization.json"
            p.write_text(p.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("digest mismatch" in e and "generalization.json" in e for e in errors))

    def test_rejects_wrong_certifier_or_sorry_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            sp = atlas_dir / "strategic.json"
            data = json.loads(sp.read_text(encoding="utf-8"))
            data["certified_by"] = "tools/python_fake.py"
            data["sorry_count"] = 1
            data["axiom_policy"] = ["sorryAx"]
            _write_json(sp, data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("certified_by" in e for e in errors))
            self.assertTrue(any("sorry_count" in e for e in errors))
            self.assertTrue(any("sorryAx" in e for e in errors))

    def test_rejects_missing_theorems_module_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            (base / "formal" / "core" / "Theorems" / "Generalization" / "Orphan.lean").write_text(
                "namespace OpenTheory\nend OpenTheory\n", encoding="utf-8"
            )
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("Theorems.Generalization.Orphan" in e for e in errors))

    def test_rejects_legacy_module_and_low_grounding_rate(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            fi_path = atlas_dir / "formal-index.json"
            fi = json.loads(fi_path.read_text(encoding="utf-8"))
            fi["modules"][0]["legacy_imports"] = ["Theory.Learning.Old"]
            _redigest(atlas_dir, "atlas/formal-index.json", fi)
            sp = atlas_dir / "strategic.json"
            st = json.loads(sp.read_text(encoding="utf-8"))
            st["totals"]["grounding_rate"] = 0.95
            _write_json(sp, st)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("legacy_imports" in e for e in errors))
            self.assertTrue(any("grounding_rate" in e for e in errors))

    def test_rejects_unresolved_lean_declaration(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            known.remove("OpenTheory.Theorems.Sample.limits_top")
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("limits_top" in e and "not found" in e for e in errors))

    def test_rejects_strict_dominance_cycle(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            fp = atlas_dir / "families" / "optimization.json"
            data = json.loads(fp.read_text(encoding="utf-8"))
            data["dominance_dag"]["edges"].append({
                "id": "dom.optimization.cycle",
                "stronger_id": "f.optimization.sub",
                "weaker_id": "f.optimization.top",
                "kind": "strictlyDominates",
                "proof_decl": "OpenTheory.Theorems.Sample.optimization_dom",
                "module": "Theorems.Generalization.Sample",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "verified": True,
            })
            _redigest(atlas_dir, "atlas/families/optimization.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("cycle detected" in e for e in errors))

    def test_rejects_pareto_antichain_violation(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            fp = atlas_dir / "families" / "landscape.json"
            data = json.loads(fp.read_text(encoding="utf-8"))
            # Mark dominated node as pareto=True too.
            data["pareto_frontier"]["by_quantifier"]["deterministic"][1]["pareto"] = True
            _redigest(atlas_dir, "atlas/families/landscape.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("Pareto antichain violation" in e for e in errors))

    def test_rejects_wrong_dominance_max_depth(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            fp = atlas_dir / "families" / "robustness.json"
            data = json.loads(fp.read_text(encoding="utf-8"))
            data["dominance_dag"]["max_depth"] = 5
            _redigest(atlas_dir, "atlas/families/robustness.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("max_depth=5" in e for e in errors))

    def test_rejects_bridge_poset_contradiction(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            bp = atlas_dir / "families" / "bridge.json"
            data = json.loads(bp.read_text(encoding="utf-8"))
            # Add untestable at `adaptive` for same (task, Task.Prim, tv) that is testable at `queries` (queries <= adaptive!).
            udecl = "OpenTheory.Theorems.Bridge.task_untestable"
            known.add(udecl)
            data["systematic_bridge_matrix"].append({
                "id": "bridge.task.contradict",
                "axis": "task",
                "primitive": "Task.Prim",
                "access": "adaptive",
                "metric": "tv",
                "status": "untestable",
                "cert_decl": udecl,
                "cert_kind": "untestableCert",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "verified": True,
            })
            _redigest(atlas_dir, "atlas/families/bridge.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("poset contradiction" in e for e in errors))

    def test_allows_consistent_bridge_poset_direction(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            bp = atlas_dir / "families" / "bridge.json"
            data = json.loads(bp.read_text(encoding="utf-8"))
            # Untestable at `samples` AND testable at `queries` (samples <= queries, NOT queries <= samples) is VALID!
            udecl = "OpenTheory.Theorems.Bridge.task_untestable_samples"
            known.add(udecl)
            data["systematic_bridge_matrix"].append({
                "id": "bridge.task.untestable_samples",
                "axis": "task",
                "primitive": "Task.Prim",
                "access": "samples",
                "metric": "tv",
                "status": "untestable",
                "cert_decl": udecl,
                "cert_kind": "untestableCert",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "verified": True,
            })
            _redigest(atlas_dir, "atlas/families/bridge.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertEqual(errors, [])

    def test_rejects_missing_bridge_axis_and_missing_cert_and_missing_residuals(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            bp = atlas_dir / "families" / "bridge.json"
            data = json.loads(bp.read_text(encoding="utf-8"))
            # Drop one axis ("joint"), drop cert_decl on another, drop residual_assumptions on optimizer.
            matrix = [c for c in data["systematic_bridge_matrix"] if c["axis"] != "joint"]
            for c in matrix:
                if c["axis"] == "population":
                    c["cert_decl"] = None
                if c["axis"] == "optimizer":
                    c["residual_assumptions"] = []
            data["systematic_bridge_matrix"] = matrix
            _redigest(atlas_dir, "atlas/families/bridge.json", data)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("missing coverage for axis" in e and "joint" in e for e in errors))
            self.assertTrue(any("cert_decl" in e and "population" in e for e in errors))
            self.assertTrue(any("residual_assumptions" in e and "optimizer" in e for e in errors))

    def test_rejects_unverified_open_claim_and_size_budget(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            sp = atlas_dir / "strategic.json"
            st = json.loads(sp.read_text(encoding="utf-8"))
            st["open_frontiers_summary"][0]["nonvacuous_verified"] = False
            _write_json(sp, st)
            errors, _ = CHECK_ATLAS.validate_atlas_dir(
                atlas_dir, base, known_lean_decls=known, max_total_json_bytes=100
            )
            self.assertTrue(any("nonvacuous_verified" in e for e in errors))
            self.assertTrue(any("exceeds limit" in e for e in errors))

    def test_rejects_hardcoded_task_in_atlas_engine(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            atlas_dir, known = _make_valid_fixture(base)
            (base / "tools" / "atlas_engine" / "CertifyAtlas.lean").write_text(
                "def bad := \"ModArith\"\n", encoding="utf-8"
            )
            errors, _ = CHECK_ATLAS.validate_atlas_dir(atlas_dir, base, known_lean_decls=known)
            self.assertTrue(any("task-agnostic engine" in e and "ModArith" in e for e in errors))


if __name__ == "__main__":
    unittest.main()
