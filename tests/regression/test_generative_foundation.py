"""Regression unit tests for OpenTheory's generative graph certifier contract,
view projector determinism, Hasse spanning-tree invariants, and adversarial rejection.
"""
from __future__ import annotations

import copy
import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))

import views as view_proj  # noqa: E402
import check_generative  # noqa: E402


def _make_prop(ctx_id: str, canon: str, pretty: str, pred_name: str, tags: list[str] | None = None) -> dict:
    h = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return {
        "id": f"prop:sig0:{ctx_id}:{h}",
        "min_signature_id": "sig0",
        "min_context_id": ctx_id,
        "canonical_ast": canon,
        "ast": {"kind": "pred", "pred_idx": 0, "pred_name": pred_name, "args": []},
        "size": 2,
        "bool_depth": 0,
        "pretty": pretty,
        "origin": "enumerated",
        "min_budget_k": 2,
        "transport_links": [],
        "tags": tags or [],
    }


def _sample_graph() -> dict:
    p_a = _make_prop("ctx_a", "Pr(0,Nil)", "A()", "A", tags=["T1"])
    p_b = _make_prop("ctx_a", "Pr(1,Nil)", "B()", "B", tags=["T2"])
    p_c = _make_prop("ctx_a", "Pr(2,Nil)", "C()", "C", tags=["T3"])
    return {
        "schema_version": "1.0",
        "certified_by_lean": True,
        "certifier": {"tool": "tools/generative/CertifyGraph.lean"},
        "signatures": [{"id": "sig0"}],
        "contexts": [
            {"id": "ctx_a", "parent_ids": [], "active_structs": [], "enum_counts": {"k3_b0": 3}},
        ],
        "propositions": [p_a, p_b, p_c],
        "assumption_sets": [
            {
                "id": "aset_empty",
                "context_id": "ctx_a",
                "prop_ids": [],
                "closure_prop_ids": [],
                "closure_class_id": "cls_0",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.w0",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_a",
                "context_id": "ctx_a",
                "prop_ids": [p_a["id"]],
                "closure_prop_ids": [p_a["id"]],
                "closure_class_id": "cls_a",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wa",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_b",
                "context_id": "ctx_a",
                "prop_ids": [p_b["id"]],
                "closure_prop_ids": [p_b["id"]],
                "closure_class_id": "cls_b",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wb",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_ab",
                "context_id": "ctx_a",
                "prop_ids": [p_a["id"], p_b["id"]],
                "closure_prop_ids": sorted([p_a["id"], p_b["id"], p_c["id"]]),
                "closure_class_id": "cls_ab",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wab",
                "axioms": [],
                "certified_by_lean": True,
            },
        ],
        "sequents": [
            {
                "id": "seq_ab_c",
                "signature_id": "sig0",
                "context_id": "ctx_a",
                "assumption_set_id": "aset_ab",
                "closure_class_id": "cls_ab",
                "premise_ids": [p_a["id"], p_b["id"]],
                "conclusion_id": p_c["id"],
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "proof": {"certified_by_lean": True, "axioms": ["propext"], "used_sequent_ids": [], "used_library_decls": []},
                "counterexample": None,
                "currently_subset_minimal_in_R": True,
                "currently_weakest_class_in_R": True,
                "proved_subset_minimal": False,
                "tags": ["T1", "T4"],
            },
            {
                "id": "seq_a_not_c",
                "signature_id": "sig0",
                "context_id": "ctx_a",
                "assumption_set_id": "aset_a",
                "closure_class_id": "cls_a",
                "premise_ids": [p_a["id"]],
                "conclusion_id": p_c["id"],
                "status": "disproved",
                "tier": "none",
                "proof": {"certified_by_lean": False},
                "counterexample": {"kind": "formal", "certified_by_lean": True, "axioms": []},
                "currently_subset_minimal_in_R": False,
                "currently_weakest_class_in_R": False,
                "proved_subset_minimal": False,
                "tags": ["T2"],
            },
        ],
        "bridge_regions": [
            {
                "closure_class_id": "cls_a",
                "access_model": "queries",
                "distance_metric": "d",
                "bridge_status": "black-box-testable",
                "tester_lean_decl": "OpenTheory.Bridge.t",
                "axioms": [],
                "certified_by_lean": True,
            }
        ],
        "bridge_transfers": [
            {
                "id": "tr_1",
                "sequent_id": "seq_ab_c",
                "distance_metric": "d",
                "transfer_scope": "fixed-param",
                "penalty_formula": "b + B*eps",
                "regularity_lemmas": [],
                "lean_decl": "OpenTheory.Bridge.tr",
                "axioms": [],
                "certified_by_lean": True,
            }
        ],
        "isolation_theorems": [{"id": "iso", "kind": "syntactic", "lean_decl": "X", "axioms": [], "certified_by_lean": True}],
        "enumeration_theorems": [{"id": "en", "lean_decl": "Y", "axioms": [], "certified_by_lean": True}],
    }


class TestGenerativeViews(unittest.TestCase):
    def test_diamond_hasse_canonical_spanning_tree_single_occurrence(self) -> None:
        g = _sample_graph()
        classes, hasse_edges = view_proj.compute_hasse_by_context(g)
        self.assertEqual(classes["cls_ab"]["immediate_upper_covers"], ["cls_a", "cls_b"])
        self.assertEqual(classes["cls_ab"]["canonical_tree_parent"], "cls_a")
        tree_edges = [e for e in hasse_edges if e["child_class_id"] == "cls_ab" and e["is_tree_edge"]]
        nontree_edges = [e for e in hasse_edges if e["child_class_id"] == "cls_ab" and not e["is_tree_edge"]]
        self.assertEqual(len(tree_edges), 1)
        self.assertEqual(tree_edges[0]["parent_class_id"], "cls_a")
        self.assertEqual(len(nontree_edges), 1)
        self.assertEqual(nontree_edges[0]["parent_class_id"], "cls_b")

        projected = view_proj.project_all(g, strip_tags=False)
        atm = projected["assumptions-treemap.json"]
        ttm = projected["theorems-treemap.json"]

        cids = check_generative.collect_ids_by_kind(atm["root"], "closure_class")
        self.assertEqual(len(cids), len(set(cids)))
        self.assertEqual(len(cids), 4)

        lids = check_generative.collect_ids_by_kind(ttm["root"], "sequent_leaf")
        self.assertEqual(len(lids), len(set(lids)))
        self.assertEqual(len(lids), len(g["sequents"]))

        # Parent values are >= sum(children.value)
        val_errs: list[str] = []
        check_generative._check_parent_values_ge_children(atm["root"], val_errs, "atm")
        self.assertEqual(val_errs, [])

    def test_order_independent_consistency_merge_and_contradiction(self) -> None:
        g = _sample_graph()
        # Add an unknown member sharing cls_a BEFORE witnessed member
        dup = copy.deepcopy(g["assumption_sets"][1])
        dup["id"] = "aset_a_0_unknown"
        dup["consistency_status"] = "unknown"
        dup["consistency_lean"] = None
        g["assumption_sets"].insert(0, dup)
        classes, _ = view_proj.compute_hasse_by_context(g)
        self.assertEqual(classes["cls_a"]["consistency_status"], "witnessed")

        # Contradictory members in the same class MUST raise ValueError
        dup["consistency_status"] = "refuted-inconsistent"
        with self.assertRaises(ValueError):
            view_proj.compute_hasse_by_context(g)

    def test_tag_stripping_invariance(self) -> None:
        g = _sample_graph()
        v1 = view_proj.project_all(g, strip_tags=False)
        v2 = view_proj.project_all(g, strip_tags=True)
        for fname in v1:
            if fname == "theorems-treemap.json":
                self.assertEqual(
                    check_generative.structural_skeleton(v1[fname]["root"]),
                    check_generative.structural_skeleton(v2[fname]["root"]),
                )
            else:
                self.assertEqual(v1[fname], v2[fname])

    def test_disproved_sequent_marks_lean_certified_in_treemap_and_proof_dag(self) -> None:
        g = _sample_graph()
        projected = view_proj.project_all(g)
        ttm = projected["theorems-treemap.json"]
        leaves: list[dict] = []

        def walk(n: dict) -> None:
            if n.get("kind") == "sequent_leaf":
                leaves.append(n)
            for ch in n.get("children", []):
                walk(ch)

        walk(ttm["root"])
        by_id = {lf["sequent_id"]: lf for lf in leaves}
        self.assertTrue(by_id["seq_a_not_c"]["certified_by_lean"])
        pdag_by_id = {n["sequent_id"]: n for n in projected["proof-dag.json"]["nodes"]}
        self.assertTrue(pdag_by_id["seq_a_not_c"]["certified_by_lean"])
        self.assertEqual(pdag_by_id["seq_a_not_c"]["proof_kind"], "formal-countermodel")


class TestAdversarialGraphRejection(unittest.TestCase):
    """Adversarial rejection tests against check_generative.validate_graph using real atlas/graph.json."""

    def setUp(self) -> None:
        if not check_generative.GRAPH_PATH.exists():
            self.skipTest("atlas/graph.json not yet generated")
        self.base_graph = json.loads(check_generative.GRAPH_PATH.read_text(encoding="utf-8"))
        self.known_decls = check_generative.check_lean_decls.declared_names()

    def test_rejects_sorry_axiom(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sequents"][0]["proof"]["axioms"].append("sorryAx")
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("sorryAx" in e for e in errs))

    def test_rejects_fabricated_lean_decl_name(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sequents"][0]["proof"]["lean_decl"] = "OpenTheory.Generative.does_not_exist_123"
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("not found" in e for e in errs))

    def test_rejects_broken_witnessed_propagation(self) -> None:
        g = copy.deepcopy(self.base_graph)
        for a in g["assumption_sets"]:
            if a["prop_ids"] == []:
                a["consistency_status"] = "unknown"
                a["consistency_lean"] = None
                a["certified_by_lean"] = False
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("PROPAGATION VIOLATION" in e for e in errs))

    def test_rejects_proved_and_disproved_contradiction(self) -> None:
        g = copy.deepcopy(self.base_graph)
        s0 = copy.deepcopy(g["sequents"][0])
        s0["id"] = "seq_contradictory_clone"
        s0["status"] = "disproved"
        s0["counterexample"] = {
            "kind": "formal",
            "lean_decl": "OpenTheory.Generative.disproved_contF_imp_lipF",
            "axioms": [],
            "certified_by_lean": True,
        }
        g["sequents"].append(s0)
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("CONTRADICTION" in e for e in errs))

    def test_rejects_vacuous_minimality_claim(self) -> None:
        g = copy.deepcopy(self.base_graph)
        for s in g["sequents"]:
            if s["status"] == "proved-vacuous":
                s["currently_subset_minimal_in_R"] = True
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("vacuous status" in e for e in errs))

    def test_rejects_unbacked_permanent_minimality(self) -> None:
        g = copy.deepcopy(self.base_graph)
        # Drop one disproved countermodel while leaving proved_subset_minimal=true
        g["sequents"] = [s for s in g["sequents"] if s["id"] != "seq_disproved_lip_comp_drop_f"]
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("proved_subset_minimal=true" in e for e in errs))

    def test_rejects_sha256_tampering(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["propositions"][0]["canonical_ast"] = "TAMPERED"
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("SHA-256 canonical ID mismatch" in e for e in errs))

    def test_rejects_alpha_collision_tautology_on_substantive_sequent(self) -> None:
        g = copy.deepcopy(self.base_graph)
        target = next(
            s for s in g["sequents"]
            if s.get("tier") == "tier2-substantive" and s.get("premise_ids")
        )
        target["conclusion_id"] = target["premise_ids"][0]
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("ALPHA-COLLISION / REFLEXIVE TAUTOLOGY" in e for e in errs))

    def test_context_scoped_variable_binding_and_minimality(self) -> None:
        seqs = {s["id"]: s for s in self.base_graph["sequents"]}
        props = {p["id"]: p for p in self.base_graph["propositions"]}
        mono = seqs["native_uniformLossStable_mono"]
        self.assertNotIn(mono["conclusion_id"], mono["premise_ids"])
        pinsker = seqs["nseq_pinsker_ineq"]
        self.assertTrue(pinsker["proved_subset_minimal"])
        self.assertGreaterEqual(len(pinsker["premise_ids"]), 2)
        cnn = seqs["native_cnn_vs_mlp_sample_ratio"]
        self.assertEqual(len(cnn["premise_ids"]), 4)
        for pid in cnn["premise_ids"]:
            self.assertNotIn(":Mod", props[pid]["canonical_ast"])
        pos = seqs["native_pos_real_implies_nonneg"]
        self.assertEqual(props[pos["premise_ids"][0]]["pretty"], "0 < r")
        self.assertEqual(props[pos["conclusion_id"]]["pretty"], "0 ≤ r")
        native_mins = [
            s["id"] for s in self.base_graph["sequents"]
            if s.get("signature_id") == "sig_native_ml" and s.get("proved_subset_minimal")
        ]
        self.assertGreaterEqual(len(native_mins), 25)

    def test_canonical_vocabulary_audit_covers_all_theory_files(self) -> None:
        sys.path.insert(0, str(ROOT / "tools" / "generative"))
        import coverage_gate  # noqa: E402
        audit = coverage_gate.audit_canonical_vocabulary()
        by_scope = audit["by_scope"]
        total_disk = len(list((ROOT / "formal" / "core" / "Theory").rglob("*.lean")))
        total_counted = sum(v["files"] for v in by_scope.values())
        self.assertEqual(total_counted, total_disk)
        self.assertGreater(by_scope["core-canonical"]["files"], 0)
        self.assertGreater(by_scope["case-study-lab"]["files"], 0)


if __name__ == "__main__":
    unittest.main()
