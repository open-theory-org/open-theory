#!/usr/bin/env python3
"""Untrusted bounded conjecture enumeration, schematic deduction & native-Lean lattice engine (SPEC.md §3–§5).

ZERO-PYTHON TCB INVARIANT:
This script is 100% outside the Trusted Computing Base. It NEVER stamps `certified_by_lean = true`,
`axioms`, or verified theorem statuses into `atlas/graph.json`. Instead, it deterministically:
  1. Preserves frozen Milestone 1 (`sig0`) bounded premise enumeration (`sublists_len_le`) and
     schematic Tier-1/Tier-2 `RawNode` proof-tree proposal generation.
  2. Provides the **Native Lean Guarded-Rule Lattice Engine** (`NativeContext`, `NativeRule`,
     `rule_admissible_in_context`, `native_horn_closure`, `native_backward_chain`,
     `propose_native_derivations`) operating directly on canonical native Lean proposition IDs
     and `MetaM`-extracted guarded rules from `tools/generative/SpecializeSig.lean`.
  3. Enforces strict typeclass & side-condition guard discipline (fixing B1 permanently): never
     fires a rule whose `req_typeclasses` exceed `ctx.active_structs`, and never drops or collapses
     non-empty `side_conditions` missing from `premise_ids`.
  4. Records honest, measured `search_budget` (`steps_used`, `max_steps`, `budget_exhausted`) on
     every candidate and emits deterministic Lean composition plan JSON (`certified_by_lean: false`)
     consumable by `tools/generative/CertifyGraph.lean --proposals <file>`.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------------------
# Canonical AST representation (exact JSON mirror of `OpenTheory.Generative.RawNode`)
# ---------------------------------------------------------------------------

def node_key(node: dict[str, Any]) -> str:
    """Deterministic canonical string key for structural equality and hashing."""
    kind = node["kind"]
    if kind == "var":
        return f"V({node['idx']})"
    if kind == "meta":
        return f"M({node['name']})"
    if kind == "op":
        args = ",".join(node_key(a) for a in node.get("args", []))
        op_id = node.get("op_idx", node.get("op_name", "?"))
        return f"O({op_id},[{args}])"
    if kind == "pred":
        args = ",".join(node_key(a) for a in node.get("args", []))
        pred_id = node.get("pred_idx", node.get("pred_name", "?"))
        return f"Pr({pred_id},[{args}])"
    if kind == "eq":
        return f"Eq({node.get('ty', '?')},{node_key(node['lhs'])},{node_key(node['rhs'])})"
    if kind == "sep":
        return f"Sep({node.get('ty', '?')},{node_key(node['body'])})"
    if kind in ("top", "bot"):
        return kind.capitalize()
    if kind == "not":
        return f"Not({node_key(node['arg'])})"
    if kind in ("and", "or", "imp", "iff"):
        return f"{kind.capitalize()}({node_key(node['lhs'])},{node_key(node['rhs'])})"
    if kind in ("all", "ex"):
        return f"{kind.capitalize()}({node.get('ty', '?')},{node_key(node['body'])})"
    return json.dumps(node, sort_keys=True)


def match_pattern(
    pattern: dict[str, Any],
    target: dict[str, Any],
    env: dict[str, dict[str, Any]] | None = None,
) -> dict[str, dict[str, Any]] | None:
    """First-order syntactic unification/matching of a schematic pattern (with `kind='meta'`)
    against a ground `RawNode` AST. Returns the metavariable substitution or `None`."""
    subst = dict(env) if env is not None else {}
    pkind = pattern["kind"]
    if pkind == "meta":
        name = pattern["name"]
        if name in subst:
            return subst if node_key(subst[name]) == node_key(target) else None
        subst[name] = target
        return subst

    if pkind != target.get("kind"):
        return None

    if pkind == "var":
        return subst if pattern["idx"] == target["idx"] else None
    if pkind in ("top", "bot"):
        return subst
    if pkind in ("op", "pred"):
        key_field = "op_idx" if pkind == "op" else "pred_idx"
        if pattern.get(key_field) != target.get(key_field):
            # Allow name-based match when indices are omitted in standalone schematic specs
            name_field = "op_name" if pkind == "op" else "pred_name"
            if pattern.get(name_field) is None or pattern.get(name_field) != target.get(name_field):
                return None
        pargs = pattern.get("args", [])
        targs = target.get("args", [])
        if len(pargs) != len(targs):
            return None
        for pa, ta in zip(pargs, targs):
            subst = match_pattern(pa, ta, subst)
            if subst is None:
                return None
        return subst
    if pkind == "eq":
        if pattern.get("ty") is not None and pattern.get("ty") != target.get("ty"):
            return None
        subst = match_pattern(pattern["lhs"], target["lhs"], subst)
        if subst is None:
            return None
        return match_pattern(pattern["rhs"], target["rhs"], subst)
    if pkind == "not":
        return match_pattern(pattern["arg"], target["arg"], subst)
    if pkind in ("and", "or", "imp", "iff"):
        subst = match_pattern(pattern["lhs"], target["lhs"], subst)
        if subst is None:
            return None
        return match_pattern(pattern["rhs"], target["rhs"], subst)
    if pkind in ("all", "ex", "sep"):
        if pattern.get("ty") is not None and pattern.get("ty") != target.get("ty"):
            return None
        return match_pattern(pattern["body"], target["body"], subst)
    return subst if node_key(pattern) == node_key(target) else None


def apply_subst(pattern: dict[str, Any], subst: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Instantiate all `kind='meta'` holes in `pattern` using `subst`."""
    kind = pattern["kind"]
    if kind == "meta":
        if pattern["name"] not in subst:
            raise KeyError(f"Unbound schematic metavariable {pattern['name']!r}")
        return subst[pattern["name"]]
    if kind in ("var", "top", "bot"):
        return dict(pattern)
    if kind in ("op", "pred"):
        out = dict(pattern)
        out["args"] = [apply_subst(a, subst) for a in pattern.get("args", [])]
        return out
    if kind == "eq":
        return {
            "kind": "eq",
            "ty": pattern.get("ty"),
            "lhs": apply_subst(pattern["lhs"], subst),
            "rhs": apply_subst(pattern["rhs"], subst),
        }
    if kind == "not":
        return {"kind": "not", "arg": apply_subst(pattern["arg"], subst)}
    if kind in ("and", "or", "imp", "iff"):
        return {
            "kind": kind,
            "lhs": apply_subst(pattern["lhs"], subst),
            "rhs": apply_subst(pattern["rhs"], subst),
        }
    if kind in ("all", "ex", "sep"):
        return {
            "kind": kind,
            "ty": pattern.get("ty"),
            "body": apply_subst(pattern["body"], subst),
        }
    return dict(pattern)


# ---------------------------------------------------------------------------
# Exact bounded subset enumeration (`sublists_len_le` mirroring Lean `sublistsLenLE`)
# ---------------------------------------------------------------------------

def sublists_len_le(items: list[Any], max_len: int) -> list[list[Any]]:
    """Exact bounded-cardinality premise subset enumeration (order-preserving, duplicate-free).

    Matches `Foundations.Generative.sublistsLenLE` in cardinality and coverage:
    yields every sublist of `items` of length `0 <= r <= min(max_len, len(items))`.
    """
    if max_len < 0:
        return []
    out: list[list[Any]] = []
    upper = min(max_len, len(items))
    for r in range(upper + 1):
        for comb in itertools.combinations(items, r):
            out.append(list(comb))
    return out


# ---------------------------------------------------------------------------
# Schematic Tier-2 rules & concrete Deriv proof trees
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SchematicRule:
    """A reusable Tier-2 mathematical rule with optional schematic metavariables (`kind='meta'`).

    A rule is admissible in context `ctx` iff `set(req_structs) <= set(ctx_active_structs)`.
    """
    rule_id: str
    rule_idx: int
    req_structs: tuple[str, ...]
    premises: tuple[dict[str, Any], ...]
    conclusion: dict[str, Any]
    meta_vars: tuple[str, ...] = ()
    lean_soundness_decl: str = ""
    # Optional structural constraints: e.g., when instantiated on `sig0` multi-sort predicates,
    # rules can be polymorphic across `(X,Y)`, `(Y,Z)`, `(X,Z)` by tagging variants cleanly.


def default_sig0_schematic_rules() -> list[SchematicRule]:
    """Canonical reusable Milestone 1 Tier-2 schematic rules for `sig₀`.

    Unlike hardcoded ground-variable rules, these schematic rules unify over arbitrary terms
    (including arbitrarily deep compositions `comp(f_L, ... comp(f_2, f_1) ...)`).
    """
    m_f = {"kind": "meta", "name": "f"}
    m_g = {"kind": "meta", "name": "g"}
    m_L = {"kind": "meta", "name": "L"}
    m_L1 = {"kind": "meta", "name": "L1"}
    m_L2 = {"kind": "meta", "name": "L2"}
    m_E1 = {"kind": "meta", "name": "E1"}
    m_E2 = {"kind": "meta", "name": "E2"}
    m_d1 = {"kind": "meta", "name": "d1"}
    m_d2 = {"kind": "meta", "name": "d2"}
    m_B1 = {"kind": "meta", "name": "B1"}
    m_B2 = {"kind": "meta", "name": "B2"}

    return [
        # 0: ruleLipComp (aligned 1-to-1 with `OpenTheory.Generative.m1Rules[0]`)
        SchematicRule(
            rule_id="ruleLipComp",
            rule_idx=0,
            req_structs=("PseudoEMetricSpace[X]", "PseudoEMetricSpace[Y]", "PseudoEMetricSpace[Z]"),
            premises=(
                {"kind": "pred", "pred_idx": 3, "pred_name": "LipschitzXY", "args": [m_L1, m_f]},
                {"kind": "pred", "pred_idx": 4, "pred_name": "LipschitzYZ", "args": [m_L2, m_g]},
            ),
            conclusion={
                "kind": "pred",
                "pred_idx": 5,
                "pred_name": "LipschitzXZ",
                "args": [
                    {"kind": "op", "op_idx": 3, "op_name": "nnrealMul", "args": [m_L2, m_L1]},
                    {"kind": "op", "op_idx": 2, "op_name": "compXYZ", "args": [m_g, m_f]},
                ],
            },
            meta_vars=("L1", "L2", "f", "g"),
            lean_soundness_decl="OpenTheory.Generative.ruleLipComp_sound",
        ),
        # 1: ruleLipContF (`m1Rules[1]`)
        SchematicRule(
            rule_id="ruleLipContF",
            rule_idx=1,
            req_structs=("PseudoEMetricSpace[X]", "PseudoEMetricSpace[Y]", "TopologicalSpace[X]", "TopologicalSpace[Y]"),
            premises=({"kind": "pred", "pred_idx": 3, "pred_name": "LipschitzXY", "args": [m_L, m_f]},),
            conclusion={"kind": "pred", "pred_idx": 0, "pred_name": "ContinuousXY", "args": [m_f]},
            meta_vars=("L", "f"),
            lean_soundness_decl="OpenTheory.Generative.ruleLipContF_sound",
        ),
        # 2: ruleLipContGF (`m1Rules[2]`)
        SchematicRule(
            rule_id="ruleLipContGF",
            rule_idx=2,
            req_structs=("PseudoEMetricSpace[X]", "PseudoEMetricSpace[Z]", "TopologicalSpace[X]", "TopologicalSpace[Z]"),
            premises=({"kind": "pred", "pred_idx": 5, "pred_name": "LipschitzXZ", "args": [m_L, m_f]},),
            conclusion={"kind": "pred", "pred_idx": 2, "pred_name": "ContinuousXZ", "args": [m_f]},
            meta_vars=("L", "f"),
            lean_soundness_decl="OpenTheory.Generative.ruleLipContGF_sound",
        ),
        # 3: ruleContComp (`m1Rules[3]`)
        SchematicRule(
            rule_id="ruleContComp",
            rule_idx=3,
            req_structs=("TopologicalSpace[X]", "TopologicalSpace[Y]", "TopologicalSpace[Z]"),
            premises=(
                {"kind": "pred", "pred_idx": 0, "pred_name": "ContinuousXY", "args": [m_f]},
                {"kind": "pred", "pred_idx": 1, "pred_name": "ContinuousYZ", "args": [m_g]},
            ),
            conclusion={
                "kind": "pred",
                "pred_idx": 2,
                "pred_name": "ContinuousXZ",
                "args": [{"kind": "op", "op_idx": 2, "op_name": "compXYZ", "args": [m_g, m_f]}],
            },
            meta_vars=("f", "g"),
            lean_soundness_decl="OpenTheory.Generative.ruleContComp_sound",
        ),
        # 4: ruleContMeasF (`m1Rules[4]`, requires BorelSpace compatibility join!)
        SchematicRule(
            rule_id="ruleContMeasF",
            rule_idx=4,
            req_structs=(
                "TopologicalSpace[X]", "TopologicalSpace[Y]",
                "MeasurableSpace[X]", "MeasurableSpace[Y]",
                "BorelSpace[X]", "BorelSpace[Y]",
            ),
            premises=({"kind": "pred", "pred_idx": 0, "pred_name": "ContinuousXY", "args": [m_f]},),
            conclusion={"kind": "pred", "pred_idx": 6, "pred_name": "MeasurableXY", "args": [m_f]},
            meta_vars=("f",),
            lean_soundness_decl="OpenTheory.Generative.ruleContMeasF_sound",
        ),
        # 5: ruleContMeasGF (`m1Rules[5]`, requires BorelSpace compatibility join!)
        SchematicRule(
            rule_id="ruleContMeasGF",
            rule_idx=5,
            req_structs=(
                "TopologicalSpace[X]", "TopologicalSpace[Z]",
                "MeasurableSpace[X]", "MeasurableSpace[Z]",
                "BorelSpace[X]", "BorelSpace[Z]",
            ),
            premises=({"kind": "pred", "pred_idx": 2, "pred_name": "ContinuousXZ", "args": [m_f]},),
            conclusion={"kind": "pred", "pred_idx": 8, "pred_name": "MeasurableXZ", "args": [m_f]},
            meta_vars=("f",),
            lean_soundness_decl="OpenTheory.Generative.ruleContMeasGF_sound",
        ),
        # 6: ruleProbUnion (`m1Rules[6]`)
        SchematicRule(
            rule_id="ruleProbUnion",
            rule_idx=6,
            req_structs=("IsProbabilityMeasure[X]",),
            premises=(
                {"kind": "pred", "pred_idx": 9, "pred_name": "ProbLeX", "args": [m_E1, m_d1]},
                {"kind": "pred", "pred_idx": 9, "pred_name": "ProbLeX", "args": [m_E2, m_d2]},
            ),
            conclusion={
                "kind": "pred",
                "pred_idx": 9,
                "pred_name": "ProbLeX",
                "args": [
                    {"kind": "op", "op_idx": 6, "op_name": "unionX", "args": [m_E1, m_E2]},
                    {"kind": "op", "op_idx": 4, "op_name": "ennrealAdd", "args": [m_d1, m_d2]},
                ],
            },
            meta_vars=("E1", "E2", "d1", "d2"),
            lean_soundness_decl="OpenTheory.Generative.ruleProbUnion_sound",
        ),
        # 7: ruleCostComp (`m1Rules[7]`)
        SchematicRule(
            rule_id="ruleCostComp",
            rule_idx=7,
            req_structs=("SubadditiveCost[X, Y, Z]",),
            premises=(
                {"kind": "pred", "pred_idx": 10, "pred_name": "CostLeXY", "args": [m_f, m_B1]},
                {"kind": "pred", "pred_idx": 11, "pred_name": "CostLeYZ", "args": [m_g, m_B2]},
            ),
            conclusion={
                "kind": "pred",
                "pred_idx": 12,
                "pred_name": "CostLeXZ",
                "args": [
                    {"kind": "op", "op_idx": 2, "op_name": "compXYZ", "args": [m_g, m_f]},
                    {"kind": "op", "op_idx": 5, "op_name": "natAdd", "args": [m_B2, m_B1]},
                ],
            },
            meta_vars=("f", "g", "B1", "B2"),
            lean_soundness_decl="OpenTheory.Generative.ruleCostComp_sound",
        ),
    ]


# ---------------------------------------------------------------------------
# Budgeted proof search (Tier-1 natural deduction + schematic Tier-2 chaining)
# ---------------------------------------------------------------------------

@dataclass
class SearchBudget:
    calculus_id: str = "D_tier1_plus_schematic_tier2_v1"
    max_size_k: int = 4
    max_bool_depth_b: int = 0
    max_steps: int = 256
    max_depth: int = 6
    max_forward_rounds: int = 4


@dataclass
class ProofResult:
    status: str  # "proved-candidate" | "unresolved"
    tier: str    # "tier1-logical" | "tier2-substantive" | "none"
    deriv: dict[str, Any] | None = None
    used_rules: list[str] = field(default_factory=list)
    steps_used: int = 0
    vacuous_bot_elim: bool = False


def _collect_rule_ids(deriv: dict[str, Any]) -> tuple[list[str], bool]:
    """Return `(sorted_rule_ids, used_bot_elim)` from a `Deriv` JSON tree."""
    rules: set[str] = set()
    used_bot = False

    def walk(d: dict[str, Any]) -> None:
        nonlocal used_bot
        k = d["kind"]
        if k == "ruleApp":
            rules.add(d["rule_id"])
            for sub in d.get("premises", []):
                walk(sub)
        elif k == "botElim":
            used_bot = True
            walk(d["sub"])
        else:
            for field_name in ("sub", "d1", "d2", "d3"):
                if field_name in d and isinstance(d[field_name], dict):
                    walk(d[field_name])

    walk(deriv)
    return sorted(rules), used_bot


def _instantiate_rule_forward(
    rule: SchematicRule,
    known_list: list[tuple[str, dict[str, Any], dict[str, Any]]],
    max_step_budget: int,
    steps: list[int],
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Match a schematic rule's premises against currently derived facts `(key, ast, deriv)`.

    Returns a list of `(derived_concl_ast, deriv_tree)` pairs. Strictly enforces `steps[0] <= max_step_budget`.
    """
    results: list[tuple[dict[str, Any], dict[str, Any]]] = []
    n_prems = len(rule.premises)

    def backtrack(idx: int, subst: dict[str, dict[str, Any]], sub_derivs: list[dict[str, Any]]) -> None:
        if steps[0] >= max_step_budget:
            return
        if idx == n_prems:
            concl_ast = apply_subst(rule.conclusion, subst)
            deriv = {
                "kind": "ruleApp",
                "rule_idx": rule.rule_idx,
                "rule_id": rule.rule_id,
                "subst": subst,
                "premises": list(sub_derivs),
            }
            results.append((concl_ast, deriv))
            return
        pat = rule.premises[idx]
        for _, fact_ast, fact_deriv in known_list:
            if steps[0] >= max_step_budget:
                return
            steps[0] += 1
            next_subst = match_pattern(pat, fact_ast, subst)
            if next_subst is not None:
                sub_derivs.append(fact_deriv)
                backtrack(idx + 1, next_subst, sub_derivs)
                sub_derivs.pop()

    backtrack(0, {}, [])
    return results


def search_derivation(
    premises: list[dict[str, Any]],
    goal: dict[str, Any],
    active_structs: set[str],
    rules: list[SchematicRule],
    budget: SearchBudget,
) -> ProofResult:
    """Budgeted Tier-1 natural-deduction + schematic Tier-2 forward-chaining prover.

    Every step increments `steps[0]` so `SearchResult.steps_used` is an exact, honest count
    of work performed (never fabricated).
    """
    steps = [0]
    admissible_rules = [r for r in rules if set(r.req_structs) <= active_structs]

    def expand_known(hyps: list[dict[str, Any]]) -> dict[str, tuple[dict[str, Any], dict[str, Any]]]:
        """Forward-close `hyps` under Tier-1 elimination (`∧`, `↔`, `→` MP) and admissible Tier-2 rules."""
        known: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
        for idx, h in enumerate(hyps):
            k = node_key(h)
            if k not in known:
                known[k] = (h, {"kind": "hyp", "idx": idx})

        # Unpack conjunctions & equivalences first (Tier-1 elimination)
        queue = list(known.values())
        while queue and steps[0] < budget.max_steps:
            ast, drv = queue.pop(0)
            steps[0] += 1
            if ast["kind"] == "and":
                lk, rk = node_key(ast["lhs"]), node_key(ast["rhs"])
                if lk not in known:
                    ld = {"kind": "andElimL", "rhs": ast["rhs"], "sub": drv}
                    known[lk] = (ast["lhs"], ld)
                    queue.append((ast["lhs"], ld))
                if rk not in known:
                    rd = {"kind": "andElimR", "lhs": ast["lhs"], "sub": drv}
                    known[rk] = (ast["rhs"], rd)
                    queue.append((ast["rhs"], rd))

        # Bounded forward chaining with Tier-1 MP / iff-elim / ¬-elim + admissible schematic Tier-2 rules
        for _ in range(budget.max_forward_rounds):
            if steps[0] >= budget.max_steps:
                break
            added_any = False
            snapshot = [(k, v[0], v[1]) for k, v in known.items()]

            # Tier-1 modus ponens, biconditional elim (`CheckDeriv.iffElimL/R`), & contradiction (`CheckDeriv.notElim`)
            for _, ast, drv in snapshot:
                if steps[0] >= budget.max_steps:
                    break
                if ast["kind"] == "imp":
                    ak = node_key(ast["lhs"])
                    if ak in known:
                        steps[0] += 1
                        bk = node_key(ast["rhs"])
                        if bk not in known:
                            bd = {"kind": "impElim", "p": ast["lhs"], "dImp": drv, "dP": known[ak][1]}
                            known[bk] = (ast["rhs"], bd)
                            added_any = True
                elif ast["kind"] == "iff":
                    lk = node_key(ast["lhs"])
                    rk = node_key(ast["rhs"])
                    if lk in known and rk not in known:
                        steps[0] += 1
                        bd = {"kind": "iffElimL", "p": ast["lhs"], "dIff": drv, "dP": known[lk][1]}
                        known[rk] = (ast["rhs"], bd)
                        added_any = True
                    if rk in known and lk not in known:
                        steps[0] += 1
                        bd = {"kind": "iffElimR", "q": ast["rhs"], "dIff": drv, "dQ": known[rk][1]}
                        known[lk] = (ast["lhs"], bd)
                        added_any = True
                elif ast["kind"] == "not":
                    ak = node_key(ast["arg"])
                    if ak in known:
                        steps[0] += 1
                        bot_ast = {"kind": "bot"}
                        bk = node_key(bot_ast)
                        if bk not in known:
                            # Argument order aligned with Lean `Deriv.notElim p dNot dP`
                            bd = {"kind": "notElim", "p": ast["arg"], "dNot": drv, "dP": known[ak][1]}
                            known[bk] = (bot_ast, bd)
                            added_any = True

            # Admissible schematic Tier-2 rules
            for rule in admissible_rules:
                if steps[0] >= budget.max_steps:
                    break
                derived = _instantiate_rule_forward(rule, snapshot, budget.max_steps, steps)
                for concl_ast, concl_deriv in derived:
                    ck = node_key(concl_ast)
                    if ck not in known:
                        known[ck] = (concl_ast, concl_deriv)
                        added_any = True
            if not added_any:
                break

        return known

    def prove(hyps: list[dict[str, Any]], target: dict[str, Any], depth: int) -> dict[str, Any] | None:
        if depth > budget.max_depth or steps[0] >= budget.max_steps:
            return None
        steps[0] += 1

        # 1. Direct lookup & forward closure
        known = expand_known(hyps)
        tk = node_key(target)
        if tk in known:
            return known[tk][1]

        # 2. Ex falso (`bot` derived)
        bot_key = node_key({"kind": "bot"})
        if bot_key in known:
            return {"kind": "botElim", "sub": known[bot_key][1]}

        # 3. Structural Tier-1 introduction rules
        kind = target["kind"]
        if kind == "top":
            return {"kind": "topIntro"}
        if kind == "eq" and node_key(target["lhs"]) == node_key(target["rhs"]):
            return {"kind": "eqRefl", "ty": target.get("ty"), "term": target["lhs"]}
        if kind == "and":
            d1 = prove(hyps, target["lhs"], depth + 1)
            if d1 is not None:
                d2 = prove(hyps, target["rhs"], depth + 1)
                if d2 is not None:
                    return {"kind": "andIntro", "d1": d1, "d2": d2}
        if kind == "imp":
            sub = prove([target["lhs"]] + hyps, target["rhs"], depth + 1)
            if sub is not None:
                return {"kind": "impIntro", "sub": sub}
        if kind == "not":
            sub = prove([target["arg"]] + hyps, {"kind": "bot"}, depth + 1)
            if sub is not None:
                return {"kind": "notIntro", "sub": sub}
        if kind == "iff":
            d1 = prove([target["lhs"]] + hyps, target["rhs"], depth + 1)
            if d1 is not None:
                d2 = prove([target["rhs"]] + hyps, target["lhs"], depth + 1)
                if d2 is not None:
                    # Directly aligned with Lean `Deriv.iffIntro dLR dRL` (no extra impIntro wrapper)
                    return {"kind": "iffIntro", "dLR": d1, "dRL": d2}
        if kind == "or":
            d1 = prove(hyps, target["lhs"], depth + 1)
            if d1 is not None:
                return {"kind": "orIntroL", "sub": d1}
            d2 = prove(hyps, target["rhs"], depth + 1)
            if d2 is not None:
                return {"kind": "orIntroR", "sub": d2}
        if kind == "eq":
            # Symmetry check against known equalities
            rev = {"kind": "eq", "ty": target.get("ty"), "lhs": target["rhs"], "rhs": target["lhs"]}
            rk = node_key(rev)
            if rk in known:
                return {"kind": "eqSymm", "sub": known[rk][1]}

        return None

    deriv = prove(premises, goal, 0)
    if deriv is None:
        return ProofResult(
            status="unresolved",
            tier="none",
            deriv=None,
            used_rules=[],
            steps_used=steps[0],
            vacuous_bot_elim=False,
        )

    used_rules, used_bot = _collect_rule_ids(deriv)
    tier = "tier2-substantive" if used_rules else "tier1-logical"
    return ProofResult(
        status="proved-candidate",
        tier=tier,
        deriv=deriv,
        used_rules=used_rules,
        steps_used=steps[0],
        vacuous_bot_elim=used_bot,
    )


# ---------------------------------------------------------------------------
# Bounded exploration over C_{k,b,m}(Σ, Γ) across all DAG contexts
# ---------------------------------------------------------------------------

def compute_nonvacuous_horn_closure(
    seed_prop_ids: list[str],
    proved_candidates: list[dict[str, Any]],
    ctx_id: str,
) -> list[str]:
    """Compute Moore closure of `seed_prop_ids` strictly from non-vacuous proved candidates.

    Never includes `botElim` / vacuous sequents in closure rules (`ML-2`).
    """
    cl = set(seed_prop_ids)
    rules = [
        (set(s["premise_ids"]), s["conclusion_id"])
        for s in proved_candidates
        if s["context_id"] == ctx_id
        and s["status"] == "proved-candidate"
        and not s.get("vacuous_bot_elim", False)
        and s.get("tier") == "tier2-substantive"
    ]
    changed = True
    while changed:
        changed = False
        for prems, concl in rules:
            if prems <= cl and concl not in cl:
                cl.add(concl)
                changed = True
    return sorted(cl)


def explore_context(
    ctx_id: str,
    active_structs: list[str],
    prop_pool: list[dict[str, Any]],
    rules: list[SchematicRule],
    max_premises_m: int = 2,
    budget: SearchBudget | None = None,
    max_candidates: int | None = None,
) -> dict[str, Any]:
    """Systematically explore bounded candidate sequents `C_{k,b,m}(Σ, Γ)` for one DAG context.

    - Enumerates premise subsets via `sublists_len_le(prop_pool, max_premises_m)`.
    - Excludes trivial `p ∈ A` reflexivity tautologies from substantive reporting while recording
      the exact total candidate space size `|C_{k,b,m}|`.
    - Marks any unreached candidates (if `max_candidates` caps the run) explicitly as `uninvestigated`,
      never silently dropping them.
    """
    b = budget or SearchBudget()
    active_set = set(active_structs)
    prem_subsets = sublists_len_le(prop_pool, max_premises_m)
    total_candidate_space = len(prem_subsets) * len(prop_pool)

    candidates: list[dict[str, Any]] = []
    investigated = 0
    uninvestigated = 0
    proved_non_taut = 0
    unresolved_count = 0

    for prem_list in prem_subsets:
        prem_ids = [p["id"] for p in prem_list]
        prem_id_set = set(prem_ids)
        prem_asts = [p["ast"] for p in prem_list]
        for concl in prop_pool:
            cid = concl["id"]
            if cid in prem_id_set:
                # Skip trivial reflexive hypothesis tautologies `A, P ⊢ P` from search budget
                continue
            if max_candidates is not None and investigated >= max_candidates:
                uninvestigated += 1
                continue
            investigated += 1
            res = search_derivation(prem_asts, concl["ast"], active_set, rules, b)
            entry: dict[str, Any] = {
                "context_id": ctx_id,
                "premise_ids": prem_ids,
                "conclusion_id": cid,
                "status": res.status,
                "tier": res.tier,
                "certified_by_lean": False,
                "used_rules": res.used_rules,
                "vacuous_bot_elim": res.vacuous_bot_elim,
                "search_budget": {
                    "calculus_id": b.calculus_id,
                    "max_size_k": b.max_size_k,
                    "max_bool_depth_b": b.max_bool_depth_b,
                    "max_steps": b.max_steps,
                    "steps_used": res.steps_used,
                },
            }
            if res.deriv is not None:
                entry["deriv"] = res.deriv
                proved_non_taut += 1
            else:
                unresolved_count += 1
            candidates.append(entry)

    # Identify currently subset-minimal proved non-vacuous candidates in this context
    proved_keys = {
        (tuple(sorted(c["premise_ids"])), c["conclusion_id"])
        for c in candidates
        if c["status"] == "proved-candidate" and not c["vacuous_bot_elim"]
    }
    for c in candidates:
        if c["status"] == "proved-candidate" and not c["vacuous_bot_elim"]:
            prems = list(c["premise_ids"])
            is_min = True
            for r in range(len(prems)):
                for sub in itertools.combinations(prems, r):
                    if (tuple(sorted(sub)), c["conclusion_id"]) in proved_keys:
                        is_min = False
                        break
                if not is_min:
                    break
            c["currently_subset_minimal_candidate"] = is_min
        else:
            c["currently_subset_minimal_candidate"] = False

    return {
        "context_id": ctx_id,
        "active_structs": sorted(active_structs),
        "pool_size": len(prop_pool),
        "max_premises_m": max_premises_m,
        "total_candidate_space": total_candidate_space,
        "investigated_non_reflexive": investigated,
        "uninvestigated_non_reflexive": uninvestigated,
        "proved_candidates": proved_non_taut,
        "unresolved_candidates": unresolved_count,
        "candidates": candidates,
    }


def explore_graph_file(
    graph_path: Path,
    max_premises_m: int = 2,
    max_steps: int = 256,
    max_candidates_per_ctx: int | None = 500,
) -> dict[str, Any]:
    """Run untrusted bounded conjecture exploration across contexts in a Lean-certified `graph.json`."""
    graph = json.loads(graph_path.read_text(encoding="utf-8"))
    props = graph.get("propositions", [])
    rules = default_sig0_schematic_rules()
    budget = SearchBudget(max_steps=max_steps)

    # Filter propositions admissible in each context using structural guards
    sigs = graph.get("signatures", [{}])
    sig0 = next((s for s in sigs if s.get("id") == "sig0"), sigs[0] if sigs else {})
    preds_by_idx = {
        idx: set(p.get("req_structs", []))
        for idx, p in enumerate(sig0.get("preds", []))
    }
    ops_by_idx = {
        idx: set(o.get("req_structs", []))
        for idx, o in enumerate(sig0.get("ops", []))
    }

    def ast_req_structs(ast: dict[str, Any]) -> set[str]:
        k = ast.get("kind")
        req: set[str] = set()
        if k == "pred":
            req |= preds_by_idx.get(ast.get("pred_idx", -1), set())
            for a in ast.get("args", []):
                req |= ast_req_structs(a)
        elif k == "op":
            req |= ops_by_idx.get(ast.get("op_idx", -1), set())
            for a in ast.get("args", []):
                req |= ast_req_structs(a)
        elif k in ("eq", "and", "or", "imp", "iff"):
            req |= ast_req_structs(ast["lhs"]) | ast_req_structs(ast["rhs"])
        elif k == "not":
            req |= ast_req_structs(ast["arg"])
        elif k in ("all", "ex", "sep"):
            req |= ast_req_structs(ast["body"])
        elif k == "native":
            req |= set(ast.get("req_typeclasses", []))
        return req

    context_reports = []
    for ctx in graph.get("contexts", []):
        if ctx.get("signature_id", "sig0") != "sig0":
            continue
        active = set(ctx.get("active_structs", []))
        ctx_pool = [
            p for p in props
            if p.get("min_signature_id", "sig0") == "sig0" and ast_req_structs(p["ast"]) <= active
        ]
        report = explore_context(
            ctx_id=ctx["id"],
            active_structs=ctx.get("active_structs", []),
            prop_pool=ctx_pool,
            rules=rules,
            max_premises_m=max_premises_m,
            budget=budget,
            max_candidates=max_candidates_per_ctx,
        )
        context_reports.append(report)

    return {
        "schema_version": "1.0",
        "trusted": False,
        "certified_by_lean": False,
        "tool": "tools/generative/deduce.py",
        "source_graph": str(graph_path),
        "contexts": context_reports,
    }


# ---------------------------------------------------------------------------
# Native Lean Guarded-Rule Lattice Engine (Milestones 2-5, 0% Python TCB)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NativeContext:
    """Native Lean structural context in the extension DAG."""
    id: str
    active_structs: frozenset[str] = frozenset()
    parent_ids: tuple[str, ...] = ()


@dataclass(frozen=True)
class NativeRule:
    """A `MetaM`-extracted guarded native Lean rule (`SpecializeSig.lean` contract).

    Preserves exact required typeclasses (`req_typeclasses`) and side conditions
    (`side_conditions`) so conditional / typeclass-guarded implications NEVER
    collapse into unconditional Horn edges (fixes B1 permanently).
    """
    rule_id: str
    lean_decl: str
    req_typeclasses: tuple[str, ...]
    premise_ids: tuple[str, ...]
    side_conditions: tuple[str, ...]
    conclusion_id: str
    tier: str = "tier2-substantive"
    context_id: str = ""
    is_conditional: bool = False
    vacuous: bool = False


@dataclass
class NativeClosureResult:
    """Result of non-vacuous guarded Horn closure `Cl_R(A)` in a native context."""
    context_id: str
    seed_prop_ids: list[str]
    closure_prop_ids: list[str]
    derived_prop_ids: list[str]
    provenance: dict[str, dict[str, Any]]
    steps_used: int
    rounds_used: int
    budget_exhausted: bool = False


@dataclass
class NativeChainResult:
    """Result of budgeted goal-directed backward chaining over guarded native rules."""
    found: bool
    steps: list[dict[str, Any]]
    used_rules: list[str]
    used_lean_decls: list[str]
    req_typeclasses: list[str]
    tier: str
    steps_used: int
    budget_exhausted: bool = False


def native_context_from_dict(data: dict[str, Any]) -> NativeContext:
    """Deserialize a native catalog context entry into `NativeContext`."""
    return NativeContext(
        id=str(data["id"]),
        active_structs=frozenset(data.get("active_structs", [])),
        parent_ids=tuple(data.get("parent_ids", [])),
    )


def native_rule_from_dict(data: dict[str, Any]) -> NativeRule:
    """Deserialize a `SpecializeSig.lean` rule entry into `NativeRule` (never copies axioms/TCB)."""
    req_tc = data.get("req_typeclasses")
    if req_tc is None:
        req_tc = data.get("req_structs", [])
    return NativeRule(
        rule_id=str(data["rule_id"]),
        lean_decl=str(data["lean_decl"]),
        req_typeclasses=tuple(req_tc),
        premise_ids=tuple(data.get("premise_ids", [])),
        side_conditions=tuple(data.get("side_conditions", [])),
        conclusion_id=str(data["conclusion_id"]),
        tier=str(data.get("tier", "tier2-substantive")),
        context_id=str(data.get("context_id", "")),
        is_conditional=bool(data.get("is_conditional", False)),
        vacuous=bool(data.get("vacuous", False)),
    )


def native_closure_class_id(ctx_id: str, closure_prop_ids: list[str]) -> str:
    """Canonical Moore-closure class ID bit-for-bit aligned with `CertifyGraph.closureClassId`."""
    sorted_cl = sorted(set(closure_prop_ids))
    key = f"{ctx_id}|{','.join(sorted_cl)}"
    return f"cls:{ctx_id}:{hashlib.sha256(key.encode('utf-8')).hexdigest()[:16]}"


def native_assumption_set_id(ctx_id: str, prop_ids: list[str]) -> str:
    """Canonical assumption set ID bit-for-bit aligned with `CertifyGraph.assumptionSetId`."""
    sorted_pids = sorted(set(prop_ids))
    key = f"{ctx_id}|{','.join(sorted_pids)}"
    return f"aset:{ctx_id}:{hashlib.sha256(key.encode('utf-8')).hexdigest()[:16]}"


def _native_proposal_id(signature_id: str, ctx_id: str, premise_ids: list[str], conclusion_id: str) -> str:
    sorted_prems = sorted(set(premise_ids))
    key = f"{signature_id}|{ctx_id}|{','.join(sorted_prems)}|-|{conclusion_id}"
    return f"plan:{ctx_id}:{hashlib.sha256(key.encode('utf-8')).hexdigest()[:16]}"


def _normalize_str_set(values: Any) -> set[str]:
    """Normalize a string or iterable of strings into a set of non-empty stripped strings."""
    if not values:
        return set()
    if isinstance(values, str):
        s = values.strip()
        return {s} if s else set()
    out: set[str] = set()
    for v in values:
        if isinstance(v, str):
            s = v.strip()
            if s:
                out.add(s)
    return out


def _prop_req_typeclasses(prop: dict[str, Any]) -> set[str]:
    """Extract all required typeclasses/structs for a native proposition dict."""
    ast = prop.get("ast") or {}
    return (
        _normalize_str_set(ast.get("req_typeclasses"))
        | _normalize_str_set(ast.get("req_structs"))
        | _normalize_str_set(prop.get("req_typeclasses"))
        | _normalize_str_set(prop.get("req_structs"))
    )


def prop_admissible_in_context(prop: dict[str, Any], ctx: NativeContext) -> bool:
    """Strictly verify that every required typeclass of `prop` is active in `ctx`.

    Native propositions with non-empty `req_typeclasses` are NEVER leaked into contexts
    lacking those typeclasses.
    """
    req = _prop_req_typeclasses(prop)
    if not req:
        return True
    active = _normalize_str_set(ctx.active_structs)
    return req <= active


def _is_vacuous_bot_prop(prop: dict[str, Any] | None) -> bool:
    """Return True iff `prop` represents syntactic falsum (`bot` / `False`)."""
    if not prop:
        return False
    ast = prop.get("ast") or {}
    if ast.get("kind") == "bot":
        return True
    head = str(ast.get("head") or "").strip()
    if head in ("False", "Bot", "bot"):
        return True
    canon = str(prop.get("canonical_ast") or "").strip()
    if canon in ("Bot", "bot", "False"):
        return True
    return False


def _is_vacuous_bot_rule(
    rule: NativeRule,
    props_by_id: dict[str, dict[str, Any]] | None = None,
) -> bool:
    """Return True iff `rule` is a vacuous ex-falso / `bot` elimination rule."""
    if rule.vacuous:
        return True
    if rule.rule_id.lower() in ("botelim", "rule_bot_elim", "exfalso", "false_elim"):
        return True
    if rule.lean_decl in ("False.elim", "False.rec", "absurd"):
        return True
    if props_by_id is not None:
        for pid in rule.premise_ids:
            if _is_vacuous_bot_prop(props_by_id.get(pid)):
                return True
    return False


def _non_empty_side_conditions(rule: NativeRule) -> list[str]:
    out: list[str] = []
    for sc in rule.side_conditions:
        if sc is None:
            continue
        if isinstance(sc, str):
            if sc.strip():
                out.append(sc)
        else:
            out.append(str(sc))
    return out


def rule_admissibility_reason(
    rule: NativeRule,
    ctx: NativeContext,
    props_by_id: dict[str, dict[str, Any]] | None = None,
) -> str | None:
    """Return `None` iff `rule` is strictly admissible in `ctx`, else a diagnostic reason string.

    Strict guard discipline (fixes B1 permanently):
      1. Rejects vacuous rules (`rule.vacuous == True`) and vacuous `bot` / `False.elim` rules.
      2. Requires `set(rule.req_typeclasses) <= set(ctx.active_structs)`.
      3. When `props_by_id` is supplied, requires every premise and conclusion proposition's
         `req_typeclasses` to be strictly contained in `ctx.active_structs` (so native
         propositions with non-empty `req_typeclasses` NEVER leak via a rule).
      4. Requires every non-empty `side_condition` to be explicitly present in `rule.premise_ids`
         (so conditional rules can NEVER silently drop side conditions!).
      5. Rejects `is_conditional == True` rules with empty `premise_ids`.
    """
    if rule.vacuous:
        return "vacuous_rule"
    if _is_vacuous_bot_rule(rule, props_by_id=props_by_id):
        return "vacuous_bot_rule"
    active = _normalize_str_set(ctx.active_structs)
    missing_tc = sorted(_normalize_str_set(rule.req_typeclasses) - active)
    if missing_tc:
        return f"missing_typeclasses:{','.join(missing_tc)}"
    if props_by_id is not None:
        missing_prop_tc: set[str] = set()
        involved_pids = list(rule.premise_ids) + list(_non_empty_side_conditions(rule)) + [rule.conclusion_id]
        for pid in involved_pids:
            p = props_by_id.get(pid)
            if p is not None:
                missing_prop_tc |= (_prop_req_typeclasses(p) - active)
        if missing_prop_tc:
            return f"missing_prop_typeclasses:{','.join(sorted(missing_prop_tc))}"
    prem_set = set(rule.premise_ids)
    missing_sc = sorted({sc for sc in _non_empty_side_conditions(rule) if sc not in prem_set})
    if missing_sc:
        return f"collapsed_side_conditions:{','.join(missing_sc)}"
    if rule.is_conditional and not prem_set:
        return "conditional_without_premises"
    return None


def rule_admissible_in_context(
    rule: NativeRule,
    ctx: NativeContext,
    props_by_id: dict[str, dict[str, Any]] | None = None,
) -> bool:
    """Return True ONLY when `set(rule.req_typeclasses) <= ctx.active_structs`, all involved
    proposition `req_typeclasses` (when `props_by_id` is given) are active in `ctx`, every
    non-empty `side_condition` is explicitly included in `premise_ids`, and the rule is non-vacuous."""
    return rule_admissibility_reason(rule, ctx, props_by_id=props_by_id) is None


def _make_native_step(rule: NativeRule) -> dict[str, Any]:
    """Emit a deterministic composition step consumable by `CertifyGraph.lean --proposals`."""
    return {
        "rule_id": rule.rule_id,
        "lean_decl": rule.lean_decl,
        "premise_ids": list(rule.premise_ids),
        "conclusion_id": rule.conclusion_id,
        "req_typeclasses": sorted(set(rule.req_typeclasses)),
    }


def _merge_step_chains(
    prem_chains: list[list[dict[str, Any]]],
    final_step: dict[str, Any],
) -> list[dict[str, Any]]:
    """Deterministically concatenate and deduplicate topological composition step chains."""
    seen: set[tuple[str, str, tuple[str, ...], str]] = set()
    merged: list[dict[str, Any]] = []
    for chain in prem_chains:
        for st in chain:
            key = (st["rule_id"], st["lean_decl"], tuple(st["premise_ids"]), st["conclusion_id"])
            if key not in seen:
                seen.add(key)
                merged.append(st)
    fkey = (
        final_step["rule_id"],
        final_step["lean_decl"],
        tuple(final_step["premise_ids"]),
        final_step["conclusion_id"],
    )
    if fkey not in seen:
        merged.append(final_step)
    return merged


def _chain_tier(steps: list[dict[str, Any]], rule_tier_by_id: dict[str, str], default_tier: str) -> str:
    tiers = {rule_tier_by_id.get(st["rule_id"], default_tier) for st in steps}
    if "tier2-substantive" in tiers:
        return "tier2-substantive"
    if "tier3-structural" in tiers:
        return "tier3-structural"
    return default_tier or "tier1-logical"


def native_horn_closure(
    rules: list[NativeRule] | tuple[NativeRule, ...],
    ctx: NativeContext,
    seed_prop_ids: list[str] | tuple[str, ...] | set[str] | frozenset[str],
    max_steps: int | None = None,
    props_by_id: dict[str, dict[str, Any]] | None = None,
) -> NativeClosureResult:
    """Non-vacuous guarded Horn closure computing exact `Cl_R(A)` and full provenance trace.

    Only rules passing `rule_admissible_in_context(rule, ctx, props_by_id)` are fired
    (strictly excluding vacuous `bot` rules and typeclass-violating rules). When `props_by_id`
    is provided, inadmissible seeds with missing `req_typeclasses` are never leaked into the
    closure. Each round snapshots known facts so shortest-depth derivations are discovered
    deterministically. Every derived proposition records its exact topological `steps` chain
    (`rule_id`, `lean_decl`, `premise_ids`, `conclusion_id`, `req_typeclasses`).
    """
    if props_by_id is not None:
        seeds = sorted({
            pid for pid in seed_prop_ids
            if pid not in props_by_id or prop_admissible_in_context(props_by_id[pid], ctx)
        })
    else:
        seeds = sorted(set(seed_prop_ids))
    known: set[str] = set(seeds)
    provenance: dict[str, dict[str, Any]] = {}

    admissible = sorted(
        (r for r in rules if rule_admissible_in_context(r, ctx, props_by_id=props_by_id)),
        key=lambda r: (r.rule_id, r.lean_decl, r.premise_ids, r.conclusion_id),
    )
    rule_tier_by_id = {r.rule_id: r.tier for r in admissible}

    steps_used = 0
    rounds_used = 0
    budget_exhausted = False

    while True:
        if max_steps is not None and steps_used >= max_steps and admissible:
            budget_exhausted = True
            break
        rounds_used += 1
        snapshot = frozenset(known)
        round_new: dict[str, tuple[NativeRule, list[dict[str, Any]]]] = {}

        for rule in admissible:
            if max_steps is not None and steps_used >= max_steps:
                budget_exhausted = True
                break
            steps_used += 1
            concl = rule.conclusion_id
            if concl in snapshot or concl in round_new:
                continue
            # Defense-in-depth: require BOTH premise_ids and all non-empty side_conditions in snapshot
            req_prems = set(rule.premise_ids) | set(_non_empty_side_conditions(rule))
            if req_prems <= snapshot:
                prem_chains = [provenance[p]["steps"] for p in rule.premise_ids if p in provenance]
                full_steps = _merge_step_chains(prem_chains, _make_native_step(rule))
                round_new[concl] = (rule, full_steps)

        if not round_new:
            break

        for concl in sorted(round_new.keys()):
            rule, full_steps = round_new[concl]
            known.add(concl)
            chain_tier = _chain_tier(full_steps, rule_tier_by_id, rule.tier)
            tc_set = {tc for st in full_steps for tc in st["req_typeclasses"]}
            if props_by_id is not None:
                for st in full_steps:
                    for pid in list(st["premise_ids"]) + [st["conclusion_id"]]:
                        if pid in props_by_id:
                            tc_set |= _prop_req_typeclasses(props_by_id[pid])
            all_tcs = sorted(tc_set)
            provenance[concl] = {
                "rule_id": rule.rule_id,
                "lean_decl": rule.lean_decl,
                "premise_ids": list(rule.premise_ids),
                "conclusion_id": concl,
                "req_typeclasses": all_tcs,
                "tier": chain_tier,
                "steps": full_steps,
                "used_rules": sorted({st["rule_id"] for st in full_steps}),
                "used_lean_decls": sorted({st["lean_decl"] for st in full_steps}),
            }

        if budget_exhausted:
            break

    closure_sorted = sorted(known)
    derived_sorted = sorted(known - set(seeds))
    return NativeClosureResult(
        context_id=ctx.id,
        seed_prop_ids=seeds,
        closure_prop_ids=closure_sorted,
        derived_prop_ids=derived_sorted,
        provenance=provenance,
        steps_used=steps_used,
        rounds_used=rounds_used,
        budget_exhausted=budget_exhausted,
    )


def native_backward_chain(
    rules: list[NativeRule] | tuple[NativeRule, ...],
    ctx: NativeContext,
    seed_prop_ids: list[str] | tuple[str, ...] | set[str] | frozenset[str],
    goal_id: str,
    max_steps: int = 256,
    max_depth: int = 8,
    props_by_id: dict[str, dict[str, Any]] | None = None,
) -> NativeChainResult:
    """Budgeted goal-directed backward chaining over strictly admissible native Lean rules."""
    if props_by_id is not None:
        if goal_id in props_by_id and not prop_admissible_in_context(props_by_id[goal_id], ctx):
            return NativeChainResult(
                found=False,
                steps=[],
                used_rules=[],
                used_lean_decls=[],
                req_typeclasses=[],
                tier="none",
                steps_used=0,
                budget_exhausted=False,
            )
        seed_set = frozenset(
            pid for pid in seed_prop_ids
            if pid not in props_by_id or prop_admissible_in_context(props_by_id[pid], ctx)
        )
    else:
        seed_set = frozenset(seed_prop_ids)
    admissible = sorted(
        (r for r in rules if rule_admissible_in_context(r, ctx, props_by_id=props_by_id)),
        key=lambda r: (r.rule_id, r.lean_decl, r.premise_ids, r.conclusion_id),
    )
    rule_tier_by_id = {r.rule_id: r.tier for r in admissible}
    by_concl: dict[str, list[NativeRule]] = {}
    for r in admissible:
        by_concl.setdefault(r.conclusion_id, []).append(r)

    steps_counter = [0]
    exhausted = [False]
    memo_ok: dict[str, list[dict[str, Any]]] = {}

    def prove(target: str, depth: int, visiting: frozenset[str]) -> list[dict[str, Any]] | None:
        if target in seed_set:
            return []
        if target in memo_ok:
            return memo_ok[target]
        if depth > max_depth or target in visiting:
            return None
        candidates = by_concl.get(target, [])
        if not candidates:
            return None
        next_visiting = visiting | {target}
        for rule in candidates:
            if steps_counter[0] >= max_steps:
                exhausted[0] = True
                return None
            steps_counter[0] += 1
            req_prems = list(rule.premise_ids)
            # Defense-in-depth: ensure no non-empty side condition is ever skipped
            for sc in _non_empty_side_conditions(rule):
                if sc not in req_prems:
                    req_prems.append(sc)
            prem_chains: list[list[dict[str, Any]]] = []
            ok = True
            for prem in req_prems:
                sub = prove(prem, depth + 1, next_visiting)
                if sub is None:
                    ok = False
                    break
                prem_chains.append(sub)
            if ok:
                chain = _merge_step_chains(prem_chains, _make_native_step(rule))
                memo_ok[target] = chain
                return chain
        return None

    chain = prove(goal_id, 0, frozenset())
    if chain is None:
        return NativeChainResult(
            found=False,
            steps=[],
            used_rules=[],
            used_lean_decls=[],
            req_typeclasses=[],
            tier="none",
            steps_used=steps_counter[0],
            budget_exhausted=exhausted[0],
        )
    tier = _chain_tier(chain, rule_tier_by_id, "tier1-logical") if chain else "tier1-logical"
    tc_set = {tc for st in chain for tc in st["req_typeclasses"]}
    if props_by_id is not None:
        for st in chain:
            for pid in list(st["premise_ids"]) + [st["conclusion_id"]]:
                if pid in props_by_id:
                    tc_set |= _prop_req_typeclasses(props_by_id[pid])
    return NativeChainResult(
        found=True,
        steps=chain,
        used_rules=sorted({st["rule_id"] for st in chain}),
        used_lean_decls=sorted({st["lean_decl"] for st in chain}),
        req_typeclasses=sorted(tc_set),
        tier=tier,
        steps_used=steps_counter[0],
        budget_exhausted=False,
    )


def propose_native_derivations(
    catalog: dict[str, Any],
    max_premise_size: int = 2,
    max_steps: int = 256,
    max_candidates_per_ctx: int | None = None,
    max_depth: int = 8,
) -> dict[str, Any]:
    """Generate deterministic untrusted Lean composition plans from a `SpecializeSig.lean` catalog.

    ZERO-PYTHON TCB:
      - Always sets `certified_by_lean = False` and `trusted = False`.
      - NEVER stamps `axioms` on any proposal or context entry.
      - Uses exact `sublists_len_le(ctx_prop_ids, max_premise_size)` over admissible native props.
      - Combines guarded forward Horn closure (`native_horn_closure`) with goal-directed
        backward chaining (`native_backward_chain`) fallback whenever forward budget is exhausted.
      - Computes subset-minimality proposals, weakest-class proposals, and Moore-closure classes.
    """
    calculus_id = "D_native_guarded_horn_v1"
    signature_id = str(catalog.get("signature_id", "sig_native_ml"))
    contexts = sorted(
        (native_context_from_dict(c) for c in catalog.get("contexts", [])),
        key=lambda c: c.id,
    )
    all_rules = [native_rule_from_dict(r) for r in catalog.get("rules", [])]
    propositions = sorted(catalog.get("propositions", []), key=lambda p: p["id"])
    props_by_id = {p["id"]: p for p in propositions}

    all_proposals: list[dict[str, Any]] = []
    all_unresolved: list[dict[str, Any]] = []
    context_reports: list[dict[str, Any]] = []

    for ctx in contexts:
        # Strict req_typeclasses isolation: native propositions with non-empty req_typeclasses
        # are NEVER admitted into contexts lacking any of those typeclasses.
        ctx_props = [p for p in propositions if prop_admissible_in_context(p, ctx)]
        ctx_prop_ids = [p["id"] for p in ctx_props]

        admissible_rules: list[NativeRule] = []
        blocked_rules: list[dict[str, Any]] = []
        for rule in sorted(all_rules, key=lambda r: (r.rule_id, r.lean_decl, r.premise_ids, r.conclusion_id)):
            reason = rule_admissibility_reason(rule, ctx, props_by_id=props_by_id)
            if reason is None:
                admissible_rules.append(rule)
            else:
                blocked_rules.append({
                    "rule_id": rule.rule_id,
                    "lean_decl": rule.lean_decl,
                    "reason": reason,
                    "req_typeclasses": sorted(set(rule.req_typeclasses)),
                    "side_conditions": list(rule.side_conditions),
                })

        if len(ctx_prop_ids) <= 40:
            prem_subsets = sublists_len_le(ctx_prop_ids, max_premise_size)
            closure_by_prem: dict[tuple[str, ...], NativeClosureResult] = {}
            for prem_list in prem_subsets:
                closure_by_prem[tuple(prem_list)] = native_horn_closure(
                    admissible_rules, ctx, prem_list, max_steps=max_steps, props_by_id=props_by_id
                )
        else:
            # Dowling-Gallier inverted-index Horn closure + exact rule-firing seed generation:
            # precomputes base closure Cl(empty) once and indexes positive-premise rules by premise prop.
            ctx_prop_set = set(ctx_prop_ids)
            rule_tier_by_id = {r.rule_id: r.tier for r in admissible_rules}
            adm_req_prems: list[frozenset[str]] = [
                frozenset(r.premise_ids) | frozenset(_non_empty_side_conditions(r))
                for r in admissible_rules
            ]
            zero_prem_idxs = [i for i, rp in enumerate(adm_req_prems) if not rp]
            rules_by_prem: dict[str, list[int]] = defaultdict(list)
            for i, rp in enumerate(adm_req_prems):
                for p in rp:
                    rules_by_prem[p].append(i)

            def fast_horn_closure(
                seed_list: list[str],
                base_known: set[str] | None = None,
                base_prov: dict[str, dict[str, Any]] | None = None,
            ) -> NativeClosureResult:
                seeds = sorted(set(seed_list))
                known: set[str] = set(seeds) if base_known is None else (set(base_known) | set(seeds))
                provenance: dict[str, dict[str, Any]] = {} if base_prov is None else dict(base_prov)
                candidate_idxs: set[int] = set(zero_prem_idxs) if base_known is None else set()
                for p in seeds:
                    if base_known is None or p not in base_known:
                        candidate_idxs.update(rules_by_prem.get(p, ()))
                steps_used = 0
                rounds_used = 0
                budget_exhausted = False
                while candidate_idxs:
                    if max_steps is not None and steps_used >= max_steps:
                        budget_exhausted = True
                        break
                    rounds_used += 1
                    snapshot = frozenset(known)
                    round_new: dict[str, tuple[NativeRule, list[dict[str, Any]]]] = {}
                    for ridx in sorted(candidate_idxs):
                        if max_steps is not None and steps_used >= max_steps:
                            budget_exhausted = True
                            break
                        steps_used += 1
                        rule = admissible_rules[ridx]
                        concl = rule.conclusion_id
                        if concl in snapshot or concl in round_new:
                            continue
                        if adm_req_prems[ridx] <= snapshot:
                            prem_chains = [provenance[p]["steps"] for p in rule.premise_ids if p in provenance]
                            full_steps = _merge_step_chains(prem_chains, _make_native_step(rule))
                            round_new[concl] = (rule, full_steps)
                    if not round_new:
                        break
                    next_cands: set[int] = set()
                    for concl in sorted(round_new.keys()):
                        rule, full_steps = round_new[concl]
                        known.add(concl)
                        next_cands.update(rules_by_prem.get(concl, ()))
                        chain_tier = _chain_tier(full_steps, rule_tier_by_id, rule.tier)
                        tc_set = {tc for st in full_steps for tc in st["req_typeclasses"]}
                        if props_by_id is not None:
                            for st in full_steps:
                                for pid in list(st["premise_ids"]) + [st["conclusion_id"]]:
                                    if pid in props_by_id:
                                        tc_set |= _prop_req_typeclasses(props_by_id[pid])
                        provenance[concl] = {
                            "rule_id": rule.rule_id,
                            "lean_decl": rule.lean_decl,
                            "premise_ids": list(rule.premise_ids),
                            "conclusion_id": concl,
                            "req_typeclasses": sorted(tc_set),
                            "tier": chain_tier,
                            "steps": full_steps,
                            "used_rules": sorted({st["rule_id"] for st in full_steps}),
                            "used_lean_decls": sorted({st["lean_decl"] for st in full_steps}),
                        }
                    candidate_idxs = next_cands
                    if budget_exhausted:
                        break
                return NativeClosureResult(
                    context_id=ctx.id,
                    seed_prop_ids=seeds,
                    closure_prop_ids=sorted(known),
                    derived_prop_ids=sorted(known - set(seeds)),
                    provenance=provenance,
                    steps_used=steps_used,
                    rounds_used=rounds_used,
                    budget_exhausted=budget_exhausted,
                )

            cl_empty = fast_horn_closure([])
            base_known = set(cl_empty.closure_prop_ids)
            base_prov = cl_empty.provenance

            seed_keys: set[tuple[str, ...]] = {()}
            single_firers: set[str] = set()
            co_prems: dict[str, set[str]] = defaultdict(set)
            for i, rp in enumerate(adm_req_prems):
                rprems = sorted(p for p in rp if p not in base_known)
                if all(p in ctx_prop_set for p in rprems) and rprems:
                    if len(rprems) <= max_premise_size:
                        seed_keys.add(tuple(rprems))
                        if len(rprems) == 1:
                            single_firers.add(rprems[0])
                    if len(rprems) == 2 and max_premise_size >= 2:
                        co_prems[rprems[0]].add(rprems[1])
                        co_prems[rprems[1]].add(rprems[0])
            if max_premise_size >= 2 and single_firers:
                for p1 in sorted(single_firers):
                    cl1 = fast_horn_closure([p1], base_known=base_known, base_prov=base_prov)
                    newly_derived = [q for q in cl1.closure_prop_ids if q not in base_known]
                    for q in newly_derived:
                        for p2 in co_prems.get(q, ()):
                            if p2 != p1 and p2 in ctx_prop_set:
                                seed_keys.add(tuple(sorted((p1, p2))))
            prem_subsets = [list(k) for k in sorted(seed_keys, key=lambda x: (len(x), x))]
            closure_by_prem = {
                tuple(pl): (cl_empty if not pl else fast_horn_closure(pl, base_known=base_known, base_prov=base_prov))
                for pl in prem_subsets
            }

        total_candidate_space = len(prem_subsets) * len(ctx_prop_ids)

        # Group Moore-closure equivalence classes for all bounded subsets
        classes_map: dict[str, dict[str, Any]] = {}
        for prem_list in prem_subsets:
            pkey = tuple(prem_list)
            cl_res = closure_by_prem[pkey]
            cls_id = native_closure_class_id(ctx.id, cl_res.closure_prop_ids)
            if cls_id not in classes_map:
                classes_map[cls_id] = {
                    "closure_class_id": cls_id,
                    "context_id": ctx.id,
                    "closure_prop_ids": cl_res.closure_prop_ids,
                    "representative_prop_ids": list(prem_list),
                    "member_premise_sets": [list(prem_list)],
                }
            else:
                entry = classes_map[cls_id]
                entry["member_premise_sets"].append(list(prem_list))
                rep = entry["representative_prop_ids"]
                if (len(prem_list), list(prem_list)) < (len(rep), rep):
                    entry["representative_prop_ids"] = list(prem_list)

        ctx_proposals: list[dict[str, Any]] = []
        ctx_unresolved: list[dict[str, Any]] = []
        investigated = 0
        uninvestigated = 0

        for prem_list in prem_subsets:
            pkey = tuple(prem_list)
            prem_set = set(prem_list)
            cl_res = closure_by_prem[pkey]
            cls_id = native_closure_class_id(ctx.id, cl_res.closure_prop_ids)
            aset_id = native_assumption_set_id(ctx.id, prem_list)

            if len(ctx_prop_ids) <= 40:
                target_cids = ctx_prop_ids
            else:
                empty_known = set(closure_by_prem[()].closure_prop_ids)
                target_cids = sorted(
                    k for k in cl_res.provenance.keys()
                    if (not prem_list) or (k not in empty_known)
                )
            for cid in target_cids:
                if cid in prem_set:
                    continue
                if max_candidates_per_ctx is not None and investigated >= max_candidates_per_ctx:
                    uninvestigated += 1
                    continue
                investigated += 1

                if cid in cl_res.provenance:
                    prov = cl_res.provenance[cid]
                    proposal = {
                        "proposal_id": _native_proposal_id(signature_id, ctx.id, prem_list, cid),
                        "signature_id": signature_id,
                        "context_id": ctx.id,
                        "assumption_set_id": aset_id,
                        "closure_class_id": cls_id,
                        "premise_ids": list(prem_list),
                        "conclusion_id": cid,
                        "status": "proved-candidate",
                        "tier": prov["tier"],
                        "proof_kind": "native-composed",
                        "certified_by_lean": False,
                        "req_typeclasses": list(prov["req_typeclasses"]),
                        "steps": list(prov["steps"]),
                        "used_rules": list(prov["used_rules"]),
                        "used_lean_decls": list(prov["used_lean_decls"]),
                        "search_budget": {
                            "calculus_id": calculus_id,
                            "max_premise_size": max_premise_size,
                            "max_steps": max_steps,
                            "steps_used": cl_res.steps_used,
                            "rounds_used": cl_res.rounds_used,
                            "budget_exhausted": False,
                        },
                    }
                    ctx_proposals.append(proposal)
                else:
                    # If forward closure hit its step cap, attempt focused backward chaining
                    total_steps_used = cl_res.steps_used
                    exhausted = cl_res.budget_exhausted
                    bw_res: NativeChainResult | None = None
                    if cl_res.budget_exhausted:
                        bw_res = native_backward_chain(
                            admissible_rules,
                            ctx,
                            prem_list,
                            cid,
                            max_steps=max_steps,
                            max_depth=max_depth,
                            props_by_id=props_by_id,
                        )
                        total_steps_used += bw_res.steps_used
                        exhausted = bw_res.budget_exhausted

                    if bw_res is not None and bw_res.found:
                        proposal = {
                            "proposal_id": _native_proposal_id(signature_id, ctx.id, prem_list, cid),
                            "signature_id": signature_id,
                            "context_id": ctx.id,
                            "assumption_set_id": aset_id,
                            "closure_class_id": cls_id,
                            "premise_ids": list(prem_list),
                            "conclusion_id": cid,
                            "status": "proved-candidate",
                            "tier": bw_res.tier,
                            "proof_kind": "native-composed",
                            "certified_by_lean": False,
                            "req_typeclasses": list(bw_res.req_typeclasses),
                            "steps": list(bw_res.steps),
                            "used_rules": list(bw_res.used_rules),
                            "used_lean_decls": list(bw_res.used_lean_decls),
                            "search_budget": {
                                "calculus_id": calculus_id,
                                "max_premise_size": max_premise_size,
                                "max_steps": max_steps,
                                "steps_used": total_steps_used,
                                "rounds_used": cl_res.rounds_used,
                                "budget_exhausted": False,
                            },
                        }
                        ctx_proposals.append(proposal)
                    else:
                        unresolved_entry = {
                            "proposal_id": _native_proposal_id(signature_id, ctx.id, prem_list, cid),
                            "signature_id": signature_id,
                            "context_id": ctx.id,
                            "assumption_set_id": aset_id,
                            "closure_class_id": cls_id,
                            "premise_ids": list(prem_list),
                            "conclusion_id": cid,
                            "status": "unresolved",
                            "tier": "none",
                            "certified_by_lean": False,
                            "currently_subset_minimal_candidate": False,
                            "currently_weakest_class_candidate": False,
                            "search_budget": {
                                "calculus_id": calculus_id,
                                "max_premise_size": max_premise_size,
                                "max_steps": max_steps,
                                "steps_used": total_steps_used,
                                "rounds_used": cl_res.rounds_used,
                                "budget_exhausted": exhausted,
                            },
                        }
                        ctx_unresolved.append(unresolved_entry)

        # Compute defeasible subset-minimality & weakest-class proposals for this context
        proved_keys = {
            (tuple(sorted(p["premise_ids"])), p["conclusion_id"])
            for p in ctx_proposals
        }
        class_sets = {
            cid: (frozenset(c["closure_prop_ids"]), frozenset(c["representative_prop_ids"]))
            for cid, c in classes_map.items()
        }
        for p in ctx_proposals:
            prems = list(p["premise_ids"])
            is_sub_min = True
            for r in range(len(prems)):
                for sub in itertools.combinations(prems, r):
                    if (tuple(sorted(sub)), p["conclusion_id"]) in proved_keys:
                        is_sub_min = False
                        break
                if not is_sub_min:
                    break
            p["currently_subset_minimal_candidate"] = is_sub_min

            my_cls_id = p["closure_class_id"]
            my_cl_set = class_sets[my_cls_id][0]
            concl_id = p["conclusion_id"]
            is_weakest = not any(
                other_cid != my_cls_id
                and concl_id not in other_rep
                and concl_id in other_cl
                and other_cl < my_cl_set
                for other_cid, (other_cl, other_rep) in class_sets.items()
            )
            p["currently_weakest_class_candidate"] = is_weakest

        ctx_proposals.sort(key=lambda p: (p["context_id"], p["premise_ids"], p["conclusion_id"]))
        ctx_unresolved.sort(key=lambda u: (u["context_id"], u["premise_ids"], u["conclusion_id"]))
        all_proposals.extend(ctx_proposals)
        all_unresolved.extend(ctx_unresolved)

        closure_classes_list = [classes_map[k] for k in sorted(classes_map.keys())]
        for cc in closure_classes_list:
            cc["member_premise_sets"].sort(key=lambda s: (len(s), s))

        context_reports.append({
            "context_id": ctx.id,
            "parent_ids": list(ctx.parent_ids),
            "active_structs": sorted(ctx.active_structs),
            "pool_size": len(ctx_prop_ids),
            "admissible_rule_count": len(admissible_rules),
            "blocked_rules": blocked_rules,
            "max_premise_size": max_premise_size,
            "total_candidate_space": total_candidate_space,
            "investigated_non_reflexive": investigated,
            "uninvestigated_non_reflexive": uninvestigated,
            "proved_candidates": len(ctx_proposals),
            "unresolved_candidates": len(ctx_unresolved),
            "closure_classes": closure_classes_list,
        })

    return {
        "schema_version": "1.0",
        "trusted": False,
        "certified_by_lean": False,
        "tool": "tools/generative/deduce.py",
        "mode": "native-lean-composition-plan",
        "signature_id": signature_id,
        "search_budget": {
            "calculus_id": calculus_id,
            "max_premise_size": max_premise_size,
            "max_steps": max_steps,
        },
        "proposals": all_proposals,
        "unresolved": all_unresolved,
        "contexts": context_reports,
    }


# ---------------------------------------------------------------------------
# Top-Down Frontier Compression, [L_R, U_R] Sharp Brackets & Multi-Premise DAG Recipes
# (100% outside the TCB: NEVER stamps certified_by_lean=True or axioms; 100% tag-invariant!)
# ---------------------------------------------------------------------------

OBSERVABLE_BY_TEMPLATE: dict[str, str] = {
    "risk_upper": "observable:risk",
    "risk_lower": "observable:risk",
    "minimax_lower": "observable:risk",
    "excess_risk": "observable:risk",
    "minimax_risk": "observable:risk",
    "gen_gap": "observable:gen_gap",
    "gen_gap_bound": "observable:gen_gap",
    "gen_gap_upper": "observable:gen_gap",
    "gen_gap_lower": "observable:gen_gap",
    "approx_error": "observable:approx_error",
    "approx_upper": "observable:approx_error",
    "approx_lower": "observable:approx_error",
    "opt_error": "observable:opt_error",
    "opt_upper": "observable:opt_error",
    "opt_lower": "observable:opt_error",
    "identifiable": "observable:identifiable",
    "non_identifiable": "observable:identifiable",
    "sample_complexity": "observable:sample_complexity",
    "sample_complexity_upper": "observable:sample_complexity",
    "sample_complexity_lower": "observable:sample_complexity",
    "stability_robustness": "observable:stability_robustness",
    "bridge_whitebox": "observable:bridge_testability",
    "bridge_blackbox": "observable:bridge_testability",
    "bridge_testable": "observable:bridge_testability",
    "bridge_untestable": "observable:bridge_testability",
    "bridge_near_transfer": "observable:bridge_near_transfer",
}

LOWER_BOUND_TEMPLATES: frozenset[str] = frozenset({
    "minimax_lower",
    "risk_lower",
    "gen_gap_lower",
    "approx_lower",
    "opt_lower",
    "sample_complexity_lower",
    "bridge_untestable",
    "non_identifiable",
})

OPEN_SEQUENT_STATUSES: frozenset[str] = frozenset({
    "unresolved",
    "uninvestigated",
    "counterexample-candidate",
    "proved-unwitnessed",
    "informal-target",
})

VACUOUS_SEQUENT_STATUSES: frozenset[str] = frozenset({
    "proved-vacuous",
    "proved-antecedent-vacuous",
})

_ASYMPTOTIC_RATE_RE = re.compile(r"(?:[ΘΩO]|Theta|Omega)\s*\(\s*([^()]+?)\s*\)")


def observable_head_of_sequent(
    seq: dict[str, Any],
    props_by_id: dict[str, dict[str, Any]],
) -> str:
    """Deterministic, 100% tag-independent mechanical Lean target observable head."""
    explicit = seq.get("observable_head")
    if isinstance(explicit, str) and explicit.strip():
        return explicit.strip()
    prop = props_by_id.get(seq.get("conclusion_id", ""), {})
    ast = prop.get("ast") or {}
    ast_obs = ast.get("observable_head")
    if isinstance(ast_obs, str) and ast_obs.strip():
        return ast_obs.strip()
    kind = ast.get("kind", "unknown")
    if kind == "native":
        tmpl = seq.get("claim_template") or ast.get("template") or ""
        if isinstance(tmpl, str) and tmpl.strip():
            t = tmpl.strip()
            return OBSERVABLE_BY_TEMPLATE.get(t, f"template:{t}")
        head = ast.get("head") or ""
        if isinstance(head, str) and head.strip():
            return f"native:{head.strip()}"
        return "native:unknown"
    if kind == "pred":
        return f"pred:{ast.get('pred_name', ast.get('pred_idx', '?'))}"
    if kind == "eq":
        return f"eq:{ast.get('ty', '?')}"
    if kind in ("all", "ex"):
        return f"{kind}:{ast.get('ty', '?')}"
    return str(kind)


def _normalize_props_map(
    propositions: list[dict[str, Any]] | dict[str, dict[str, Any]] | None,
) -> dict[str, dict[str, Any]]:
    if propositions is None:
        return {}
    if isinstance(propositions, dict):
        return propositions
    return {p["id"]: p for p in propositions if isinstance(p, dict) and "id" in p}


def _normalize_classes_map(
    assumption_classes: dict[str, dict[str, Any]] | list[dict[str, Any]],
) -> tuple[dict[str, dict[str, Any]], dict[str, str]]:
    """Normalize either a dict of closure classes or a list of assumption_sets/classes.

    Returns `(classes_by_id, aset_id_to_class_id)`.
    """
    classes: dict[str, dict[str, Any]] = {}
    aset_to_class: dict[str, str] = {}

    if isinstance(assumption_classes, dict):
        for cid, raw in assumption_classes.items():
            cls_id = str(raw.get("closure_class_id", cid))
            ctx_id = str(raw["context_id"])
            cl_ids = sorted(set(raw.get("closure_prop_ids", raw.get("prop_ids", []))))
            rep_ids = sorted(set(raw.get("representative_prop_ids", raw.get("prop_ids", cl_ids))))
            st = str(raw.get("consistency_status", "unknown"))
            classes[cls_id] = {
                "closure_class_id": cls_id,
                "context_id": ctx_id,
                "closure_prop_ids": cl_ids,
                "representative_prop_ids": rep_ids,
                "consistency_status": st,
            }
            for aid in raw.get("member_assumption_set_ids", []):
                aset_to_class[str(aid)] = cls_id
        return classes, aset_to_class

    for item in sorted(
        assumption_classes,
        key=lambda a: (str(a.get("context_id", "")), str(a.get("closure_class_id", a.get("id", ""))), str(a.get("id", ""))),
    ):
        cls_id = str(item.get("closure_class_id", item.get("id", "")))
        ctx_id = str(item["context_id"])
        cl_ids = sorted(set(item.get("closure_prop_ids", item.get("prop_ids", []))))
        rep_ids = sorted(set(item.get("representative_prop_ids", item.get("prop_ids", cl_ids))))
        st = str(item.get("consistency_status", "unknown"))
        if "id" in item:
            aset_to_class[str(item["id"])] = cls_id
        for aid in item.get("member_assumption_set_ids", []):
            aset_to_class[str(aid)] = cls_id
        if cls_id not in classes:
            classes[cls_id] = {
                "closure_class_id": cls_id,
                "context_id": ctx_id,
                "closure_prop_ids": cl_ids,
                "representative_prop_ids": rep_ids,
                "consistency_status": st,
            }
        else:
            prev = classes[cls_id]
            prev["closure_prop_ids"] = sorted(set(prev["closure_prop_ids"]) | set(cl_ids))
            if (len(rep_ids), rep_ids) < (len(prev["representative_prop_ids"]), prev["representative_prop_ids"]):
                prev["representative_prop_ids"] = rep_ids
            cur_st = prev["consistency_status"]
            if {cur_st, st} == {"witnessed", "refuted-inconsistent"}:
                raise ValueError(
                    f"CONTRADICTION: closure class {cls_id} has both witnessed and refuted-inconsistent members"
                )
            if cur_st == "unknown" and st in ("witnessed", "refuted-inconsistent"):
                prev["consistency_status"] = st
    return classes, aset_to_class


def _resolve_seq_class_id(seq: dict[str, Any], aset_to_class: dict[str, str]) -> str:
    cid = seq.get("closure_class_id")
    if isinstance(cid, str) and cid:
        return cid
    return aset_to_class.get(str(seq.get("assumption_set_id", "")), "")


def compute_frontiers(
    assumption_classes: dict[str, dict[str, Any]] | list[dict[str, Any]],
    sequents: list[dict[str, Any]],
    propositions: list[dict[str, Any]] | dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Top-Down Frontier Compression over the Moore-closure lattice (`SPEC.md §5.1`).

    For each `(context_id, conclusion_id)` present in `sequents`:
      - `true_ceiling`: minimal (weakest, inclusion-minimal `Cl(R)`) consistent assumption
        classes where a `proved-nonvacuous` theorem holds. Every stronger consistent class
        below (`Cl(U) ⊂neq Cl(V)`) inherits it automatically in `inherited_true`.
      - `false_floor`: maximal (strongest, inclusion-maximal `Cl(R)`) assumption classes
        where a `disproved` countermodel holds. Every weaker consistent class above
        (`Cl(U) ⊂neq Cl(V)`) is refuted automatically in `inherited_false`.
      - `open_frontier`: the exact remaining consistent boundary classes outside both
        `true_ceiling ∪ inherited_true` and `false_floor ∪ inherited_false` that either
        carry an explicit open/unresolved/uninvestigated sequent or lie on the lattice
        boundary adjacent to `true_ceiling` / `false_floor`.
      - Vacuous sequents (`proved-vacuous`, `proved-antecedent-vacuous`) NEVER enter
        `true_ceiling` or `inherited_true`; they are surfaced cleanly under `vacuous_classes`.

    ZERO-PYTHON TCB: always emits `certified_by_lean = False` and never stamps `axioms`.
    """
    classes_by_id, aset_to_class = _normalize_classes_map(assumption_classes)
    props_by_id = _normalize_props_map(propositions)

    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: (c["context_id"], c["closure_class_id"])):
        classes_by_ctx[cls["context_id"]].append(cls)

    seqs_by_target: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for seq in sorted(sequents, key=lambda s: s["id"]):
        seqs_by_target[(seq["context_id"], seq["conclusion_id"])].append(seq)

    frontiers: list[dict[str, Any]] = []
    for (ctx_id, concl_id) in sorted(seqs_by_target.keys()):
        target_seqs = seqs_by_target[(ctx_id, concl_id)]
        ctx_classes = classes_by_ctx.get(ctx_id, [])
        cl_sets: dict[str, frozenset[str]] = {
            c["closure_class_id"]: frozenset(c["closure_prop_ids"])
            for c in ctx_classes
        }
        consistent: dict[str, bool] = {
            c["closure_class_id"]: c.get("consistency_status", "unknown") != "refuted-inconsistent"
            for c in ctx_classes
        }

        proved_nonvac_by_cls: dict[str, list[str]] = defaultdict(list)
        disproved_by_cls: dict[str, list[str]] = defaultdict(list)
        open_explicit_by_cls: dict[str, list[str]] = defaultdict(list)
        vacuous_by_cls: dict[str, list[str]] = defaultdict(list)
        inconsistent_classes: set[str] = set(
            cid for cid, ok in consistent.items() if not ok
        )

        for seq in target_seqs:
            cid = _resolve_seq_class_id(seq, aset_to_class)
            if not cid or cid not in cl_sets:
                continue
            st = seq["status"]
            sid = seq["id"]
            if st == "proved-nonvacuous":
                if consistent.get(cid, True):
                    proved_nonvac_by_cls[cid].append(sid)
                else:
                    inconsistent_classes.add(cid)
            elif st == "disproved":
                disproved_by_cls[cid].append(sid)
            elif st in VACUOUS_SEQUENT_STATUSES:
                vacuous_by_cls[cid].append(sid)
            elif st in OPEN_SEQUENT_STATUSES:
                if consistent.get(cid, True):
                    open_explicit_by_cls[cid].append(sid)

        # True ceiling: inclusion-minimal (weakest) classes in proved_nonvac_by_cls
        t_ids = sorted(proved_nonvac_by_cls.keys())
        true_ceiling = [
            u for u in t_ids
            if not any(cl_sets[w] < cl_sets[u] for w in t_ids)
        ]
        inherited_true: list[dict[str, Any]] = []
        for c in ctx_classes:
            vid = c["closure_class_id"]
            if not consistent.get(vid, True) or vid in true_ceiling:
                continue
            covering = [u for u in true_ceiling if cl_sets[u] < cl_sets[vid]]
            if covering:
                inherited_true.append({
                    "closure_class_id": vid,
                    "covered_by_ceiling_ids": sorted(covering),
                    "redundant_sequent_ids": sorted(proved_nonvac_by_cls.get(vid, [])),
                })
        t_covered = set(true_ceiling) | {x["closure_class_id"] for x in inherited_true}

        # False floor: inclusion-maximal (strongest) classes in disproved_by_cls
        f_ids = sorted(disproved_by_cls.keys())
        false_floor = [
            u for u in f_ids
            if not any(cl_sets[u] < cl_sets[w] for w in f_ids)
        ]
        inherited_false: list[dict[str, Any]] = []
        for c in ctx_classes:
            uid = c["closure_class_id"]
            if not consistent.get(uid, True) or uid in false_floor:
                continue
            refuting = [v for v in false_floor if cl_sets[uid] < cl_sets[v]]
            if refuting:
                inherited_false.append({
                    "closure_class_id": uid,
                    "refuted_by_floor_ids": sorted(refuting),
                    "redundant_sequent_ids": sorted(disproved_by_cls.get(uid, [])),
                })
        f_covered = set(false_floor) | {x["closure_class_id"] for x in inherited_false}

        # Open frontier: remaining consistent classes on the unsolved boundary
        # (excluding classes where `concl_id` is already trivially in `Cl(W)`)
        open_frontier: list[str] = []
        open_frontier_details: list[dict[str, Any]] = []
        for c in ctx_classes:
            wid = c["closure_class_id"]
            if not consistent.get(wid, True) or wid in t_covered or wid in f_covered:
                continue
            if concl_id in cl_sets[wid]:
                continue
            has_explicit = wid in open_explicit_by_cls
            below_floor = any(cl_sets[u] < cl_sets[wid] for u in false_floor)
            above_ceiling = any(cl_sets[wid] < cl_sets[v] for v in true_ceiling)
            between = below_floor and above_ceiling
            if has_explicit or between or above_ceiling or below_floor:
                reasons: list[str] = []
                if between:
                    reasons.append("between-floor-and-ceiling")
                else:
                    if above_ceiling:
                        reasons.append("weaker-than-ceiling")
                    if below_floor:
                        reasons.append("stronger-than-floor")
                if has_explicit:
                    reasons.append("explicit-open-sequent")
                open_frontier.append(wid)
                open_frontier_details.append({
                    "closure_class_id": wid,
                    "reasons": reasons,
                    "sequent_ids": sorted(open_explicit_by_cls.get(wid, [])),
                })

        obs_head = observable_head_of_sequent(target_seqs[0], props_by_id)
        frontiers.append({
            "context_id": ctx_id,
            "conclusion_id": concl_id,
            "conclusion_pretty": props_by_id.get(concl_id, {}).get("pretty", concl_id),
            "observable_head": obs_head,
            "true_ceiling": true_ceiling,
            "true_ceiling_sequents": {cid: sorted(proved_nonvac_by_cls[cid]) for cid in true_ceiling},
            "inherited_true": inherited_true,
            "false_floor": false_floor,
            "false_floor_sequents": {cid: sorted(disproved_by_cls[cid]) for cid in false_floor},
            "inherited_false": inherited_false,
            "open_frontier": sorted(open_frontier),
            "open_frontier_details": open_frontier_details,
            "vacuous_classes": sorted(vacuous_by_cls.keys()),
            "vacuous_sequents": {cid: sorted(vacuous_by_cls[cid]) for cid in sorted(vacuous_by_cls.keys())},
            "inconsistent_classes": sorted(inconsistent_classes),
            "certified_by_lean": False,
        })

    return frontiers


def _normalize_rate_order(raw: str | None) -> str | None:
    if not raw or not isinstance(raw, str):
        return None
    cleaned = " ".join(raw.strip().split())
    return cleaned if cleaned else None


def _extract_rate_info(seq: dict[str, Any], prop: dict[str, Any]) -> tuple[str, str | None, list[str]]:
    """Deterministically extract `(rate_expr, canonical_rate_order, tight_with_ids)` without reading tags."""
    rate_expr = str(seq.get("rate_expr") or prop.get("pretty") or seq["id"])
    rate_order = _normalize_rate_order(seq.get("rate_order"))
    if rate_order is None:
        m = _ASYMPTOTIC_RATE_RE.search(rate_expr)
        if m:
            rate_order = _normalize_rate_order(m.group(1))
    tight_with_raw = seq.get("tight_with") or []
    tight_with = sorted(str(x) for x in tight_with_raw if isinstance(x, str) and x.strip())
    return rate_expr, rate_order, tight_with


def _classify_sequent_bound(seq: dict[str, Any], prop: dict[str, Any]) -> tuple[str, str]:
    """Return `(direction, bound_kind)` where `direction ∈ {'upper', 'lower', 'both', 'open', 'ignore'}`."""
    st = seq["status"]
    if st in VACUOUS_SEQUENT_STATUSES:
        return "ignore", "vacuous"
    if st == "disproved":
        return "lower", "countermodel"
    if st in OPEN_SEQUENT_STATUSES:
        return "open", st
    if st != "proved-nonvacuous":
        return "ignore", st

    explicit_dir = seq.get("bound_direction")
    if explicit_dir in ("upper", "lower", "both", "exact"):
        if explicit_dir in ("both", "exact"):
            return "both", "proved-exact-rate"
        return explicit_dir, f"proved-{explicit_dir}-bound"

    ast = prop.get("ast") or {}
    tmpl = str(seq.get("claim_template") or ast.get("template") or "").strip()
    if tmpl in LOWER_BOUND_TEMPLATES:
        return "lower", "proved-lower-bound"
    return "upper", "proved-upper-bound"


def _find_sealed_rate(
    upper_bounds: list[dict[str, Any]],
    lower_bounds: list[dict[str, Any]],
) -> str | None:
    """Conservatively certify whether an upper and lower bound match cleanly into a sealed bracket."""
    if not upper_bounds or not lower_bounds:
        return None
    for u in upper_bounds:
        u_id = u["sequent_id"]
        u_tight = set(u.get("tight_with", []))
        for lo in lower_bounds:
            l_id = lo["sequent_id"]
            l_tight = set(lo.get("tight_with", []))
            if u_id == l_id or l_id in u_tight or u_id in l_tight:
                order = u.get("rate_order") or lo.get("rate_order")
                return f"Θ({order})" if order else str(u.get("rate_expr") or "tight")
            u_ord = u.get("rate_order")
            l_ord = lo.get("rate_order")
            if (
                u_ord
                and l_ord
                and u_ord == l_ord
                and (lo.get("bound_kind") != "countermodel" or lo.get("explicit_rate_order"))
            ):
                return f"Θ({u_ord})"
    return None


def compute_sharp_brackets(
    assumption_classes: dict[str, dict[str, Any]] | list[dict[str, Any]],
    sequents: list[dict[str, Any]],
    propositions: list[dict[str, Any]] | dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Aggregate `[L_R, U_R]` Quantitative Sharp Brackets with monotonic lattice propagation.

    Pairs proved upper-bound sequents (`upper_bounds`) and lower-bound / countermodel sequents
    (`lower_bounds`) per `(context_id, closure_class_id, observable_head)`:
      - **Upper bounds propagate DOWNWARD** along the Moore-closure preorder (`Cl(U) ⊂neq Cl(V)`
        implies `U`'s upper bounds hold on every stronger consistent class `V`).
      - **Lower bounds propagate UPWARD** along the Moore-closure preorder (`Cl(U) ⊂neq Cl(V)`
        implies `V`'s lower bounds / countermodels hold on every weaker consistent class `U`).
      - Classifies each bracket as `sealed`, `open-gap`, `upper-only`, `lower-only`, or `open`.

    ZERO-PYTHON TCB: always emits `certified_by_lean = False` and never stamps `axioms`.
    """
    classes_by_id, aset_to_class = _normalize_classes_map(assumption_classes)
    props_by_id = _normalize_props_map(propositions)

    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: (c["context_id"], c["closure_class_id"])):
        classes_by_ctx[cls["context_id"]].append(cls)

    seqs_by_ctx_obs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for seq in sorted(sequents, key=lambda s: s["id"]):
        if seq["status"] in VACUOUS_SEQUENT_STATUSES:
            continue
        obs = observable_head_of_sequent(seq, props_by_id)
        seqs_by_ctx_obs[(seq["context_id"], obs)].append(seq)

    brackets: list[dict[str, Any]] = []
    for (ctx_id, obs_head) in sorted(seqs_by_ctx_obs.keys()):
        obs_seqs = seqs_by_ctx_obs[(ctx_id, obs_head)]
        ctx_classes = classes_by_ctx.get(ctx_id, [])
        consistent_classes = [
            c for c in ctx_classes
            if c.get("consistency_status", "unknown") != "refuted-inconsistent"
        ]
        cl_sets = {
            c["closure_class_id"]: frozenset(c["closure_prop_ids"])
            for c in consistent_classes
        }

        direct_upper: dict[str, list[dict[str, Any]]] = defaultdict(list)
        direct_lower: dict[str, list[dict[str, Any]]] = defaultdict(list)
        direct_open: dict[str, list[dict[str, Any]]] = defaultdict(list)

        for seq in obs_seqs:
            cid = _resolve_seq_class_id(seq, aset_to_class)
            if not cid or cid not in cl_sets:
                continue
            prop = props_by_id.get(seq["conclusion_id"], {})
            direction, bkind = _classify_sequent_bound(seq, prop)
            if direction == "ignore":
                continue
            rate_expr, rate_order, tight_with = _extract_rate_info(seq, prop)
            base_entry = {
                "sequent_id": seq["id"],
                "conclusion_id": seq["conclusion_id"],
                "bound_kind": bkind,
                "rate_expr": rate_expr,
                "rate_order": rate_order,
                "explicit_rate_order": bool(_normalize_rate_order(seq.get("rate_order"))),
                "tight_with": tight_with,
                "source_class_id": cid,
                "inherited": False,
            }
            if direction == "upper":
                direct_upper[cid].append(base_entry)
            elif direction == "lower":
                direct_lower[cid].append(base_entry)
            elif direction == "both":
                direct_upper[cid].append(dict(base_entry))
                direct_lower[cid].append(dict(base_entry))
            elif direction == "open":
                direct_open[cid].append({
                    "sequent_id": seq["id"],
                    "conclusion_id": seq["conclusion_id"],
                    "status": seq["status"],
                    "label": rate_expr,
                })

        for c in consistent_classes:
            cid = c["closure_class_id"]
            c_set = cl_sets[cid]

            # Upper bounds: direct + inherited downward from strictly weaker consistent classes (Cl(u) < Cl(cid))
            upper_by_seq: dict[str, dict[str, Any]] = {}
            for entry in direct_upper.get(cid, []):
                upper_by_seq[entry["sequent_id"]] = dict(entry)
            for u in consistent_classes:
                uid = u["closure_class_id"]
                if uid != cid and cl_sets[uid] < c_set:
                    for entry in direct_upper.get(uid, []):
                        sid = entry["sequent_id"]
                        if sid not in upper_by_seq:
                            inherited_entry = dict(entry)
                            inherited_entry["inherited"] = True
                            inherited_entry["source_class_id"] = uid
                            upper_by_seq[sid] = inherited_entry

            # Lower bounds: direct + inherited upward from strictly stronger consistent classes (Cl(cid) < Cl(v))
            lower_by_seq: dict[str, dict[str, Any]] = {}
            for entry in direct_lower.get(cid, []):
                lower_by_seq[entry["sequent_id"]] = dict(entry)
            for v in consistent_classes:
                vid = v["closure_class_id"]
                if vid != cid and c_set < cl_sets[vid]:
                    for entry in direct_lower.get(vid, []):
                        sid = entry["sequent_id"]
                        if sid not in lower_by_seq:
                            inherited_entry = dict(entry)
                            inherited_entry["inherited"] = True
                            inherited_entry["source_class_id"] = vid
                            lower_by_seq[sid] = inherited_entry

            open_list = sorted(direct_open.get(cid, []), key=lambda x: x["sequent_id"])
            if not upper_by_seq and not lower_by_seq and not open_list:
                continue

            upper_list = sorted(
                upper_by_seq.values(),
                key=lambda x: (x["inherited"], x["sequent_id"], x["source_class_id"]),
            )
            lower_list = sorted(
                lower_by_seq.values(),
                key=lambda x: (x["inherited"], x["sequent_id"], x["source_class_id"]),
            )

            sealed_rate: str | None = None
            if upper_list and lower_list:
                sealed_rate = _find_sealed_rate(upper_list, lower_list)
                b_status = "sealed" if sealed_rate is not None else "open-gap"
            elif upper_list:
                b_status = "upper-only"
            elif lower_list:
                b_status = "lower-only"
            else:
                b_status = "open"

            brackets.append({
                "context_id": ctx_id,
                "closure_class_id": cid,
                "observable_head": obs_head,
                "bracket_status": b_status,
                "sealed_rate": sealed_rate,
                "upper_bounds": upper_list,
                "lower_bounds": lower_list,
                "open_sequents": open_list,
                "certified_by_lean": False,
            })

    brackets.sort(key=lambda b: (b["context_id"], b["observable_head"], b["closure_class_id"]))
    return brackets


def compute_frontier_grid(
    assumption_classes: dict[str, dict[str, Any]] | list[dict[str, Any]],
    frontiers: list[dict[str, Any]],
    sequents: list[dict[str, Any]],
    propositions: list[dict[str, Any]] | dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Aggregate exact per-`conclusion_id` frontiers into multi-polarity `(Region × Claim Template)` cells.

    Handles distinct propositions `P₁ ≠ P₂` within the same Claim Template honestly via
    `cell_status ∈ {covered-proved, inherited-proved, covered-disproved, inherited-disproved,
    covered-mixed, open-frontier}` without conflating distinct claims into false contradictions.

    ZERO-PYTHON TCB: always emits `certified_by_lean = False` and never stamps `axioms`.
    """
    classes_by_id, _ = _normalize_classes_map(assumption_classes)
    props_by_id = _normalize_props_map(propositions)

    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: (c["context_id"], c["closure_class_id"])):
        if cls.get("consistency_status", "unknown") != "refuted-inconsistent":
            classes_by_ctx[cls["context_id"]].append(cls)

    seq_template_by_target: dict[tuple[str, str], str] = {}
    for s in sorted(sequents, key=lambda x: x["id"]):
        tmpl = s.get("claim_template")
        if isinstance(tmpl, str) and tmpl.strip():
            seq_template_by_target.setdefault((s["context_id"], s["conclusion_id"]), tmpl.strip())

    frontiers_by_ctx_tmpl: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for f in frontiers:
        ctx_id = str(f["context_id"])
        concl_id = str(f.get("conclusion_id") or "")
        prop = props_by_id.get(concl_id, {})
        ast_tmpl = (prop.get("ast") or {}).get("template")
        tmpl = str(
            f.get("claim_template")
            or seq_template_by_target.get((ctx_id, concl_id))
            or (ast_tmpl if isinstance(ast_tmpl, str) and ast_tmpl.strip() else "")
            or f.get("observable_head")
            or "unspecified"
        )
        frontiers_by_ctx_tmpl[(ctx_id, tmpl)].append(f)

    grid: list[dict[str, Any]] = []
    for (ctx_id, tmpl) in sorted(frontiers_by_ctx_tmpl.keys()):
        f_list = frontiers_by_ctx_tmpl[(ctx_id, tmpl)]
        obs_head = str(
            OBSERVABLE_BY_TEMPLATE.get(tmpl)
            or (f_list[0].get("observable_head") if f_list else f"template:{tmpl}")
        )
        for cls in classes_by_ctx.get(ctx_id, []):
            cid = cls["closure_class_id"]
            proved: set[str] = set()
            inh_true: set[str] = set()
            disproved: set[str] = set()
            inh_false: set[str] = set()
            open_conjs: set[str] = set()
            open_prov: set[str] = set()

            for f in f_list:
                concl_id = str(f.get("conclusion_id") or "")
                if not concl_id:
                    continue
                if cid in f.get("true_ceiling", []):
                    proved.add(concl_id)
                elif any(
                    isinstance(x, dict) and x.get("closure_class_id") == cid
                    for x in f.get("inherited_true", [])
                ):
                    inh_true.add(concl_id)

                if cid in f.get("false_floor", []):
                    disproved.add(concl_id)
                elif any(
                    isinstance(x, dict) and x.get("closure_class_id") == cid
                    for x in f.get("inherited_false", [])
                ):
                    inh_false.add(concl_id)

                if cid in f.get("open_frontier", []):
                    open_conjs.add(concl_id)
                    for det in f.get("open_frontier_details", []):
                        if isinstance(det, dict) and det.get("closure_class_id") == cid:
                            for r in det.get("reasons", []):
                                if isinstance(r, str) and r.strip():
                                    open_prov.add(r.strip())

            inh_true -= proved
            inh_false -= disproved
            has_pos = bool(proved or inh_true)
            has_neg = bool(disproved or inh_false)
            if has_pos and has_neg:
                cell_status = "covered-mixed"
            elif proved:
                cell_status = "covered-proved"
            elif inh_true:
                cell_status = "inherited-proved"
            elif disproved:
                cell_status = "covered-disproved"
            elif inh_false:
                cell_status = "inherited-disproved"
            else:
                cell_status = "open-frontier"
                if not open_prov:
                    open_prov.add("unexplored-admissible")

            grid.append({
                "context_id": ctx_id,
                "closure_class_id": cid,
                "claim_template": tmpl,
                "observable_head": obs_head,
                "cell_status": cell_status,
                "proved_conclusions": sorted(proved),
                "inherited_true_conclusions": sorted(inh_true),
                "disproved_conclusions": sorted(disproved),
                "inherited_false_conclusions": sorted(inh_false),
                "open_conjectures": sorted(open_conjs),
                "open_provenance": sorted(open_prov),
                "certified_by_lean": False,
            })

    grid.sort(key=lambda c: (c["context_id"], c["claim_template"], c["closure_class_id"]))
    return grid


def compute_missing_minimality_queue(
    sequents: list[dict[str, Any]],
    propositions: list[dict[str, Any]] | dict[str, dict[str, Any]] | None = None,
    assumption_sets: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Compute untrusted missing-minimality work queue sorted strictly closest-to-sealed first.

    For every `proved-nonvacuous` `tier2-substantive` sequent with `|premise_ids| >= 1` and
    every premise `a`, if dropping `a` is neither proved-redundant nor formally `disproved`,
    queues the missing drop-one countermodel target.
    """
    props_by_id = _normalize_props_map(propositions)
    proved_prems_by_target: dict[tuple[str, str], list[frozenset[str]]] = defaultdict(list)
    disproved_keys: set[tuple[str, tuple[str, ...], str]] = set()
    consistent_classes_by_ctx: dict[str, list[tuple[frozenset[str], frozenset[str]]]] = defaultdict(list)

    for a in assumption_sets or []:
        if isinstance(a, dict) and a.get("consistency_status") != "refuted-inconsistent":
            consistent_classes_by_ctx[str(a["context_id"])].append((
                frozenset(a.get("prop_ids", [])),
                frozenset(a.get("closure_prop_ids", a.get("prop_ids", []))),
            ))

    for s in sequents:
        st = s.get("status")
        ctx_id = str(s["context_id"])
        concl_id = str(s["conclusion_id"])
        prems = sorted(set(s.get("premise_ids", [])))
        if st in ("proved-nonvacuous", "proved-unwitnessed"):
            proved_prems_by_target[(ctx_id, concl_id)].append(frozenset(prems))
        elif st == "disproved":
            disproved_keys.add((ctx_id, tuple(prems), concl_id))

    queue: list[dict[str, Any]] = []
    for s in sorted(sequents, key=lambda x: x["id"]):
        if s.get("status") != "proved-nonvacuous" or s.get("tier") != "tier2-substantive":
            continue
        prems = sorted(set(s.get("premise_ids", [])))
        if not prems:
            continue
        ctx_id = str(s["context_id"])
        concl_id = str(s["conclusion_id"])
        proved_sets = proved_prems_by_target.get((ctx_id, concl_id), [])
        cls_pairs = consistent_classes_by_ctx.get(ctx_id, [])
        missing: list[tuple[str, list[str]]] = []
        for a in prems:
            kept = [p for p in prems if p != a]
            kept_t = tuple(kept)
            kept_fs = frozenset(kept)
            is_redundant = any(ps <= kept_fs for ps in proved_sets) or any(
                rep <= kept_fs and concl_id in cl for rep, cl in cls_pairs
            )
            is_disproved = (ctx_id, kept_t, concl_id) in disproved_keys
            if not is_redundant and not is_disproved:
                missing.append((a, kept))
        if not missing:
            continue
        rem = len(missing)
        lean_decl = str((s.get("proof") or {}).get("lean_decl") or "")
        for dropped_id, kept_list in missing:
            queue.append({
                "sequent_id": s["id"],
                "lean_decl": lean_decl,
                "context_id": ctx_id,
                "dropped_premise_id": dropped_id,
                "dropped_premise_pretty": str(props_by_id.get(dropped_id, {}).get("pretty", dropped_id)),
                "kept_premise_ids": kept_list,
                "conclusion_id": concl_id,
                "remaining_to_seal_minimality": rem,
            })

    queue.sort(
        key=lambda item: (
            item["remaining_to_seal_minimality"],
            item["context_id"],
            item["sequent_id"],
            item["dropped_premise_id"],
        )
    )
    return queue


def compute_missing_witness_queue(sequents: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Compute untrusted Tier-A witness upgrade queue for all `proved-unwitnessed` sequents."""
    queue: list[dict[str, Any]] = []
    for s in sorted(sequents, key=lambda x: (str(x["context_id"]), str(x["id"]))):
        if s.get("status") != "proved-unwitnessed":
            continue
        proof = s.get("proof") or {}
        queue.append({
            "sequent_id": s["id"],
            "lean_decl": str(proof.get("lean_decl") or ""),
            "context_id": str(s["context_id"]),
            "unmet_carriers": sorted(str(x) for x in (s.get("unmet_carriers") or [])),
            "unmet_domain_preds": sorted(str(x) for x in (s.get("unmet_domain_preds") or [])),
            "unmet_nat_bounds": sorted(str(x) for x in (s.get("unmet_nat_bounds") or [])),
            "witness_hint": s.get("witness_hint") if "witness_hint" in s else proof.get("witness_hint"),
        })
    return queue


def _build_dag_recipe_from_steps(
    ctx_id: str,
    seed_set: frozenset[str],
    conclusion_id: str,
    raw_steps: list[dict[str, Any]],
    rules_by_id: dict[str, NativeRule],
    props_by_id: dict[str, dict[str, Any]] | None,
    search_budget: dict[str, Any],
) -> dict[str, Any]:
    """Build a deduplicated, topologically indexed multi-premise DAG recipe object."""
    # Prune steps strictly to the backward-reachable cone of `conclusion_id`
    producer_by_prop: dict[str, dict[str, Any]] = {}
    for st in raw_steps:
        if st["conclusion_id"] not in producer_by_prop:
            producer_by_prop[st["conclusion_id"]] = st

    ordered_concls: list[str] = []
    visited: set[str] = set()

    def dfs(pid: str) -> None:
        if pid in visited or pid in seed_set:
            return
        st = producer_by_prop.get(pid)
        if st is None:
            return
        visited.add(pid)
        rule = rules_by_id.get(st["rule_id"])
        prems = list(st["premise_ids"])
        if rule is not None:
            for sc in _non_empty_side_conditions(rule):
                if sc not in prems:
                    prems.append(sc)
        for p in prems:
            dfs(p)
        ordered_concls.append(pid)

    dfs(conclusion_id)

    concl_to_step_idx: dict[str, int] = {}
    dag_steps: list[dict[str, Any]] = []
    dag_edges: list[dict[str, Any]] = []
    input_seeds_used: set[str] = set()
    derived_consumer_count: dict[str, int] = defaultdict(int)
    all_tcs: set[str] = set()
    all_side_conds: set[str] = set()
    is_conditional = False
    tiers_seen: set[str] = set()

    for idx, cid in enumerate(ordered_concls):
        st = producer_by_prop[cid]
        rule = rules_by_id.get(st["rule_id"])
        rule_scs = _non_empty_side_conditions(rule) if rule is not None else []
        rule_sc_set = set(rule_scs)
        if rule is not None:
            if rule.is_conditional or rule_sc_set:
                is_conditional = True
            tiers_seen.add(rule.tier)
        all_side_conds |= rule_sc_set

        step_tcs = set(st.get("req_typeclasses", []))
        if props_by_id is not None:
            for pid in list(st["premise_ids"]) + [cid]:
                if pid in props_by_id:
                    step_tcs |= _prop_req_typeclasses(props_by_id[pid])
        all_tcs |= step_tcs

        dep_steps: list[int] = []
        for pid in st["premise_ids"]:
            if pid in concl_to_step_idx:
                src_idx = concl_to_step_idx[pid]
                dep_steps.append(src_idx)
                derived_consumer_count[pid] += 1
                dag_edges.append({
                    "from_kind": "step",
                    "from_id": src_idx,
                    "to_step_idx": idx,
                    "prop_id": pid,
                    "is_side_condition": pid in rule_sc_set,
                })
            else:
                input_seeds_used.add(pid)
                dag_edges.append({
                    "from_kind": "seed",
                    "from_id": pid,
                    "to_step_idx": idx,
                    "prop_id": pid,
                    "is_side_condition": pid in rule_sc_set,
                })

        concl_to_step_idx[cid] = idx
        dag_steps.append({
            "step_idx": idx,
            "rule_id": st["rule_id"],
            "lean_decl": st["lean_decl"],
            "premise_ids": list(st["premise_ids"]),
            "side_conditions": sorted(rule_sc_set),
            "conclusion_id": cid,
            "req_typeclasses": sorted(step_tcs),
            "depends_on_steps": sorted(set(dep_steps)),
        })

    shared_intermediates = sorted(
        pid for pid, cnt in derived_consumer_count.items() if cnt >= 2
    )
    has_multi_premise = any(len(s["premise_ids"]) >= 2 for s in dag_steps)
    if has_multi_premise or shared_intermediates:
        recipe_kind = "multi-premise-dag"
    elif len(dag_steps) >= 2:
        recipe_kind = "linear-chain"
    else:
        recipe_kind = "single-step"

    if "tier2-substantive" in tiers_seen:
        tier = "tier2-substantive"
    elif "tier3-structural" in tiers_seen:
        tier = "tier3-structural"
    else:
        tier = "tier1-logical"

    sorted_inputs = sorted(input_seeds_used)
    recipe_key = f"{ctx_id}|{','.join(sorted_inputs)}|-|{conclusion_id}|" + ";".join(
        f"{s['rule_id']}:{s['conclusion_id']}" for s in dag_steps
    )
    recipe_id = f"recipe:{ctx_id}:{hashlib.sha256(recipe_key.encode('utf-8')).hexdigest()[:16]}"

    return {
        "recipe_id": recipe_id,
        "context_id": ctx_id,
        "input_premise_ids": sorted_inputs,
        "conclusion_id": conclusion_id,
        "recipe_kind": recipe_kind,
        "tier": tier,
        "is_conditional": is_conditional,
        "req_typeclasses": sorted(all_tcs),
        "side_conditions": sorted(all_side_conds),
        "shared_intermediates": shared_intermediates,
        "steps": dag_steps,
        "dag_edges": dag_edges,
        "used_rules": sorted({s["rule_id"] for s in dag_steps}),
        "used_lean_decls": sorted({s["lean_decl"] for s in dag_steps}),
        "certified_by_lean": False,
        "search_budget": dict(search_budget),
    }


def search_dag_recipes(
    rules: list[NativeRule] | tuple[NativeRule, ...],
    ctx: NativeContext,
    seed_prop_ids: list[str] | tuple[str, ...] | set[str] | frozenset[str],
    goal_ids: list[str] | tuple[str, ...] | None = None,
    props_by_id: dict[str, dict[str, Any]] | None = None,
    max_steps: int = 256,
    max_depth: int = 8,
) -> dict[str, Any]:
    """Search for explicit multi-premise DAG composition recipes in `ctx` (0% Python TCB).

    - Enforces strict `req_typeclasses` isolation on both rules and propositions (`props_by_id`).
    - Preserves every `req_typeclasses` guard and `side_conditions` premise without collapse.
    - Strictly excludes vacuous / `bot` rules from Horn closure and backward DAG search.
    - Deduplicates shared intermediate lemmas into an explicit DAG (`steps`, `dag_edges`,
      `shared_intermediates`, `depends_on_steps`).
    """
    calculus_id = "D_native_dag_composition_v1"
    raw_seeds = sorted(set(seed_prop_ids))
    admissible_seeds: list[str] = []
    rejected_seeds: list[dict[str, Any]] = []
    active = _normalize_str_set(ctx.active_structs)

    for pid in raw_seeds:
        if props_by_id is not None and pid in props_by_id:
            prop = props_by_id[pid]
            if not prop_admissible_in_context(prop, ctx):
                missing = sorted(_prop_req_typeclasses(prop) - active)
                rejected_seeds.append({
                    "prop_id": pid,
                    "reason": f"missing_prop_typeclasses:{','.join(missing)}",
                })
                continue
            if _is_vacuous_bot_prop(prop):
                rejected_seeds.append({
                    "prop_id": pid,
                    "reason": "vacuous_bot_seed",
                })
                continue
        admissible_seeds.append(pid)

    admissible_rules: list[NativeRule] = []
    blocked_rules: list[dict[str, Any]] = []
    for rule in sorted(rules, key=lambda r: (r.rule_id, r.lean_decl, r.premise_ids, r.conclusion_id)):
        reason = rule_admissibility_reason(rule, ctx, props_by_id=props_by_id)
        if reason is None:
            admissible_rules.append(rule)
        else:
            blocked_rules.append({
                "rule_id": rule.rule_id,
                "lean_decl": rule.lean_decl,
                "reason": reason,
                "req_typeclasses": sorted(set(rule.req_typeclasses)),
                "side_conditions": list(rule.side_conditions),
            })

    rules_by_id = {r.rule_id: r for r in admissible_rules}
    seed_set = frozenset(admissible_seeds)

    fw = native_horn_closure(
        admissible_rules, ctx, admissible_seeds, max_steps=max_steps, props_by_id=props_by_id
    )

    recipes: list[dict[str, Any]] = []
    unresolved_goals: list[dict[str, Any]] = []

    if goal_ids is None:
        target_goals = list(fw.derived_prop_ids)
    else:
        target_goals = sorted(set(goal_ids))

    for gid in target_goals:
        if gid in seed_set:
            continue
        if props_by_id is not None and gid in props_by_id and not prop_admissible_in_context(props_by_id[gid], ctx):
            missing = sorted(_prop_req_typeclasses(props_by_id[gid]) - active)
            unresolved_goals.append({
                "goal_id": gid,
                "reason": f"missing_prop_typeclasses:{','.join(missing)}",
                "certified_by_lean": False,
                "search_budget": {
                    "calculus_id": calculus_id,
                    "max_steps": max_steps,
                    "max_depth": max_depth,
                    "steps_used": 0,
                    "budget_exhausted": False,
                },
            })
            continue

        if gid in fw.provenance:
            prov = fw.provenance[gid]
            budget_info = {
                "calculus_id": calculus_id,
                "max_steps": max_steps,
                "max_depth": max_depth,
                "steps_used": fw.steps_used,
                "budget_exhausted": False,
            }
            recipes.append(
                _build_dag_recipe_from_steps(
                    ctx.id, seed_set, gid, prov["steps"], rules_by_id, props_by_id, budget_info
                )
            )
        else:
            bw = native_backward_chain(
                admissible_rules,
                ctx,
                admissible_seeds,
                gid,
                max_steps=max_steps,
                max_depth=max_depth,
                props_by_id=props_by_id,
            )
            total_steps = fw.steps_used + bw.steps_used
            if bw.found and bw.steps:
                budget_info = {
                    "calculus_id": calculus_id,
                    "max_steps": max_steps,
                    "max_depth": max_depth,
                    "steps_used": total_steps,
                    "budget_exhausted": False,
                }
                recipes.append(
                    _build_dag_recipe_from_steps(
                        ctx.id, seed_set, gid, bw.steps, rules_by_id, props_by_id, budget_info
                    )
                )
            else:
                unresolved_goals.append({
                    "goal_id": gid,
                    "reason": "budget_exhausted" if (fw.budget_exhausted or bw.budget_exhausted) else "not_derivable",
                    "certified_by_lean": False,
                    "search_budget": {
                        "calculus_id": calculus_id,
                        "max_steps": max_steps,
                        "max_depth": max_depth,
                        "steps_used": total_steps,
                        "budget_exhausted": bool(fw.budget_exhausted or bw.budget_exhausted),
                    },
                })

    recipes.sort(key=lambda r: (r["context_id"], r["conclusion_id"], r["recipe_id"]))
    return {
        "schema_version": "1.0",
        "trusted": False,
        "certified_by_lean": False,
        "tool": "tools/generative/deduce.py",
        "mode": "native-dag-composition-recipes",
        "context_id": ctx.id,
        "active_structs": sorted(active),
        "seed_prop_ids": admissible_seeds,
        "rejected_seed_ids": rejected_seeds,
        "blocked_rules": blocked_rules,
        "recipes": recipes,
        "unresolved_goals": unresolved_goals,
    }


# ---------------------------------------------------------------------------
# Rule-Driven Multi-Step Compositional DAG Discovery (Phase 2A, 0% Python TCB)
# ---------------------------------------------------------------------------

GENERIC_CONNECTOR_HEADS: frozenset[str] = frozenset({
    "LE.le", "LT.lt", "GE.ge", "GT.gt", "Eq", "Ne",
    "FVar", "Forall", "Exists", "And", "Or", "Iff", "True", "False",
    "Membership.mem", "Set.Mem", "Set.mem", "Set.Subset", "HasSubset.Subset",
    "Function.Injective", "Function.Surjective", "Function.Bijective", "Nonempty",
})

_TRIVIAL_LOGICAL_DECLS: frozenset[str] = frozenset({
    "And.left", "And.right", "id", "Iff.mp", "Iff.mpr",
    "Or.inl", "Or.inr", "Eq.refl", "Eq.symm", "Eq.trans",
    "Not.elim", "False.elim", "False.rec", "True.intro", "absurd",
})

_BOILERPLATE_SUFFIXES: tuple[str, ...] = (
    ".congr_simp", ".inj", ".injEq", ".inj_iff", ".sizeOf_spec",
    ".below", ".brecOn", ".binductionOn", ".noConfusion", ".noConfusionType",
    ".rec", ".recOn", ".casesOn", ".ofNat_ctorIdx", ".mk", ".eq_def", ".eq_unfold",
)

_WEAK_M1_CONTEXT_IDS: frozenset[str] = frozenset({
    "ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob", "ctx_cost",
})

_VAR_TAG_RE = re.compile(r"^v\d+:([A-Za-z0-9_]+)$")


def _is_boilerplate_native_decl(decl: str) -> bool:
    if decl in _TRIVIAL_LOGICAL_DECLS:
        return True
    # Exclude pure propositional/set-algebra region calculus `Assumptions.Holds.*`
    # (substantive `OpenTheory.Bridge.Holds.near` lives under `OpenTheory.Bridge.` and stays allowed!)
    if decl.startswith("OpenTheory.Assumptions.Holds."):
        return True
    if any(decl.endswith(suf) for suf in _BOILERPLATE_SUFFIXES):
        return True
    parts = decl.split(".")
    if any(p.startswith("inst") or p.startswith("_") or p.startswith("match_") or p.startswith("proof_") for p in parts):
        return True
    return False


def _parse_canonical_top_args(canon: str) -> tuple[str, list[str]] | None:
    """Parse `Head(arg0,arg1,...)` respecting nested parentheses; returns `(head, args)` or `None`."""
    idx = canon.find("(")
    if idx <= 0 or not canon.endswith(")"):
        return None
    head = canon[:idx].strip()
    inner = canon[idx + 1 : -1]
    args: list[str] = []
    depth = 0
    cur: list[str] = []
    for ch in inner:
        if ch == "(":
            depth += 1
            cur.append(ch)
        elif ch == ")":
            depth -= 1
            cur.append(ch)
            if depth < 0:
                return None
        elif ch == "," and depth == 0:
            args.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if depth != 0:
        return None
    tail = "".join(cur).strip()
    if tail:
        args.append(tail)
    return head, args


def _generic_var_pattern(canon: str) -> tuple[str, list[str]] | None:
    """Return `(head, [type_tags])` iff `canon` is a generic schematic atom `Head(v0:T0, ...)`."""
    parsed = _parse_canonical_top_args(canon)
    if parsed is None:
        return None
    head, args = parsed
    if not args:
        return None
    tags: list[str] = []
    for a in args:
        m = _VAR_TAG_RE.match(a)
        if not m:
            return None
        tags.append(m.group(1))
    return head, tags


def _concl_specializes_premise(concl_prop: dict[str, Any], prem_prop: dict[str, Any]) -> bool:
    """Return True iff `concl_prop` is a structured instance of generic schematic `prem_prop`."""
    if concl_prop["id"] == prem_prop["id"]:
        return False
    p_head = str(prem_prop.get("head_const") or (prem_prop.get("ast") or {}).get("head") or "")
    c_head = str(concl_prop.get("head_const") or (concl_prop.get("ast") or {}).get("head") or "")
    if not p_head or p_head != c_head or p_head in GENERIC_CONNECTOR_HEADS:
        return False
    pat = _generic_var_pattern(str(prem_prop.get("canonical_ast") or ""))
    if pat is None:
        return False
    _, prem_tags = pat
    parsed_c = _parse_canonical_top_args(str(concl_prop.get("canonical_ast") or ""))
    if parsed_c is None:
        return False
    c_top_head, c_args = parsed_c
    if c_top_head != pat[0] or len(c_args) != len(prem_tags):
        return False
    has_structured = False
    for carg, ptag in zip(c_args, prem_tags):
        m = _VAR_TAG_RE.match(carg)
        if m:
            if m.group(1) != ptag:
                return False
        else:
            has_structured = True
    return has_structured


def discover_compositional_dags(
    catalog: dict[str, Any],
    max_depth: int = 4,
    max_proposals: int | None = None,
    max_variants_per_target: int = 3,
    allow_schematic_head_matching: bool = True,
) -> dict[str, Any]:
    """Rule-driven multi-step compositional DAG discovery over a `SpecializeSig.lean` catalog.

    Handles arbitrary target premise arity (1..12+ premises) and both exact canonical-ID chaining
    and semantic-head schematic specialization, while blocking generic arithmetic/equality bridges
    (`LE.le`, `LT.lt`, `Eq`, etc.), compiler boilerplate, and reflexive/vacuous loops.

    ZERO-PYTHON TCB:
      - Always sets `trusted = False` and `certified_by_lean = False`.
      - NEVER emits `axioms` or `nonvacuous_lean_decl` anywhere.
      - Strictly tag-independent (never reads `tags` for ranking or selection).
      - Records exact `total_dags_discovered`, `selected_count`, and `unselected_count` honestly
        (`AGENTS.md` Rule 4) so bounded selection is never misrepresented as exhaustive.
    """
    calculus_id = "D_native_compositional_dag_v2"
    signature_id = str(catalog.get("signature_id", "sig_native_ml"))
    contexts_list = sorted(
        (native_context_from_dict(c) for c in catalog.get("contexts", [])),
        key=lambda c: c.id,
    )
    contexts_by_id = {c.id: c for c in contexts_list}
    propositions = sorted(catalog.get("propositions", []), key=lambda p: p["id"])
    props_by_id = {p["id"]: p for p in propositions}

    # Build parent -> descendant lookup for honest context admissibility resolution
    children_by_ctx: dict[str, list[str]] = defaultdict(list)
    for c in contexts_list:
        for par in c.parent_ids:
            children_by_ctx[par].append(c.id)

    def descendants_of(start_id: str) -> list[str]:
        seen: list[str] = [start_id]
        queue: list[str] = [start_id]
        while queue:
            cur = queue.pop(0)
            for ch in sorted(children_by_ctx.get(cur, [])):
                if ch not in seen:
                    seen.append(ch)
                    queue.append(ch)
        return seen

    # Parse clean, non-vacuous, non-boilerplate rules along with module & template metadata
    raw_rules = catalog.get("rules", [])
    clean_rules: list[NativeRule] = []
    rule_module: dict[str, str] = {}
    rule_template: dict[str, str] = {}
    blocked_rules: list[dict[str, Any]] = []

    for rd in raw_rules:
        rule = native_rule_from_dict(rd)
        if _is_boilerplate_native_decl(rule.lean_decl):
            blocked_rules.append({"rule_id": rule.rule_id, "lean_decl": rule.lean_decl, "reason": "boilerplate_or_trivial"})
            continue
        if rule.tier == "tier1-logical":
            blocked_rules.append({"rule_id": rule.rule_id, "lean_decl": rule.lean_decl, "reason": "tier1_logical_excluded"})
            continue
        if rule.vacuous or _is_vacuous_bot_rule(rule, props_by_id=props_by_id):
            blocked_rules.append({"rule_id": rule.rule_id, "lean_decl": rule.lean_decl, "reason": "vacuous_rule"})
            continue
        prem_set = set(rule.premise_ids)
        missing_sc = sorted({sc for sc in _non_empty_side_conditions(rule) if sc not in prem_set})
        if missing_sc:
            blocked_rules.append({"rule_id": rule.rule_id, "lean_decl": rule.lean_decl, "reason": f"collapsed_side_conditions:{','.join(missing_sc)}"})
            continue
        if rule.is_conditional and not prem_set:
            blocked_rules.append({"rule_id": rule.rule_id, "lean_decl": rule.lean_decl, "reason": "conditional_without_premises"})
            continue
        clean_rules.append(rule)
        rule_module[rule.lean_decl] = str(rd.get("module") or rule.lean_decl.split(".")[0])
        rule_template[rule.lean_decl] = str(rd.get("claim_template") or "risk_upper")

    clean_rules.sort(key=lambda r: (r.lean_decl, r.rule_id, r.premise_ids, r.conclusion_id))

    # Index semantic producers (non-generic head, non-self-loop, non-witness)
    exact_producers: dict[str, list[NativeRule]] = defaultdict(list)
    head_producers: dict[str, list[NativeRule]] = defaultdict(list)
    for r in clean_rules:
        if "witness" in r.lean_decl.lower():
            continue
        if not r.premise_ids or r.conclusion_id in r.premise_ids:
            continue
        cprop = props_by_id.get(r.conclusion_id)
        if cprop is None:
            continue
        chead = str(cprop.get("head_const") or (cprop.get("ast") or {}).get("head") or "")
        if not chead or chead in GENERIC_CONNECTOR_HEADS:
            continue
        exact_producers[r.conclusion_id].append(r)
        head_producers[chead].append(r)

    def producers_for_premise(prem_id: str, consumer_decl: str) -> list[tuple[NativeRule, bool]]:
        """Return deterministic list of `(producer_rule, is_exact_match)` for semantic `prem_id`."""
        pprop = props_by_id.get(prem_id)
        if pprop is None:
            return []
        phead = str(pprop.get("head_const") or (pprop.get("ast") or {}).get("head") or "")
        if not phead or phead in GENERIC_CONNECTOR_HEADS:
            return []
        out: list[tuple[NativeRule, bool]] = []
        seen_decls: set[str] = set()
        for u in exact_producers.get(prem_id, []):
            if u.lean_decl != consumer_decl and u.lean_decl not in seen_decls:
                seen_decls.add(u.lean_decl)
                out.append((u, True))
        if allow_schematic_head_matching:
            for u in head_producers.get(phead, []):
                if u.lean_decl == consumer_decl or u.lean_decl in seen_decls:
                    continue
                cprop = props_by_id.get(u.conclusion_id)
                if cprop is not None and _concl_specializes_premise(cprop, pprop):
                    seen_decls.add(u.lean_decl)
                    out.append((u, False))
        return out

    def expand_premise(
        prem_id: str,
        consumer_decl: str,
        depth_left: int,
        visiting_decls: frozenset[str],
        visiting_props: frozenset[str],
    ) -> list[tuple[list[dict[str, Any]], set[str], bool]]:
        """Return candidate upstream `(steps, open_leaf_prems, all_exact)` deriving `prem_id`."""
        if depth_left <= 0 or prem_id in visiting_props:
            return []
        results: list[tuple[list[dict[str, Any]], set[str], bool]] = []
        next_props = visiting_props | {prem_id}
        for u, is_exact in producers_for_premise(prem_id, consumer_decl):
            if u.lean_decl in visiting_decls:
                continue
            step_u = _make_native_step(u)
            base_open = set(u.premise_ids)
            results.append(([step_u], base_open, is_exact))
            if depth_left > 1:
                next_decls = visiting_decls | {u.lean_decl}
                # Single-premise recursive extension (linear chains up to max_depth)
                for up_pid in u.premise_ids:
                    sub_chains = expand_premise(up_pid, u.lean_decl, depth_left - 1, next_decls, next_props)
                    for sub_steps, sub_open, sub_exact in sub_chains[:4]:
                        merged = _merge_step_chains([sub_steps], step_u)
                        if len({s["lean_decl"] for s in merged}) == len(merged):
                            new_open = (base_open - {up_pid}) | sub_open
                            results.append((merged, new_open, is_exact and sub_exact))
                # Two-premise fan-in extension (e.g. Uniform + Deterministic -> isProbabilityMeasure_law)
                if len(u.premise_ids) >= 2:
                    exp_per_prem: list[tuple[str, list[tuple[list[dict[str, Any]], set[str], bool]]]] = []
                    for up_pid in u.premise_ids:
                        sc = expand_premise(up_pid, u.lean_decl, depth_left - 1, next_decls, next_props)
                        if sc:
                            exp_per_prem.append((up_pid, sc[:2]))
                    if len(exp_per_prem) >= 2:
                        (p1, c1s), (p2, c2s) = exp_per_prem[0], exp_per_prem[1]
                        for s1, o1, e1 in c1s:
                            for s2, o2, e2 in c2s:
                                merged = _merge_step_chains([s1, s2], step_u)
                                if len({s["lean_decl"] for s in merged}) == len(merged):
                                    new_open = (base_open - {p1, p2}) | o1 | o2
                                    results.append((merged, new_open, is_exact and e1 and e2))
        # Deduplicate by decl tuple, preferring deeper/exact upstream chains
        dedup: dict[tuple[str, ...], tuple[list[dict[str, Any]], set[str], bool]] = {}
        for steps, opens, ex in results:
            key = tuple(s["lean_decl"] for s in steps)
            if key not in dedup:
                dedup[key] = (steps, opens, ex)
        ordered = sorted(
            dedup.values(),
            key=lambda item: (-int(item[2]), -len(item[0]), tuple(s["lean_decl"] for s in item[0])),
        )
        return ordered[:8]

    def resolve_target_context(base_ctx_id: str, required_tcs: set[str], involved_pids: set[str]) -> str | None:
        """Choose the most specific admissible context covering `required_tcs` without leaking into weak M1 contexts."""
        req = set(required_tcs)
        for pid in involved_pids:
            p = props_by_id.get(pid)
            if p is not None:
                req |= _prop_req_typeclasses(p)
        # Try base_ctx_id first, then its strict descendants, then other native contexts
        ordered_candidates: list[str] = []
        if base_ctx_id in contexts_by_id:
            ordered_candidates.extend(descendants_of(base_ctx_id))
        for c in contexts_list:
            if c.id not in ordered_candidates:
                ordered_candidates.append(c.id)
        for cid in ordered_candidates:
            if cid in _WEAK_M1_CONTEXT_IDS:
                continue
            ctx = contexts_by_id.get(cid)
            if ctx is None:
                continue
            if req <= _normalize_str_set(ctx.active_structs):
                return cid
        return None

    discovered_by_decls: dict[tuple[str, ...], dict[str, Any]] = {}
    steps_explored = 0

    for r_final in clean_rules:
        if "witness" in r_final.lean_decl.lower():
            continue
        if not r_final.premise_ids or r_final.conclusion_id in r_final.premise_ids:
            continue
        base_ctx = r_final.context_id if r_final.context_id in contexts_by_id else ""
        if not base_ctx:
            continue

        # Collect expandable semantic premises of r_final
        branch_expansions: list[tuple[str, list[tuple[list[dict[str, Any]], set[str], bool]]]] = []
        for pid in r_final.premise_ids:
            steps_explored += 1
            exps = expand_premise(
                pid,
                r_final.lean_decl,
                max(1, max_depth - 1),
                frozenset({r_final.lean_decl}),
                frozenset({r_final.conclusion_id}),
            )
            if exps:
                branch_expansions.append((pid, exps))

        if not branch_expansions:
            continue

        final_step = _make_native_step(r_final)
        candidate_dags: list[tuple[list[dict[str, Any]], set[str], int, bool]] = []

        # 1. Single-branch expansions (linear chains & upstream fan-ins)
        for pid, exps in branch_expansions:
            for sub_steps, sub_open, sub_exact in exps:
                merged = _merge_step_chains([sub_steps], final_step)
                if len(merged) >= 2 and len({s["lean_decl"] for s in merged}) == len(merged):
                    open_prems = (set(r_final.premise_ids) - {pid}) | sub_open
                    candidate_dags.append((merged, open_prems, 1, sub_exact))

        # 2. Multi-branch fan-in DAGs (expanding 2 distinct premises of r_final simultaneously)
        if len(branch_expansions) >= 2:
            for i in range(len(branch_expansions)):
                for j in range(i + 1, len(branch_expansions)):
                    p1, e1s = branch_expansions[i]
                    p2, e2s = branch_expansions[j]
                    for s1, o1, ex1 in e1s[:3]:
                        for s2, o2, ex2 in e2s[:3]:
                            merged = _merge_step_chains([s1, s2], final_step)
                            if len(merged) >= 3 and len({s["lean_decl"] for s in merged}) == len(merged):
                                open_prems = (set(r_final.premise_ids) - {p1, p2}) | o1 | o2
                                candidate_dags.append((merged, open_prems, 2, ex1 and ex2))

        target_records: list[dict[str, Any]] = []
        for merged_steps, open_prems, n_branches, all_exact in candidate_dags:
            if r_final.conclusion_id in open_prems:
                continue
            step_tcs: set[str] = set()
            involved_pids: set[str] = set(open_prems) | {r_final.conclusion_id}
            for st in merged_steps:
                step_tcs |= _normalize_str_set(st["req_typeclasses"])
                involved_pids.update(st["premise_ids"])
                involved_pids.add(st["conclusion_id"])
            ctx_id = resolve_target_context(base_ctx, step_tcs, involved_pids)
            if ctx_id is None:
                continue
            decls = tuple(st["lean_decl"] for st in merged_steps)
            mods = sorted({rule_module.get(d, d.split(".")[0]) for d in decls})
            sorted_prems = sorted(open_prems)
            tmpl = rule_template.get(r_final.lean_decl, "risk_upper")
            # Purely structural, 100% tag-independent ranking tuple:
            # prioritize 100% exact canonical-ID chains & cross-module multi-branch DAGs
            rank_key = (
                int(all_exact),
                int(len(mods) >= 2),
                int(n_branches >= 2),
                min(len(mods), 4),
                min(len(merged_steps), 5),
                -len(sorted_prems),
            )
            prop_id = _native_proposal_id(signature_id, ctx_id, sorted_prems, r_final.conclusion_id)
            dag_hash = hashlib.sha256(f"{ctx_id}|{'->'.join(decls)}".encode("utf-8")).hexdigest()[:16]
            rec = {
                "id": f"auto_dag_{dag_hash}",
                "proposal_id": prop_id,
                "signature_id": signature_id,
                "context_id": ctx_id,
                "claim_template": tmpl,
                "premise_ids": sorted_prems,
                "conclusion_id": r_final.conclusion_id,
                "proof_kind": "native-composed",
                "certified_by_lean": False,
                "req_typeclasses": sorted(step_tcs),
                "steps": merged_steps,
                "used_rules": sorted({st["rule_id"] for st in merged_steps}),
                "used_lean_decls": sorted(set(decls)),
                "distinct_modules": mods,
                "expanded_branches": n_branches,
                "all_exact_edges": all_exact,
                "structural_rank": list(rank_key),
                "search_budget": {
                    "calculus_id": calculus_id,
                    "max_depth": max_depth,
                    "steps_explored": steps_explored,
                },
            }
            target_records.append(rec)

        # Keep top `max_variants_per_target` distinct step tuples per target rule
        target_records.sort(
            key=lambda r: (
                tuple(-x for x in r["structural_rank"]),
                tuple(st["lean_decl"] for st in r["steps"]),
            )
        )
        kept = 0
        for rec in target_records:
            dkey = tuple(st["lean_decl"] for st in rec["steps"])
            if dkey not in discovered_by_decls:
                discovered_by_decls[dkey] = rec
                kept += 1
                if kept >= max_variants_per_target:
                    break

    # Deduplicate by `(context_id, premise_ids, conclusion_id)` keeping best structural rank
    by_sequent_key: dict[tuple[str, tuple[str, ...], str], dict[str, Any]] = {}
    for rec in discovered_by_decls.values():
        skey = (rec["context_id"], tuple(rec["premise_ids"]), rec["conclusion_id"])
        prev = by_sequent_key.get(skey)
        if prev is None or (
            tuple(rec["structural_rank"]),
            -len(rec["steps"]),
        ) > (
            tuple(prev["structural_rank"]),
            -len(prev["steps"]),
        ):
            by_sequent_key[skey] = rec

    all_discovered = sorted(
        by_sequent_key.values(),
        key=lambda r: (
            tuple(-x for x in r["structural_rank"]),
            r["context_id"],
            r["conclusion_id"],
            r["id"],
        ),
    )

    if max_proposals is None or len(all_discovered) <= max_proposals:
        selected = all_discovered
    else:
        # Deterministic tag-independent round-robin across `(context_id, claim_template)` buckets
        # so multi-step derivations span all mathematical domains without silent tag bias
        buckets: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
        for rec in all_discovered:
            buckets[(rec["context_id"], rec["claim_template"])].append(rec)
        bucket_keys = sorted(
            buckets.keys(),
            key=lambda k: (
                tuple(-x for x in buckets[k][0]["structural_rank"]),
                k,
            ),
        )
        selected = []
        idx = 0
        while len(selected) < max_proposals:
            added_in_round = False
            for bk in bucket_keys:
                if idx < len(buckets[bk]):
                    selected.append(buckets[bk][idx])
                    added_in_round = True
                    if len(selected) >= max_proposals:
                        break
            if not added_in_round:
                break
            idx += 1

    return {
        "schema_version": "1.0",
        "trusted": False,
        "certified_by_lean": False,
        "tool": "tools/generative/deduce.py",
        "mode": "native-compositional-dag-proposals",
        "signature_id": signature_id,
        "selection_policy": "deterministic_tag_independent_structural_diversity",
        "total_dags_discovered": len(all_discovered),
        "selected_count": len(selected),
        "unselected_count": len(all_discovered) - len(selected),
        "blocked_rules_count": len(blocked_rules),
        "search_budget": {
            "calculus_id": calculus_id,
            "max_depth": max_depth,
            "max_proposals": max_proposals,
            "max_variants_per_target": max_variants_per_target,
            "allow_schematic_head_matching": allow_schematic_head_matching,
            "steps_explored": steps_explored,
        },
        "proposals": selected,
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Untrusted bounded conjecture, schematic & native-Lean deduction engine (0% TCB)."
    )
    ap.add_argument("--graph", type=Path, default=ROOT / "atlas" / "graph.json")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument(
        "--native-catalog",
        type=Path,
        default=None,
        help="Path to native Lean catalog JSON emitted by tools/generative/SpecializeSig.lean.",
    )
    ap.add_argument(
        "--out-proposals",
        type=Path,
        default=None,
        help="Destination path for deterministic Lean composition plan JSON (certified_by_lean=false).",
    )
    ap.add_argument(
        "--compose-dags",
        action="store_true",
        help="Run rule-driven multi-step compositional DAG discovery over --native-catalog (zero-Python TCB).",
    )
    ap.add_argument("--max-depth", type=int, default=4)
    ap.add_argument("--max-proposals", type=int, default=None)
    ap.add_argument("--max-variants-per-target", type=int, default=3)
    ap.add_argument("--max-premises", type=int, default=2)
    ap.add_argument("--max-steps", type=int, default=256)
    ap.add_argument("--max-candidates-per-ctx", type=int, default=None)
    args = ap.parse_args()

    if args.native_catalog is not None:
        catalog = json.loads(args.native_catalog.read_text(encoding="utf-8"))
        if args.compose_dags:
            result = discover_compositional_dags(
                catalog,
                max_depth=args.max_depth,
                max_proposals=args.max_proposals,
                max_variants_per_target=args.max_variants_per_target,
            )
            out_path = args.out_proposals if args.out_proposals is not None else args.out
            rendered = json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
            if out_path is not None:
                out_path.parent.mkdir(parents=True, exist_ok=True)
                out_path.write_text(rendered, encoding="utf-8")
                print(
                    f"[OK] Wrote {result['selected_count']}/{result['total_dags_discovered']} untrusted "
                    f"multi-step native DAG proposals ({result['unselected_count']} unselected) to {out_path}"
                )
            else:
                sys.stdout.write(rendered)
            return 0
        result = propose_native_derivations(
            catalog,
            max_premise_size=args.max_premises,
            max_steps=args.max_steps,
            max_candidates_per_ctx=args.max_candidates_per_ctx,
        )
        out_path = args.out_proposals if args.out_proposals is not None else args.out
        rendered = json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
        if out_path is not None:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(rendered, encoding="utf-8")
            print(
                f"[OK] Wrote {len(result['proposals'])} untrusted native Lean composition proposals "
                f"({len(result['unresolved'])} unresolved) across {len(result['contexts'])} contexts to {out_path}"
            )
        else:
            sys.stdout.write(rendered)
        return 0

    max_cands = 500 if args.max_candidates_per_ctx is None else args.max_candidates_per_ctx
    result = explore_graph_file(
        args.graph,
        max_premises_m=args.max_premises,
        max_steps=args.max_steps,
        max_candidates_per_ctx=max_cands,
    )
    rendered = json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    out_path = args.out if args.out is not None else args.out_proposals
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(f"[OK] Wrote untrusted deduction proposals for {len(result['contexts'])} contexts to {out_path}")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
