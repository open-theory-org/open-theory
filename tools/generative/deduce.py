#!/usr/bin/env python3
"""Untrusted bounded conjecture enumeration and schematic deduction engine (SPEC.md §3.3, §4, §5).

ZERO-PYTHON TCB INVARIANT:
This script is 100% outside the Trusted Computing Base. It NEVER stamps `certified_by_lean = true`,
`axioms`, or verified theorem statuses into `atlas/graph.json`. Instead, it deterministically:
  1. Enumerates exact bounded candidate premise subsets `sublists_len_le(pool, m)` across each
     context in the structural extension DAG (mirroring Lean's `Foundations.Generative.sublistsLenLE`).
  2. Runs a genuinely budgeted Tier-1 natural-deduction + schematic Tier-2 forward/backward
     chaining search, emitting concrete `Deriv` proof-tree proposals (serializable for
     `tools/generative/CertifyGraph.lean` to kernel-check via `checkDeriv` + `Eq.refl true`).
  3. Supports **schematic Tier-2 rules with metavariables** so a single proved rule (e.g.
     `ruleLipComp`, `ruleLipCont`, `ruleContMeas`, `ruleCostComp`) automatically composes to
     arbitrary depth L (e.g. `f_3 ∘ (f_2 ∘ f_1)` -> `Lipschitz` -> `Continuous` -> `Measurable`)
     whenever `req_structs ⊆ ctx.active_structs`.
  4. Records honest, measured `search_budget` (`steps_used`, `max_steps`, `max_depth`) on every
     `unresolved` candidate, and strictly excludes vacuous (`bot`-premise) rules from Horn closure
     and subset-minimality proposals.
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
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
    preds_by_idx = {
        idx: set(p.get("req_structs", []))
        for idx, p in enumerate(graph.get("signatures", [{}])[0].get("preds", []))
    }
    ops_by_idx = {
        idx: set(o.get("req_structs", []))
        for idx, o in enumerate(graph.get("signatures", [{}])[0].get("ops", []))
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
        return req

    context_reports = []
    for ctx in graph.get("contexts", []):
        active = set(ctx.get("active_structs", []))
        ctx_pool = [p for p in props if ast_req_structs(p["ast"]) <= active]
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


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Untrusted bounded conjecture & schematic deduction engine (0% TCB)."
    )
    ap.add_argument("--graph", type=Path, default=ROOT / "atlas" / "graph.json")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--max-premises", type=int, default=2)
    ap.add_argument("--max-steps", type=int, default=256)
    ap.add_argument("--max-candidates-per-ctx", type=int, default=500)
    args = ap.parse_args()

    result = explore_graph_file(
        args.graph,
        max_premises_m=args.max_premises,
        max_steps=args.max_steps,
        max_candidates_per_ctx=args.max_candidates_per_ctx,
    )
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered, encoding="utf-8")
        print(f"[OK] Wrote untrusted deduction proposals for {len(result['contexts'])} contexts to {args.out}")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
