#!/usr/bin/env python3
"""The atlas (atlas/) is consistent, and its generated views are current.

The atlas maps the research programme onto three parts (docs/atlas.md):

- the assumption space: one card per primitive, atlas/assumptions/<axis>/<id>.md, on the six axes
  task, population, sampling, architecture, algorithm, objective;
- the theorem space: one card per theorem, atlas/theorems/<id>.md, classified by quantity
  (T1 identifiability … T4 statistics) and modality (upper, lower, universal, exact), with the region
  (a set of primitives) it holds on;
- the bridge: one card per result, atlas/bridge/<id>.md (format in atlas/bridge/README.md): how
  to decide from samples or queries that a real task lies near a region (distance, local-to-global,
  tester, transfer and limit cards).

Instances (atlas/instances/<id>.md) are points or partly specified regions of the assumption
space: the primitives they satisfy on the axes they fix, and the axes whose structure is unknown
(real-world tasks).

Generated primitives (atlas/assumptions/<axis>/generated/*.toml, written by
tools/atlas/generate.py from tools/atlas/enumeration.json) are cards like the hand-written ones,
one `[[card]]` table each, and are validated the same way.

Checks: every link (primitive, Lean name, reference, evidence path); statuses; a
`specializes` card whose Lean definition does not mention its generator; a theorem whose region
is claimed to be in the statement (`region_lean = "statement"`) while the Lean statement does not
mention the primitives; that the generated Lean files, cards and coverage manifest are exactly
what tools/atlas/generate.py writes from tools/atlas/enumeration.json; and coverage: every case the
enumerator found (bundled map, setoid, law, kernel, TorchLean constructor) is generated, carded by
hand, or excluded in tools/atlas/exclusions.toml with a reason, and every law defined in
Mathlib/Probability/Distributions is among the cases found.

Generated views (rewritten by --write, compared otherwise):

- atlas/map.md, in three parts: I. the assumption space (primitives by axis, instances,
  generated families, coverage of Mathlib and TorchLean, gaps); II. the theorem space
  (theorems by quantity × modality, primitives × quantities × modalities, instances × quantities,
  gaps); III. the bridge (cards, world primitives × bridge by access model, gaps);
- atlas/atlas.json, machine-readable mirror of map.md.

atlas/literature/*.toml files reference sets of results and open problems as fitting the frame,
not fitting it (with a need of atlas/literature/needs.toml) or outside the subject; atlas.json
(`literature`) and map part V carry the fit rates and the needs. atlas/gaps.toml dismisses gaps that
are not questions; open theorem cards are questions, never coverage, and gaps count only
established theorems.

    python3 tests/regression/check_atlas.py           # check
    python3 tests/regression/check_atlas.py --write   # regenerate the views
"""
from __future__ import annotations

import importlib.util
import json
import re
import sys
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "atlas"
TOOLS = ROOT / "tools" / "atlas"
EXCLUSIONS = TOOLS / "exclusions.toml"
MAP = ATLAS / "map.md"
JSON_OUT = ATLAS / "atlas.json"
CERTIFICATES = ATLAS / "certificates"
CERTIFICATE_STATUS = {"proved", "sorry"}
LITERATURE = ATLAS / "literature"
NEEDS = LITERATURE / "needs.toml"
GAPS = ATLAS / "gaps.toml"
PROGRAMME = ATLAS / "programme"
MATHLIB_LAWS = ROOT / ".lake" / "packages" / "mathlib" / "Mathlib" / "Probability" / "Distributions"
SIX_AXES = ["task", "population", "sampling", "architecture", "algorithm", "objective"]
# joint: conditions that span several axes at once (the empirical risk is smooth or PL in θ, the
# population loss is normal-crossing), stated through Region.satisfies; each lists its `spans`
AXES = SIX_AXES + ["joint"]
WORLD = {"task", "population", "sampling"}  # what an instance fixes; the rest are the learner's choices
QUANTITIES = {
    "T1": "Identifiability",
    "T2": "Approximation",
    "T3": "Optimization",
    "T4": "Statistics",
}
QUANTITY_TEXT = {
    "T1": "Does the data determine what must be learned? (\\texttt{Identifiable})",
    "T2": "Can the architecture represent it? (\\texttt{approxError})",
    "T3": "What does the optimizer output? Whether it fits the data (\\texttt{optError}, \\texttt{TrainsTo}), and which solution it reaches: its limit, implicit bias, plateaus, and the landscape it moves on.",
    "T4": "Does the trained model perform on the population? (\\texttt{excessTail}, \\texttt{Generalizes}; lower: \\texttt{minimaxExcess}, \\texttt{informationLimit})",
}
CELL_SYMBOL = {"covered": "●", "covered-informal": "●ⁱ", "touched": "◐", "open": "·"}
MODALITIES = ["upper", "lower", "universal", "exact"]
DOWNWARD = {"upper", "universal", "exact"}
MODALITY_MARK = {"upper": "↑", "lower": "↓", "universal": "≈", "exact": "="}
PRIMITIVE_STATUS = {"defined", "informal", "planned"}
THEOREM_STATUS = {"proved", "sorry", "open", "published"}
REGION_LEAN = {"statement", "informal"}
INSTANCE_KINDS = ["elementary", "compositional", "real-world"]
BRIDGE_KINDS = ["distance", "local-to-global", "tester", "transfer", "limit"]
BRIDGE_STATUS = {"proved", "open", "published"}
ACCESS = ["samples", "queries"]
RELATIONS = {"implements", "adapts", "formalizes", "background", "contrasts", "poses", "proves"}
MISFIT_KINDS = ["setting", "quantity", "modality", "primitive"]
PROBLEM_STATUS = ["open", "partial", "resolved"]
GAP_KINDS = ["empty_pairs", "instance_pairs", "unmatched_upper", "unmatched_lower"]
TRIAGE_KINDS = list(GAP_KINDS)
FIELDS = {
    "primitive": ({"id", "axis", "family", "status", "lean", "reuses", "references"},
                  {"implies", "specializes", "spans"}),
    "generated": ({"id", "axis", "family", "status", "lean", "reuses", "references", "generated",
                   "source", "key", "title"}, {"implies", "specializes", "twin"}),
    "instance": ({"id", "name", "kind", "fixes", "unknown", "lean", "facts", "evidence",
                  "references"}, set()),
    "theorem": ({"id", "quantity", "modality", "status", "region", "region_lean", "lean",
                 "references"}, set()),
    "certificate": ({"id", "claim", "artifact", "assumes", "status", "lean", "references"},
                    {"theorem", "spec", "evidence"}),
    "bridge": ({"id", "kind", "axis", "status", "lean", "references"},
               {"primitives", "access", "check", "query", "population", "constant", "hypotheses",
                "against", "downward"}),
}


def module(path: Path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def read_card(path: Path):
    text = path.read_text(encoding="utf-8")
    m = re.match(r"\+\+\+\n(.*?)\n\+\+\+\n#\s*(.+?)\n(.*)", text, re.S)
    if not m:
        return None, None, ""
    return tomllib.loads(m.group(1)), m.group(2).strip(), m.group(3).strip()


def cards(folder: Path) -> dict[str, tuple[Path, dict, str, str]]:
    out = {}
    for path in sorted(folder.rglob("*.md")):
        if path.stem in out:
            raise SystemExit(f"[ERROR] duplicate card id {path.stem}: {out[path.stem][0]} and {path}")
        if path.name != "README.md":
            card, title, body = read_card(path)
            out[path.stem] = (path, card, title, body)
    return out


def generated_cards() -> dict[str, tuple[Path, dict, str, str]]:
    """The generated primitive cards: one `[[card]]` table each, in
    atlas/assumptions/<axis>/generated/<source>-<family>.toml."""
    out = {}
    for path in sorted((ATLAS / "assumptions").glob("*/generated/*.toml")):
        for card in tomllib.loads(path.read_text(encoding="utf-8")).get("card", []):
            cid = card.get("id", "")
            if cid in out:
                raise SystemExit(f"[ERROR] duplicate generated card id {cid}: {out[cid][0]} and {path}")
            out[cid] = (path, card, card.get("title", cid), "")
    return out


DECL = re.compile(
    r"^(?:(?:protected|noncomputable|private)\s+)*(theorem|lemma|def|abbrev|structure|instance)\s+"
    r"([^\s:({\[\n]+)",
    re.M,
)


def lean_index() -> dict[str, tuple[str, str]]:
    """Map short and namespaced names to (kind, full declaration text)."""
    out: dict[str, tuple[str, str]] = {}
    for path in (ROOT / "formal" / "core").rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        namespaces = re.findall(r"^namespace\s+([\w.]+)", text, re.M)
        matches = list(DECL.finditer(text))
        for i, m in enumerate(matches):
            end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
            entry = (m.group(1), text[m.start():end])
            name = m.group(2)
            out.setdefault(name.split(".")[-1], entry)
            if name.startswith("OpenTheory."):
                out[name] = entry
            for ns in namespaces:
                out[f"{ns}.{name}"] = entry
    return out


def statement(text: str) -> str:
    """The part of a declaration before its body."""
    m = re.search(r":=|\bwhere\b", text)
    return text[: m.start()] if m else text


def mathlib_laws() -> list[str] | None:
    """Measure-valued definitions of Mathlib/Probability/Distributions (return type at depth 0)."""
    if not MATHLIB_LAWS.exists():
        return None
    names = set()
    for path in MATHLIB_LAWS.rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        for m in re.finditer(r"^(?:noncomputable\s+)?def\s+(\w+)", text, re.M):
            depth, i, colon = 0, m.end(), None
            while i < len(text) and not (depth == 0 and text.startswith(":=", i)):
                c = text[i]
                if c in "([{⦃":
                    depth += 1
                elif c in ")]}⦄":
                    depth -= 1
                elif c == ":" and depth == 0:
                    colon = i
                i += 1
            if colon is not None and re.match(r":\s*Measure\b", text[colon:i]):
                names.add(m.group(1))
    return sorted(names)


def _typeclass_counts(header: str) -> Counter[str]:
    """Count normalized typeclass head occurrences from `[...]` and `{inst... : ...}` binders."""
    counts: Counter[str] = Counter()
    for b in re.findall(r"\[([^\]]+)\]", header):
        rhs = b.split(":", 1)[1] if ":" in b else b
        toks = rhs.strip().split()
        if toks:
            counts[toks[0].rsplit(".", 1)[-1]] += 1
    for b in re.findall(r"\{inst\w*\s*:\s*([^}]+)\}", header):
        toks = b.strip().split()
        if toks:
            counts[toks[0].rsplit(".", 1)[-1]] += 1
    return counts


def _top_level_binders_and_concl(header: str) -> tuple[str, str]:
    """Split a Lean declaration header at its last top-level `:` into `(binders, conclusion)`."""
    depth, last_colon = 0, -1
    for i, ch in enumerate(header):
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth = max(depth - 1, 0)
        elif ch == ":" and depth == 0:
            last_colon = i
    if last_colon < 0:
        return header, ""
    return header[:last_colon], header[last_colon + 1:].strip()


def _split_top_args(expr: str) -> list[str]:
    """Split a Lean application expression into top-level whitespace-delimited tokens."""
    args: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in expr:
        if ch in "([{⦃⟨":
            depth += 1
            buf.append(ch)
        elif ch in ")]}⦄⟩":
            depth = max(depth - 1, 0)
            buf.append(ch)
        elif ch.isspace() and depth == 0:
            if buf:
                args.append("".join(buf))
                buf = []
        else:
            buf.append(ch)
    if buf:
        args.append("".join(buf))
    return args


def _strip_outer_parens(tok: str) -> str:
    """Strip balanced outer parentheses from a single argument token (e.g. `(f')` -> `f'`)."""
    while tok.startswith("(") and tok.endswith(")"):
        depth, wraps_all = 0, True
        for i, ch in enumerate(tok):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(tok) - 1:
                    wraps_all = False
                    break
        if wraps_all:
            tok = tok[1:-1].strip()
        else:
            break
    return tok


def _extract_binders(bstr: str) -> list[tuple[str, str, str]]:
    """Extract top-level `(kind_char, var_name, type_str)` entries from a binder section."""
    out: list[tuple[str, str, str]] = []
    i = 0
    while i < len(bstr):
        ch = bstr[i]
        if ch in "({⦃[":
            depth, j = 0, i
            while j < len(bstr):
                if bstr[j] in "({⦃[":
                    depth += 1
                elif bstr[j] in ")}⦄]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = bstr[i + 1:j].strip()
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                for v in lhs.split():
                    out.append((ch, v, rhs.strip()))
            else:
                out.append((ch, "", inner))
            i = j + 1
        else:
            i += 1
    return out


def _conclusion_has_transformed_arg(header: str) -> bool:
    """Return True if the conclusion (after top-level `:`) applies the target predicate to any
    compound expression `(...)`, dot-projection (`l.tail`, `f.toPartitionOfUnity`), or hardcoded
    constant (`0`, `1`, `∅`, `Set.univ`, `Filter.atTop`, `Unit`) rather than plain bound vars."""
    bstr, concl = _top_level_binders_and_concl(header)
    if not concl:
        return False
    if "(" in concl:
        return True
    bvars = {v for _, v, _ in _extract_binders(bstr) if v}
    for arg in _split_top_args(concl)[1:]:
        stripped = _strip_outer_parens(arg)
        if stripped not in bvars:
            return True
    return False


def _type_var_count(bstr: str) -> int:
    """Count explicit polymorphic `Type*` / `Sort*` carrier binders."""
    return sum(
        1 for _, v, typ in _extract_binders(bstr)
        if v and re.match(r"^(?:Type|Sort)\b", typ.strip())
    )


_CONCRETE_CARRIERS = (
    "ℝ", "ℂ", "ℕ", "ℤ", "ℚ", "ℝ≥0", "ℝ≥0∞", "NNReal", "ENNReal",
    "Bool", "Unit", "PUnit", "List.Vector", "Fin",
)


def _has_carrier_token(bstr: str, token: str) -> bool:
    return bool(re.search(rf"(?<![A-Za-z0-9_]){re.escape(token)}(?![A-Za-z0-9_])", bstr))


def _hypothesis_restricts_source_args(src_lean: str, edge_bstr: str) -> bool:
    """Return True if the source-predicate hypothesis specializes any argument to a constant,
    compound expression, or repeated variable (e.g. `Set.univ`, `1`, `⊤`, `Set.Icc`, `f x`)."""
    binders = _extract_binders(edge_bstr)
    bvars = {v for _, v, _ in binders if v}
    src_short = src_lean.rsplit(".", 1)[-1]
    for kind, _, typ in binders:
        toks = _split_top_args(typ)
        if kind == "(" and toks and re.search(rf"(?:^|\.)\b{re.escape(src_short)}\b", toks[0]):
            seen: set[str] = set()
            for arg in toks[1:]:
                stripped = _strip_outer_parens(arg)
                if stripped not in bvars or stripped in seen:
                    return True
                seen.add(stripped)
    return False


def is_unconditional_edge(src_lean: str, imp: dict, index: dict[str, tuple[str, str]],
                          generated: bool) -> bool:
    """True iff `imp` may soundly participate in unconditional `closure()`.

    Rejects:
    1. Any edge with explicit side conditions (`condition != []`).
    2. For generated edges (fail-closed if missing from `index`):
       - any Lean theorem introducing extra typeclass preconditions (as a multiset!) not
         present on the source primitive,
       - any theorem specializing source hypothesis arguments to constants/compound terms
         or repeating variables,
       - any theorem specializing polymorphic carriers to concrete types (`ℝ`, `ℂ`, `ℕ`, etc.)
         or collapsing distinct `Type*` carriers (e.g., `α → β` collapsed to `α → α`),
       - any theorem transforming or hardcoding target predicate arguments (B1 / ML-6).
    """
    if imp.get("condition"):
        return False
    if not generated:
        return True
    e_lean = imp.get("lean", "")
    if not src_lean or not e_lean or src_lean not in index or e_lean not in index:
        return False
    src_hdr = statement(index[src_lean][1])
    edge_hdr = statement(index[e_lean][1])
    src_tcs = _typeclass_counts(src_hdr)
    edge_tcs = _typeclass_counts(edge_hdr)
    if "Measure" in src_hdr:
        edge_tcs["MeasurableSpace"] = min(edge_tcs["MeasurableSpace"], src_tcs["MeasurableSpace"] + 1)
    if any(edge_tcs[k] > src_tcs[k] for k in edge_tcs):
        return False
    if _conclusion_has_transformed_arg(edge_hdr):
        return False
    src_bstr, _ = _top_level_binders_and_concl(src_hdr)
    edge_bstr, _ = _top_level_binders_and_concl(edge_hdr)
    if _hypothesis_restricts_source_args(src_lean, edge_bstr):
        return False
    src_tvars = _type_var_count(src_bstr)
    edge_tvars = _type_var_count(edge_bstr)
    if src_tvars > 0 and edge_tvars < src_tvars:
        return False
    for carrier in _CONCRETE_CARRIERS:
        if _has_carrier_token(edge_bstr, carrier) and not _has_carrier_token(src_bstr, carrier):
            return False
    return True


def closure(ids: set[str], implies: dict[str, list[tuple[str, list[str]]]]) -> set[str]:
    out = set(ids)
    changed = True
    while changed:
        changed = False
        for src in list(out):
            for dst, extra in implies.get(src, []):
                if dst not in out and set(extra) <= out:
                    out.add(dst)
                    changed = True
    return out


def check_fields(kind: str, where: str, card: dict | None, errors: list[str]) -> bool:
    if card is None:
        errors.append(f"{where}: missing +++ TOML header and # title")
        return False
    required, optional = FIELDS[kind]
    missing, extra = required - card.keys(), card.keys() - required - optional
    if missing:
        errors.append(f"{where}: missing fields {sorted(missing)}")
    if extra:
        errors.append(f"{where}: unknown fields {sorted(extra)}")
    return not missing


def main() -> int:
    errors: list[str] = []
    declared = module(ROOT / "tests/regression/check_lean_decls.py").declared_names()
    index = lean_index()
    bib = set(re.findall(r"^@\w+\{([^,\s]+),", (ROOT / "docs/references.bib").read_text(), re.M))

    prims = cards(ATLAS / "assumptions")
    gen = generated_cards()
    for gid, (path, _, _, _) in gen.items():
        if gid in prims:
            errors.append(f"{path.relative_to(ROOT)}: generated id {gid} is also a hand-written card")
    prims.update(gen)
    insts = cards(ATLAS / "instances")
    thms = cards(ATLAS / "theorems")
    bridge = cards(ATLAS / "bridge") if (ATLAS / "bridge").exists() else {}
    for part, other in (("instances", insts), ("theorems", thms), ("bridge", bridge)):
        for cid in other:
            for name, rest in (("assumptions", prims), ("instances", insts), ("theorems", thms)):
                if rest is not other and cid in rest:
                    errors.append(f"atlas/{part}/{cid}: id also used in atlas/{name}")

    def check_common(where: str, card: dict, names: list[str]) -> None:
        for name in names:
            if name not in declared:
                errors.append(f"{where}: Lean name {name} not declared in formal/core or examples")
        for ref in card.get("references", []):
            if ref.get("key") not in bib:
                errors.append(f"{where}: reference {ref.get('key')} not in references.bib")
            if ref.get("relation") not in RELATIONS:
                errors.append(f"{where}: relation {ref.get('relation')} not in {sorted(RELATIONS)}")

    implies: dict[str, list[tuple[str, list[str]]]] = {}
    for pid, (path, card, _, _) in prims.items():
        where = str(path.relative_to(ROOT))
        generated = pid in gen
        if generated:
            where += f" [{pid}]"
        if not check_fields("generated" if generated else "primitive", where, card, errors):
            continue
        if card["id"] != pid:
            errors.append(f"{where}: id {card['id']} differs from the file name")
        folder = path.parent.parent.name if generated else path.parent.name
        if card["axis"] not in AXES or folder != card["axis"]:
            errors.append(f"{where}: axis {card['axis']} must be one of {AXES} and match its folder")
        spans = card.get("spans")
        if card["axis"] == "joint" and not (isinstance(spans, list) and len(set(spans)) >= 2
                                            and set(spans) <= set(SIX_AXES)):
            errors.append(f"{where}: a joint primitive lists the two or more axes it spans "
                          f"(spans, from {SIX_AXES})")
        if card["axis"] != "joint" and spans is not None:
            errors.append(f"{where}: only joint primitives have spans")
        if generated and (card["generated"] is not True or not card["family"].startswith(card["source"] + "-")):
            errors.append(f"{where}: a generated card has generated = true and family <source>-<family>")
        if card.get("twin") and card["twin"] not in prims:
            errors.append(f"{where}: twin {card['twin']} is not a card")
        if card["status"] not in PRIMITIVE_STATUS:
            errors.append(f"{where}: status {card['status']} not in {sorted(PRIMITIVE_STATUS)}")
        if card["status"] in {"defined", "informal"} and not card["lean"]:
            errors.append(f"{where}: a {card['status']} primitive names its Lean declaration")
        if card["status"] == "planned" and card["lean"]:
            errors.append(f"{where}: a planned primitive has no Lean declaration yet")
        if card["status"] == "defined" and not card["lean"][0].startswith("OpenTheory.Assumptions."):
            errors.append(f"{where}: a defined primitive's first Lean name is in formal/core/Assumptions")
        implies[pid] = []
        src_lean = card["lean"][0] if card["lean"] else ""
        for imp in card.get("implies", []):
            if is_unconditional_edge(src_lean, imp, index, generated):
                implies[pid].append((imp.get("id"), imp.get("with", [])))
            for p in [imp.get("id")] + imp.get("with", []):
                if p not in prims:
                    errors.append(f"{where}: implication names unknown primitive {p}")
            if imp.get("lean") not in declared:
                errors.append(f"{where}: implication lemma {imp.get('lean')} not declared")
        spec = card.get("specializes")
        if spec:
            if spec not in prims:
                errors.append(f"{where}: specializes unknown primitive {spec}")
            elif prims[spec][1] and card["lean"] and prims[spec][1]["lean"]:
                body = index.get(card["lean"][0], ("", ""))[1]
                generator = prims[spec][1]["lean"][0].split(".")[-1]
                if not re.search(rf"\b{re.escape(generator)}\b", body):
                    errors.append(f"{where}: specializes {spec}, but the definition of "
                                  f"{card['lean'][0]} does not use {generator}")
        check_common(where, card, card["lean"])

    coverage = check_generated(prims, gen, declared, errors)
    laws = mathlib_laws()
    if laws is None:
        print(f"[WARN] {MATHLIB_LAWS.relative_to(ROOT)} not found (run lake build): Mathlib coverage not checked")
    else:
        # an independent scan of the Mathlib sources, against the enumerator's cases
        covered = {r["key"].rsplit(".", 1)[-1] for r in coverage
                   if r["source"] == "law" and r["status"] in {"generated", "carded"}}
        for law in laws:
            if law not in covered:
                errors.append(f"Mathlib law {law} (Probability/Distributions) is neither generated "
                              f"nor carded (tools/atlas/coverage.json)")

    for iid, (path, card, _, _) in insts.items():
        where = str(path.relative_to(ROOT))
        if not check_fields("instance", where, card, errors):
            continue
        if card["kind"] not in INSTANCE_KINDS:
            errors.append(f"{where}: kind {card['kind']} not in {INSTANCE_KINDS}")
        for axis, ids in card["fixes"].items():
            if axis not in WORLD:
                errors.append(f"{where}: an instance fixes only {sorted(WORLD)}, not {axis}")
            for p in ids:
                if p not in prims:
                    errors.append(f"{where}: unknown primitive {p}")
                elif prims[p][1] and prims[p][1]["axis"] != axis:
                    errors.append(f"{where}: {p} is a {prims[p][1]['axis']} primitive, listed under {axis}")
        for axis in card["unknown"]:
            if axis not in WORLD or axis in card["fixes"]:
                errors.append(f"{where}: unknown axis {axis} must be a world axis it does not fix")
        if card["kind"] != "real-world" and not card["lean"]:
            errors.append(f"{where}: a mathematical instance names its Lean region")
        for name in card["facts"]:
            if index.get(name, ("",))[0] not in {"theorem", "lemma"}:
                errors.append(f"{where}: fact {name} is not a theorem in formal/core")
        for ev in card["evidence"]:  # a path here, or a link (experiments live in open-theory-research)
            if not ev.startswith("https://") and not (ROOT / ev).exists():
                errors.append(f"{where}: evidence path {ev} does not exist")
        check_common(where, card, card["lean"] + card["facts"])

    for tid, (path, card, _, _) in thms.items():
        where = str(path.relative_to(ROOT))
        if not check_fields("theorem", where, card, errors):
            continue
        if card["quantity"] not in QUANTITIES:
            errors.append(f"{where}: quantity {card['quantity']} not in {list(QUANTITIES)}")
        if card["modality"] not in MODALITIES:
            errors.append(f"{where}: modality {card['modality']} not in {MODALITIES}")
        if card["status"] not in THEOREM_STATUS:
            errors.append(f"{where}: status {card['status']} not in {sorted(THEOREM_STATUS)}")
        if card["status"] in {"proved", "sorry"} and not card["lean"]:
            errors.append(f"{where}: a {card['status']} theorem names its Lean declaration")
        if card["status"] == "open" and not card["references"]:
            errors.append(f"{where}: an open theorem names the source that poses it (references)")
        if card["region_lean"] not in REGION_LEAN:
            errors.append(f"{where}: region_lean {card['region_lean']} not in {sorted(REGION_LEAN)}")
        for p in card["region"]:
            if p not in prims:
                errors.append(f"{where}: unknown primitive {p}")
        if card["region_lean"] == "statement":
            text = " ".join(statement(index.get(n, ("", ""))[1]) for n in card["lean"])
            for p in card["region"]:
                names = [n.split(".")[-1] for n in prims.get(p, (None, {"lean": []}))[1]["lean"]]
                if names and not any(re.search(rf"\b{re.escape(n)}\b", text) for n in names):
                    errors.append(f"{where}: region says {p} is in the statement, but no Lean "
                                  f"statement of {card['lean']} mentions {names}")
        check_common(where, card, card["lean"])

    for bid, (path, card, _, _) in bridge.items():
        where = str(path.relative_to(ROOT))
        if not check_fields("bridge", where, card, errors):
            continue
        if card["id"] != bid or not bid.startswith("bridge-"):
            errors.append(f"{where}: id {card['id']} must start with bridge- and match the file name")
        if card["kind"] not in BRIDGE_KINDS:
            errors.append(f"{where}: kind {card['kind']} not in {BRIDGE_KINDS}")
        if card["axis"] not in AXES:
            errors.append(f"{where}: axis {card['axis']} not in {AXES}")
        if card["status"] not in BRIDGE_STATUS:
            errors.append(f"{where}: status {card['status']} not in {sorted(BRIDGE_STATUS)}")
        if card["status"] in {"proved", "open"} and not card["lean"]:
            errors.append(f"{where}: a {card['status']} bridge card names its Lean declarations")
        if "access" in card:
            if card["access"] not in ACCESS:
                errors.append(f"{where}: access {card['access']} not in {ACCESS}")
        elif card["kind"] in {"local-to-global", "tester", "limit"} and card.get("primitives"):
            errors.append(
                f"{where}: access is required on {card['kind']} cards with non-empty primitives"
            )
        for p in card.get("primitives", []):
            if p not in prims:
                errors.append(f"{where}: unknown primitive {p}")
        if "against" in card and card["kind"] not in {"tester", "limit"}:
            errors.append(f"{where}: against is only allowed on tester and limit cards")
        for p in card.get("against", []):
            if p not in prims:
                errors.append(f"{where}: unknown against primitive {p}")
        if "downward" in card:
            if card["kind"] != "limit":
                errors.append(f"{where}: downward is only allowed on limit cards")
            if not isinstance(card["downward"], bool):
                errors.append(f"{where}: downward must be a boolean")
        if card.get("check") and card["check"] not in declared:
            errors.append(f"{where}: check {card['check']} not declared in formal/core")
        check_common(where, card, card["lean"])

    specs = {c["id"] for c in spec_claim_entries()}
    for cid, (path, card, _, _) in certificate_cards().items():
        where = str(path.relative_to(ROOT))
        if not check_fields("certificate", where, card, errors):
            continue
        if card["id"] != cid:
            errors.append(f"{where}: id {card['id']} differs from the file name")
        if "theorem" not in card and "spec" not in card:
            errors.append(f"{where}: a certificate names the theorem card or spec claim it instantiates")
        if "theorem" in card and card["theorem"] not in thms:
            errors.append(f"{where}: theorem {card['theorem']} is not a theorem card")
        if "spec" in card and card["spec"] not in specs:
            errors.append(f"{where}: spec {card['spec']} is not a claim of specs/claims")
        if card["status"] not in CERTIFICATE_STATUS:
            errors.append(f"{where}: status {card['status']} not in {sorted(CERTIFICATE_STATUS)}")
        if not card["lean"]:
            errors.append(f"{where}: a certificate names the Lean declarations that check it")
        if not (ROOT / card["artifact"]).exists():
            errors.append(f"{where}: artifact {card['artifact']} does not exist")
        check_common(where, card, card["lean"])

    if errors:
        for e in errors:
            print(f"[ERROR] {e}")
        return 1

    data = atlas_data(prims, insts, thms, implies, gen, bridge)
    triage_gaps(data, errors)
    data["literature"] = literature(prims, thms, bib, errors)
    programme_outputs = {}
    try:
        programme = module(TOOLS / "programme.py")
        agenda = programme.load(PROGRAMME, prims, thms, data["literature"])
        programme_outputs = programme.render(agenda, prims, ATLAS)
        programme_outputs["map.json"] = dump_json(agenda)
    except (OSError, ValueError) as exc:
        errors.append(f"atlas/programme: {exc}")
    new_json = dump_json(data)
    new_map = render_map(prims, insts, thms, implies, gen, coverage, bridge, data)
    if errors:
        for e in errors:
            print(f"[ERROR] {e}")
        return 1
    if "--write" in sys.argv:
        for name, rendered in programme_outputs.items():
            (PROGRAMME / name).write_text(rendered, encoding="utf-8")
        MAP.write_text(new_map, encoding="utf-8")
        JSON_OUT.write_text(new_json, encoding="utf-8")
        print(f"[OK] wrote {MAP.relative_to(ROOT)} and {JSON_OUT.relative_to(ROOT)}")
        return 0
    stale = []
    for name, rendered in programme_outputs.items():
        path = PROGRAMME / name
        if not path.exists() or path.read_text(encoding="utf-8") != rendered:
            stale.append(str(path.relative_to(ROOT)))
    if not MAP.exists() or MAP.read_text(encoding="utf-8") != new_map:
        stale.append(str(MAP.relative_to(ROOT)))
    if not JSON_OUT.exists() or JSON_OUT.read_text(encoding="utf-8") != new_json:
        stale.append(str(JSON_OUT.relative_to(ROOT)))
    if stale:
        print(f"[ERROR] stale: {', '.join(stale)}; run check_atlas.py --write")
        return 1
    n_impl = sum(len(v) for k, v in implies.items() if k not in gen)
    n_gen_impl = sum(len(v) for k, v in implies.items() if k in gen)
    print(f"[OK] atlas: {len(prims) - len(gen)} primitives, {n_impl} relations, {len(insts)} "
          f"instances, {len(thms)} theorems, {len(bridge)} bridge cards; {len(gen)} generated "
          f"primitives, {n_gen_impl} "
          f"generated inclusions" + ("" if laws is None else f"; {len(laws)} Mathlib laws covered"))
    for src, row in coverage_table(coverage).items():
        print(f"[OK] coverage {src}: " + ", ".join(f"{k} {v}" for k, v in row.items()))
    return 0


def check_generated(prims, gen, declared, errors) -> list[dict]:
    """The generated files are those of the enumeration; every case found is covered."""
    generate = module(TOOLS / "generate.py")
    if not generate.ENUMERATION.exists():
        errors.append("tools/atlas/enumeration.json missing: run tools/atlas/generate.py")
        return []
    data = json.loads(generate.ENUMERATION.read_text(encoding="utf-8"))
    plan, files, _ = generate.render(data, generate.dropped_from_coverage())
    stale = sorted(str(p.relative_to(ROOT)) for p, t in files.items()
                   if not p.exists() or p.read_text(encoding="utf-8") != t)
    stale += sorted(str(p.relative_to(ROOT)) for p in generate.generated_paths() - set(files))
    if stale:
        errors.append(f"generated files differ from tools/atlas/enumeration.json ({len(stale)}: "
                      f"{', '.join(stale[:5])}{', …' if len(stale) > 5 else ''}); run "
                      f"tools/atlas/generate.py --no-enumerate --no-compile")
    gen_lean = {c["lean"][0] for _, c, _, _ in gen.values()}
    excl = tomllib.loads(EXCLUSIONS.read_text(encoding="utf-8")) if EXCLUSIONS.exists() else {}
    rules, cases = excl.get("rule", []), excl.get("case", [])
    used_rules, used_cases = set(), set()
    for i, r in enumerate(rules):
        if not r.get("why") or not r.get("source") or not r.get("reason"):
            errors.append(f"tools/atlas/exclusions.toml: rule {i + 1} needs source, reason and why")
    for i, c in enumerate(cases):
        if not c.get("why") or not c.get("source") or not c.get("key"):
            errors.append(f"tools/atlas/exclusions.toml: case {c.get('key')} needs source, key and why")
    for row in plan.cases:
        what = f"{row['source']} case {row['key']}" + (f" ({row['instance']})" if row["instance"] else "")
        if row["status"] == "generated":
            if row["name"] not in declared or row["name"] not in gen_lean:
                errors.append(f"{what}: generated {row['name']} has no declaration or no card")
            continue
        if row["status"] == "carded":
            if row.get("card") not in prims:
                errors.append(f"{what}: carded by {row.get('card')}, which is not a card")
            continue
        hit = [i for i, c in enumerate(cases) if c.get("source") == row["source"] and
               c.get("key") == row["key"] and c.get("instance", row["instance"]) == row["instance"]]
        hit_r = [i for i, r in enumerate(rules) if r.get("source") in (row["source"], "*") and
                 re.search(r.get("reason", "^$"), row["reason"])]
        if hit:
            used_cases.update(hit)
        elif hit_r:
            used_rules.add(hit_r[0])
        else:
            errors.append(f"{what} ({row['status']}: {row['reason'][:160]}) is neither generated "
                          f"nor excluded in tools/atlas/exclusions.toml")
    for i, r in enumerate(rules):
        if i not in used_rules:
            errors.append(f"tools/atlas/exclusions.toml: rule {r.get('reason')!r} matches no case")
    for i, c in enumerate(cases):
        if i not in used_cases:
            errors.append(f"tools/atlas/exclusions.toml: case {c.get('key')} is not an uncovered case")
    return plan.cases


def coverage_table(coverage: list[dict]) -> dict[str, dict[str, int]]:
    out: dict[str, dict[str, int]] = {}
    for r in coverage:
        row = out.setdefault(r["source"], {"found": 0, "generated": 0, "carded": 0, "skipped": 0,
                                           "failed": 0})
        row["found"] += 1
        row[r["status"]] = row.get(r["status"], 0) + 1
    return dict(sorted(out.items()))


def theorem_matrix(prims, thms, implies):
    """Classify every (primitive, quantity, modality) cell.

    Returns the closures, the cell symbols (●, ●ⁱ, ◐, ·) and, per cell, its state
    (covered / covered-informal / touched / open) with the covering and touching theorem ids.
    Empty-region theorems ("all settings") are excluded from cells.
    """
    clos = {pid: closure({pid}, implies) for pid in prims}
    by_qm: dict[tuple[str, str], list[tuple[str, dict, set[str], set[str]]]] = {
        (q, m): [] for q in QUANTITIES for m in MODALITIES
    }
    for tid, (_, card, _, _) in sorted(thms.items()):
        if not card["region"]:
            continue
        reg = set(card["region"])
        by_qm[(card["quantity"], card["modality"])].append((tid, card, reg, closure(reg, implies)))
    cells: dict[tuple[str, str, str], str] = {}
    detail: dict[tuple[str, str, str], dict] = {}
    for pid in prims:
        cp = clos[pid]
        for q in QUANTITIES:
            for m in MODALITIES:
                downward = m in DOWNWARD
                covering, touching, questions = [], [], []
                formal_cov = informal_cov = partial = False
                for tid, card, reg, reg_clos in by_qm[(q, m)]:
                    covers = (reg <= cp) if downward else (pid in reg_clos)
                    touches = (pid in reg_clos) if downward else (reg <= cp)
                    if card["status"] == "open":
                        # an open theorem is a question about the cell, not partial coverage
                        if covers:
                            questions.append(tid)
                        continue
                    if covers:
                        covering.append(tid)
                        if card["status"] != "proved":
                            partial = True
                        elif card["region_lean"] == "statement":
                            formal_cov = True
                        else:
                            informal_cov = True
                    elif touches:
                        touching.append(tid)
                        partial = True
                state = ("covered" if formal_cov else "covered-informal" if informal_cov
                         else "touched" if partial else "open")
                cells[(pid, q, m)] = CELL_SYMBOL[state]
                detail[(pid, q, m)] = {"state": state, "covering": covering, "touching": touching,
                                       **({"questions": questions} if questions else {})}
    return clos, cells, detail


def applies(inst_card: dict, thm_card: dict, prims, implies) -> bool:
    """Whether a theorem applies to an instance, through the world axes of its region.

    Upper bounds and universality pass down: the instance's world primitives imply the region's.
    Lower bounds pass up: the region's world primitives imply the instance's (its hard settings
    lie inside the instance), so a lower bound on all settings applies to no instance.
    """
    fixes = {p for ids in inst_card["fixes"].values() for p in ids}
    world = {r for r in thm_card["region"] if prims[r][1]["axis"] in WORLD}
    if thm_card["modality"] in DOWNWARD:
        return world <= closure(fixes, implies)
    return bool(world) and fixes <= closure(world, implies)


def bridge_matrix(prims, gen, bridge, clos, link):
    """For each hand-written world primitive and access model, compute
    (testable, untestable, status)."""
    proved_pos = [
        (bid, path, card) for bid, (path, card, _, _) in sorted(bridge.items())
        if card["status"] == "proved" and card["kind"] in {"local-to-global", "tester"}
    ]
    proved_lim = [
        (bid, path, card) for bid, (path, card, _, _) in sorted(bridge.items())
        if card["status"] == "proved" and card["kind"] == "limit"
    ]

    def fmt_pos(bid: str, path: Path, bcard: dict, via_samples: bool = False) -> str:
        parts = ["via samples"] if via_samples else []
        against = bcard.get("against", [])
        if against:
            parts.append("against " + ", ".join(f"`{a}`" for a in against))
        return f"{link(bid, path)} ({', '.join(parts)})" if parts else link(bid, path)

    def fmt_lim(
        bid: str, path: Path, bcard: dict, via: list[str], via_queries: bool = False
    ) -> str:
        parts = ["via queries"] if via_queries else []
        if via:
            parts.append("via " + ", ".join(f"`{q}`" for q in via))
        against = bcard.get("against", [])
        if against:
            parts.append("against " + ", ".join(f"`{a}`" for a in against))
        return f"{link(bid, path)} ({', '.join(parts)})" if parts else link(bid, path)

    def lim_hit(pid: str, bcard: dict) -> tuple[bool, list[str]]:
        bprims = bcard.get("primitives", [])
        if pid in bprims:
            return True, []
        if bcard.get("downward"):
            via = [q for q in bprims if q in clos[pid]]
            if via:
                return True, via
        return False, []

    rows: dict[str, dict[str, tuple[list[str], list[str], str]]] = {}
    raw: dict[str, dict[str, dict]] = {}
    for pid, (_, card, _, _) in prims.items():
        if pid in gen or card["axis"] not in WORLD:
            continue
        by_acc: dict[str, tuple[list[str], list[str], str]] = {}
        raw[pid] = {}
        for acc in ACCESS:
            pos = [(bid, path, bcard, False) for bid, path, bcard in proved_pos
                   if bcard.get("access") == acc and pid in bcard.get("primitives", [])]
            if acc == "queries":
                pos += [(bid, path, bcard, True) for bid, path, bcard in proved_pos
                        if bcard.get("access") == "samples" and pid in bcard.get("primitives", [])]
            neg = []
            for bid, path, bcard in proved_lim:
                if bcard.get("access") == acc:
                    hit, via = lim_hit(pid, bcard)
                    if hit:
                        neg.append((bid, path, bcard, via, False))
            if acc == "samples":
                for bid, path, bcard in proved_lim:
                    if bcard.get("access") == "queries":
                        hit, via = lim_hit(pid, bcard)
                        if hit:
                            neg.append((bid, path, bcard, via, True))
            testable = [fmt_pos(bid, path, bcard, via_samples=v) for bid, path, bcard, v in pos]
            untestable = [fmt_lim(bid, path, bcard, via, via_queries=v)
                          for bid, path, bcard, via, v in neg]
            status = ("split" if pos and neg else "testable" if pos
                      else "untestable" if neg else "open")
            by_acc[acc] = (testable, untestable, status)
            raw[pid][acc] = {
                "status": status,
                "testable": [{"card": bid, "via_samples": v, "against": bcard.get("against", [])}
                             for bid, _, bcard, v in pos],
                "untestable": [{"card": bid, "via": via, "via_queries": v,
                                "against": bcard.get("against", [])}
                               for bid, _, bcard, via, v in neg],
            }
        rows[pid] = by_acc
    return rows, raw


def card_lean_names(card: dict) -> set[str]:
    names = set(card.get("lean", [])) | set(card.get("facts", []))
    names |= {e["lean"] for e in card.get("implies", []) if isinstance(e, dict) and e.get("lean")}
    if card.get("check"):
        names.add(card["check"])
    return names


def certificate_cards() -> dict[str, tuple[Path, dict, str, str]]:
    """atlas/certificates/<id>.md: a guarantee about one saved artifact (a trained network, a
    committed pool), checked after the fact, instantiating a theorem card or a spec claim."""
    return cards(CERTIFICATES) if CERTIFICATES.exists() else {}


def spec_claim_entries() -> list[dict]:
    """Spec claims covering formal/core/Specs/.

    Reads `specs/claims/*.md` if present locally; otherwise reads the Lean-certified
    `spec_claims[]` manifest entries in `atlas/graph.json` (`Specs/Generative/SpecClaimsManifest.lean`),
    since the `specs/` registry itself lives in `open-theory-verifier`.
    """
    local_dir = ROOT / "specs" / "claims"
    if local_dir.is_dir():
        out = []
        for path in sorted(local_dir.glob("*.md")):
            card, _, _ = read_card(path)
            if card:
                out.append({
                    "id": card["id"],
                    "lean": list(card.get("lean", [])),
                    "sound": list(card.get("sound", [])),
                })
        return out
    graph_path = ROOT / "atlas" / "graph.json"
    if graph_path.is_file():
        data = json.loads(graph_path.read_text(encoding="utf-8"))
        return [
            {
                "id": c["id"],
                "lean": list(c.get("lean_decls", [])),
                "sound": list(c.get("sound_lean_decls", [])),
            }
            for c in data.get("spec_claims", [])
            if isinstance(c, dict) and c.get("id")
        ]
    return []


def gap_key(kind: str, row: dict) -> tuple:
    return {"empty_pairs": lambda r: (r["quantity"], r["modality"]),
            "instance_pairs": lambda r: (r["instance"], r["quantity"], r["modality"]),
            "unmatched_upper": lambda r: (r["theorem"],),
            "unmatched_lower": lambda r: (r["theorem"],)}[kind](row)


def triage_gaps(data: dict, errors: list[str]) -> None:
    """atlas/gaps.toml: the gaps that are not questions, each with a reason.

    Every gap of GAP_KINDS is then addressed (an open theorem would close it: `questions`),
    dismissed (`dismissed`, the reason) or untriaged. A dismissal that matches no current gap,
    or a gap both addressed and dismissed, is an error: the reason no longer applies."""
    raw = tomllib.loads(GAPS.read_text(encoding="utf-8")) if GAPS.exists() else {}
    where = str(GAPS.relative_to(ROOT))
    g = data["gaps"]
    for i, d in enumerate(raw.get("dismiss", [])):
        kind, why = d.get("gap"), d.get("why", "").strip()
        at = f"{where}: dismiss #{i + 1} ({kind})"
        if kind not in TRIAGE_KINDS:
            errors.append(f"{at}: gap must be one of {TRIAGE_KINDS}")
            continue
        if not why:
            errors.append(f"{at}: says why the gap is not a question")
        fields = {k: v for k, v in d.items() if k not in {"gap", "why"}}
        hits = [r for r in g[kind] if all(r.get(k) == v for k, v in fields.items())]
        if not hits:
            errors.append(f"{at}: matches no current gap {fields}; remove it")
        for r in hits:
            if r.get("questions"):
                errors.append(f"{at}: {gap_key(kind, r)} is addressed by {r['questions']}, not dismissed")
            elif "dismissed" in r:
                errors.append(f"{at}: {gap_key(kind, r)} is already dismissed")
            else:
                r["dismissed"] = why
    rows = [r for kind in GAP_KINDS for r in g[kind]]
    data["summary"]["gaps"] = {
        "total": len(rows),
        "addressed": sum(1 for r in rows if r.get("questions")),
        "dismissed": sum(1 for r in rows if "dismissed" in r),
        "untriaged": sum(1 for r in rows if not r.get("questions") and "dismissed" not in r),
    }


def literature(prims, thms, bib: set[str], errors: list[str]) -> dict:
    """atlas/literature/: reference sets of deep-learning-theory results and open problems, each
    filed as fitting the frame (region × quantity × modality), not fitting it (with the missing
    piece, a `need` of atlas/literature/needs.toml), or outside the subject (with a reason).
    Returns the fit rates, the needs (the frame changes the misfits ask for) and the entries."""
    if not LITERATURE.exists():
        return {}
    nwhere = str(NEEDS.relative_to(ROOT))
    needs = {}
    for n in tomllib.loads(NEEDS.read_text(encoding="utf-8")).get("need", []):
        if n.get("kind") not in MISFIT_KINDS:
            errors.append(f"{nwhere}: need {n.get('id')}: kind must be one of {MISFIT_KINDS}")
        if not n.get("text", "").strip():
            errors.append(f"{nwhere}: need {n.get('id')}: text says what is missing")
        if n.get("id") in needs:
            errors.append(f"{nwhere}: need {n.get('id')} defined twice")
        needs[n.get("id")] = n

    def link_ok(item: dict, at: str) -> bool:
        if "key" in item and item["key"] not in bib:
            errors.append(f"{at}: reference {item['key']} not in references.bib")
        if "url" in item and not str(item["url"]).startswith("https://"):
            errors.append(f"{at}: url must be https")
        return "key" in item or "url" in item

    sources, entries, used = [], [], {nid: [] for nid in needs}
    for path in sorted(LITERATURE.glob("*.toml")):
        if path == NEEDS:
            continue
        sid, where = path.stem, str(path.relative_to(ROOT))
        raw = tomllib.loads(path.read_text(encoding="utf-8"))
        src = raw.get("source", {})
        for f in ("title", "scope"):
            if not str(src.get(f, "")).strip():
                errors.append(f"{where}: [source] needs {f}")
        src_link = link_ok(src, f"{where} [source]")
        ids: set[str] = set()
        counts = {"results": 0, "fits": 0, "misfits": {k: 0 for k in MISFIT_KINDS}, "outside": 0}
        for r in raw.get("result", []):
            rid = r.get("id", "?")
            at = f"{where}: {rid}"
            if rid in ids:
                errors.append(f"{at}: id used twice")
            ids.add(rid)
            for f in ("where", "claim"):
                if not str(r.get(f, "")).strip():
                    errors.append(f"{at}: needs {f}")
            if not link_ok(r, at) and not src_link:
                errors.append(f"{at}: needs a key or url (or one on [source])")
            outcomes = [o for o in ("quantity", "misfit", "outside") if o in r]
            if len(outcomes) != 1:
                errors.append(f"{at}: exactly one of quantity (fits), misfit, outside")
                continue
            entry = {"source": sid, "id": rid}
            counts["results"] += 1
            if "quantity" in r:
                counts["fits"] += 1
                if r["quantity"] not in QUANTITIES:
                    errors.append(f"{at}: quantity {r['quantity']} not in {list(QUANTITIES)}")
                if r.get("modality") not in MODALITIES:
                    errors.append(f"{at}: modality {r.get('modality')} not in {MODALITIES}")
                for pid in r.get("region", []):
                    if pid not in prims:
                        errors.append(f"{at}: unknown primitive {pid}")
                entry.update(outcome="fits", quantity=r["quantity"], modality=r.get("modality"),
                             region=r.get("region", []))
                if "card" in r:
                    card = thms.get(r["card"], (None, None))[1]
                    if card is None:
                        errors.append(f"{at}: card {r['card']} is not a theorem card")
                    elif (card["quantity"], card["modality"]) != (r["quantity"], r.get("modality")):
                        errors.append(f"{at}: card {r['card']} is {card['quantity']} "
                                      f"{card['modality']}, the entry {r['quantity']} {r.get('modality')}")
                    entry["card"] = r["card"]
            elif "misfit" in r:
                kind, need = r["misfit"], r.get("need")
                if kind not in MISFIT_KINDS:
                    errors.append(f"{at}: misfit {kind} not in {MISFIT_KINDS}")
                elif need not in needs:
                    errors.append(f"{at}: need {need} not in {nwhere}")
                elif needs[need]["kind"] != kind:
                    errors.append(f"{at}: need {need} is a missing {needs[need]['kind']}, not {kind}")
                else:
                    counts["misfits"][kind] += 1
                    used[need].append(f"{sid}/{rid}")
                entry.update(outcome="misfit", misfit=kind, need=need)
            else:
                counts["outside"] += 1
                if not str(r["outside"]).strip():
                    errors.append(f"{at}: outside says why")
                entry.update(outcome="outside")
            if "problem" in r:
                if r["problem"] not in PROBLEM_STATUS:
                    errors.append(f"{at}: problem {r['problem']} not in {PROBLEM_STATUS}")
                by = r.get("resolved_by", [])
                if r["problem"] != "open" and not by:
                    errors.append(f"{at}: a {r['problem']} problem names resolved_by")
                for b in by:
                    if not link_ok(b, f"{at} resolved_by"):
                        errors.append(f"{at}: resolved_by entries need a key or url")
                card = thms.get(r.get("card"), (None, None))[1]
                # a partly resolved problem keeps an open card: what remains is still open
                if card is not None and (card["status"] == "open") != (r["problem"] in {"open", "partial"}):
                    errors.append(f"{at}: problem is {r['problem']}, card {r['card']} is {card['status']}")
                entry["problem"] = r["problem"]
            entries.append(entry)
        decided = counts["fits"] + sum(counts["misfits"].values())
        sources.append({"id": sid, "title": src.get("title", ""), "scope": src.get("scope", ""),
                        **counts, "fit_rate": round(counts["fits"] / decided, 3) if decided else None})
    for nid, n in needs.items():
        if not used[nid]:
            errors.append(f"{nwhere}: need {nid} is used by no entry; remove it")
    total = {"results": sum(x["results"] for x in sources), "fits": sum(x["fits"] for x in sources),
             "misfits": {k: sum(x["misfits"][k] for x in sources) for k in MISFIT_KINDS},
             "outside": sum(x["outside"] for x in sources)}
    decided = total["fits"] + sum(total["misfits"].values())
    total["fit_rate"] = round(total["fits"] / decided, 3) if decided else None
    named = {e["card"] for e in entries if "card" in e}
    for tid, (path, card, _, _) in thms.items():
        if card["status"] == "open" and tid not in named and not any(
                ref.get("relation") == "poses" for ref in card["references"]):
            errors.append(f"{path.relative_to(ROOT)}: an open theorem is named by a literature "
                          f"entry or cites the source that poses it (relation poses)")
    probs = [e for e in entries if "problem" in e]
    return {
        "sources": sources,
        "total": total,
        "needs": [{"id": nid, "kind": n["kind"], "text": n["text"].strip(), "results": used[nid]}
                  for nid, n in sorted(needs.items(), key=lambda kv: (-len(used[kv[0]]), kv[0]))],
        "problems": {**{st: sum(1 for e in probs if e["problem"] == st) for st in PROBLEM_STATUS},
                     "open_fitting_uncarded": [f"{e['source']}/{e['id']}" for e in probs
                                               if e["problem"] == "open" and e["outcome"] == "fits"
                                               and "card" not in e]},
        "entries": entries,
    }


def dump_json(data: dict) -> str:
    """JSON with one record per line inside lists, so that diffs stay readable."""
    def dump(v, depth: int) -> str:
        pad = " " * depth
        if isinstance(v, dict) and depth < 2:
            items = [f'{pad} {json.dumps(k)}: {dump(x, depth + 1)}' for k, x in v.items()]
            return "{\n" + ",\n".join(items) + "\n" + pad + "}"
        if isinstance(v, list) and v and isinstance(v[0], dict):
            items = [f"{pad} {json.dumps(x, ensure_ascii=False)}" for x in v]
            return "[\n" + ",\n".join(items) + "\n" + pad + "]"
        return json.dumps(v, ensure_ascii=False)
    return dump(data, 0) + "\n"


def atlas_data(prims, insts, thms, implies, gen, bridge) -> dict:
    """Everything map.md shows, machine-readable (atlas/atlas.json), so consumers never
    reimplement the closure, modality and access rules."""
    hand = sorted(pid for pid in prims if pid not in gen)
    clos, _, detail = theorem_matrix(prims, thms, implies)
    _, braw = bridge_matrix(prims, gen, bridge, clos, lambda cid, path: cid)
    pairs = [(q, m) for q in QUANTITIES for m in MODALITIES]
    cells = [{"primitive": pid, "axis": prims[pid][1]["axis"], "quantity": q, "modality": m,
              **detail[(pid, q, m)]} for pid in hand for q, m in pairs]
    theorems = [{"id": tid, "quantity": c["quantity"], "modality": c["modality"],
                 "status": c["status"], "region": c["region"], "region_lean": c["region_lean"]}
                for tid, (_, c, _, _) in sorted(thms.items())]
    # Gaps count established theorems (proved, sorry, published). An open theorem names a gap,
    # it does not fill one: it is listed under `questions`.
    known = {tid: c for tid, (_, c, _, _) in thms.items() if c["status"] != "open"}
    asked = {tid: c for tid, (_, c, _, _) in thms.items() if c["status"] == "open"}

    def applying(group: dict, icard: dict, q: str, m: str) -> list[str]:
        return [tid for tid, t in sorted(group.items())
                if t["quantity"] == q and t["modality"] == m and applies(icard, t, prims, implies)]

    instances = []
    for iid, (_, icard, _, _) in sorted(insts.items()):
        for q, m in pairs:
            row = {"instance": iid, "quantity": q, "modality": m,
                   "theorems": applying(known, icard, q, m)}
            if applying(asked, icard, q, m):
                row["questions"] = applying(asked, icard, q, m)
            instances.append(row)
    bridge_rows = [{"primitive": pid, "axis": prims[pid][1]["axis"], "access": acc, **braw[pid][acc]}
                   for pid in sorted(braw) for acc in ACCESS]
    matched, unmatched_upper, unmatched_lower = [], [], []

    def side(group: dict, q: str, m: str) -> list[tuple[str, set[str]]]:
        # theorems on all settings are kept apart, as in the cells
        return [(tid, set(c["region"])) for tid, c in sorted(group.items())
                if c["quantity"] == q and c["modality"] == m and c["region"]]

    for q in QUANTITIES:
        ups, lows = side(known, q, "upper"), side(known, q, "lower")
        for u, ru in ups:
            for l, rl in lows:
                if ru <= closure(rl, implies):
                    matched.append({"quantity": q, "upper": u, "lower": l})
        for u, ru in ups:
            if not any(x["upper"] == u for x in matched):
                row = {"quantity": q, "theorem": u}
                ask = [l for l, rl in side(asked, q, "lower") if ru <= closure(rl, implies)]
                unmatched_upper.append({**row, "questions": ask} if ask else row)
        for l, rl in lows:
            if not any(x["lower"] == l for x in matched):
                row = {"quantity": q, "theorem": l}
                ask = [u for u, ru in side(asked, q, "upper") if ru <= closure(rl, implies)]
                unmatched_lower.append({**row, "questions": ask} if ask else row)
    open_cards = ([{"id": tid, "part": "theorem", "status": c["status"]}
                   for tid, (_, c, _, _) in sorted(thms.items()) if c["status"] != "proved"]
                  + [{"id": bid, "part": "bridge", "status": c["status"]}
                     for bid, (_, c, _, _) in sorted(bridge.items()) if c["status"] != "proved"])
    count = lambda st: sum(1 for c in cells if c["state"] == st)
    return {
        "generated_by": "tests/regression/check_atlas.py --write",
        "quantities": QUANTITIES, "modalities": MODALITIES, "downward": sorted(DOWNWARD),
        "access": ACCESS, "cell_states": list(CELL_SYMBOL),
        "summary": {
            "primitives": len(hand), "generated_primitives": len(gen),
            "instances": len(insts), "theorems": len(thms), "bridge_cards": len(bridge),
            "cells": {st: count(st) for st in CELL_SYMBOL},
            "pairs_with_a_theorem": sum(1 for q, m in pairs if any(
                t["quantity"] == q and t["modality"] == m for t in known.values())),
            "open_theorems": len(asked),
            "world_primitives": len(braw),
            "bridge_known": {acc: sum(1 for r in braw.values() if r[acc]["status"] != "open")
                             for acc in ACCESS},
        },
        "certificates": [{"id": cid, "claim": c["claim"], "artifact": c["artifact"],
                          "assumes": c["assumes"], "status": c["status"],
                          **{k: c[k] for k in ("theorem", "spec") if k in c}}
                         for cid, (_, c, _, _) in sorted(certificate_cards().items())],
        "theorems": theorems,
        "all_settings": [t["id"] for t in theorems if not t["region"]],
        "cells": cells,
        "instances": instances,
        "bridge": bridge_rows,
        "gaps": {
            "empty_pairs": [
                {"quantity": q, "modality": m,
                 **({"questions": ask} if (ask := sorted(
                     tid for tid, t in asked.items() if t["quantity"] == q and t["modality"] == m))
                    else {})}
                for q, m in pairs
                if not any(t["quantity"] == q and t["modality"] == m for t in known.values())],
            "instance_pairs": [{"instance": r["instance"], "quantity": r["quantity"],
                                "modality": r["modality"],
                                **({"questions": r["questions"]} if r.get("questions") else {})}
                               for r in instances if not r["theorems"]],
            "matched_bounds": matched,
            "unmatched_upper": unmatched_upper,
            "unmatched_lower": unmatched_lower,
            "open_cards": open_cards,
        },
    }


def render_questions(data: dict, insts, thms, link) -> list[str]:
    """Part IV: the open questions, from the gap views of atlas.json."""
    g = data["gaps"]
    tl = lambda tid: link(tid, thms[tid][0])
    def mark(r: dict) -> str:
        if r.get("questions"):
            return " (asked: " + ", ".join(tl(t) for t in r["questions"]) + ")"
        if "dismissed" in r:
            return " (dismissed: " + r["dismissed"] + ")"
        return ""

    by_inst: dict[str, list[str]] = {}
    for r in g["instance_pairs"]:
        by_inst.setdefault(r["instance"], []).append(f"{r['quantity']} {r['modality']}{mark(r)}")
    out = [
        "", "## IV. Open questions", "",
        "The units of open work, as opposed to the cells of II.2 and III.2, which index coverage.",
        "Machine-readable: [atlas.json](atlas.json) (`gaps`).", "",
        "Gaps count established theorems (proved, sorry, published). An open theorem does not fill a",
        "gap: it is listed as *asked* on the gap it would close. A gap that is not a question is",
        "*dismissed* with a reason in [gaps.toml](gaps.toml). "
        + "Triage: {total} gaps, {addressed} asked, {dismissed} dismissed, {untriaged} untriaged.".format(
            **data["summary"]["gaps"]),
        "",
        "**Empty (quantity, modality) pairs.** "
        + (", ".join(f"{r['quantity']} {r['modality']}{mark(r)}" for r in g["empty_pairs"]) or "none") + ".",
        "",
        "**Instances × (quantity, modality) with no theorem that applies.**", "",
    ]
    for iid in sorted(by_inst):
        out.append(f"- {link(iid, insts[iid][0])}: " + ", ".join(by_inst[iid]) + ".")
    out += [
        "",
        "**Unmatched bounds.** An upper theorem on `R` and a lower theorem on `R'` of the same",
        "quantity are *matched* when `R ⊆ C(R')`: the region of `R'` lies inside that of `R`, so",
        "both bounds hold on both regions. Matching says both directions are proved on a common",
        "family, not that the rates agree. Theorems on all settings are left out, as in II.2.",
        "",
        "- Matched: " + (", ".join(f"{tl(x['upper'])} ↔ {tl(x['lower'])} ({x['quantity']})"
                                   for x in g["matched_bounds"]) or "none") + ".",
        "- Upper bounds with no matching lower bound: "
        + (", ".join(f"{tl(x['theorem'])} ({x['quantity']}){mark(x)}" for x in g["unmatched_upper"]) or "none") + ".",
        "- Lower bounds with no matching upper bound: "
        + (", ".join(f"{tl(x['theorem'])} ({x['quantity']}){mark(x)}" for x in g["unmatched_lower"]) or "none") + ".",
        "",
        "**Cards not proved** (open, sorry or published): "
        + (", ".join(f"`{c['id']}` ({c['status']})" for c in g["open_cards"]) or "none") + ".",
        "",
    ]
    return out


def render_literature(lit: dict, thms, link) -> list[str]:
    """Part V: how much of a reference literature the frame can state, and what it is missing."""
    if not lit:
        return []
    pct = lambda x: "–" if x is None else f"{round(100 * x)}%"
    out = [
        "", "## V. Literature", "",
        "Reference sets of deep-learning-theory results and open problems ([literature/](literature/)),",
        "each filed as fitting the frame (a region, a quantity and a modality), not fitting it (with",
        "what is missing), or outside the subject. The fit rate is fits / (fits + misfits).",
        "Machine-readable: [atlas.json](atlas.json) (`literature`).", "",
        "| Source | Filed | Fit | Misfit (setting, quantity, modality, primitive) | Outside | Fit rate |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for x in lit["sources"] + [{"id": "**total**", **lit["total"]}]:
        name = x["id"] if x["id"].startswith("**") else f"[{x['title']}](literature/{x['id']}.toml)"
        m = x["misfits"]
        out.append(f"| {name} | {x['results']} | {x['fits']} | {sum(m.values())} "
                   f"({m['setting']}, {m['quantity']}, {m['modality']}, {m['primitive']}) | "
                   f"{x['outside']} | {pct(x['fit_rate'])} |")
    out += ["", "**What the misfits ask of the frame** ([literature/needs.toml](literature/needs.toml)),",
            "most needed first:", ""]
    for n in lit["needs"]:
        out.append(f"- `{n['id']}` ({n['kind']}, {len(n['results'])}): " + " ".join(n["text"].split()))
    pr = lit["problems"]
    carded = sorted({e["card"] for e in lit["entries"] if e.get("problem") and "card" in e})
    out += ["", f"**Open problems filed:** {pr['open']} open, {pr['partial']} partly resolved, "
            f"{pr['resolved']} resolved. Theorem cards: "
            + (", ".join(link(c, thms[c][0]) for c in carded) or "none") + "."]
    if pr["open_fitting_uncarded"]:
        out.append("Open problems that fit the frame but have no card yet: "
                   + ", ".join(f"`{e}`" for e in pr["open_fitting_uncarded"]) + ".")
    return out


def render_map(prims, insts, thms, implies, gen, coverage, bridge, data) -> str:
    """atlas/map.md, in the three parts of the atlas: assumptions, theorems, bridge."""
    def link(cid: str, path: Path) -> str:
        return f"[`{cid}`]({path.relative_to(ATLAS).as_posix()})"

    by_axis = {a: {} for a in AXES}
    gen_axis = {a: {} for a in AXES}
    for pid, (path, card, title, _) in prims.items():
        (gen_axis if pid in gen else by_axis)[card["axis"]].setdefault(card["family"], []).append((pid, path, card))

    clos, cells, _ = theorem_matrix(prims, thms, implies)
    brows, _ = bridge_matrix(prims, gen, bridge, clos, link)

    hand_ids = [pid for pid in prims if pid not in gen]
    n_defined = sum(1 for pid in hand_ids if prims[pid][1]["status"] == "defined")
    n_formal = sum(1 for _, c, _, _ in thms.values() if c["region_lean"] == "statement")
    pairs = [(q, m) for q in QUANTITIES for m in MODALITIES]
    filled = sum(
        1 for q, m in pairs
        if any(c["quantity"] == q and c["modality"] == m for _, c, _, _ in thms.values())
    )
    total_cells = len(hand_ids) * len(pairs)
    n_covered_cells = sum(
        1 for pid in hand_ids for q, m in pairs if cells[(pid, q, m)] in {"●", "●ⁱ"}
    )
    n_open = sum(1 for _, c, _, _ in bridge.values() if c["status"] == "open")
    n_world = len(brows)
    n_world_known = {
        acc: sum(1 for row in brows.values() if row[acc][2] != "open")
        for acc in ACCESS
    }
    out = [
        "# Atlas",
        "",
        "Generated by `tests/regression/check_atlas.py --write` from the cards in `atlas/`. Do not",
        "edit by hand. The atlas is explained in [docs/atlas.md](../docs/atlas.md).",
        "",
        "The deep-learning research programme has a [scoped assumption map](programme/assumptions.md)",
        "and [exact theorem targets](programme/theorems.md), including conjectures.",
        "",
        "The atlas has three parts. The **assumption space** holds learning problems: a point is one",
        "`Assumptions.Setting`, a region is a set of points given by primitives on six axes. The",
        "**theorem space** holds guarantees: a theorem is one quantity and one modality on one",
        "region. The **bridge** says how to decide from samples or queries that a real task lies",
        "near a region, and what survives the move to that neighbourhood.",
        "",
        "| Part | Organized by | Size | Gaps |",
        "| --- | --- | --- | --- |",
        f"| [I. Assumptions](#i-assumption-space) | 6 axes | {len(hand_ids)} primitives ({n_defined} defined), "
        f"{len(gen)} generated, {len(insts)} instances | [I.4](#i4-gaps) |",
        f"| [II. Theorems](#ii-theorem-space) | {len(QUANTITIES)} quantities × {len(MODALITIES)} modalities | "
        f"{len(thms)} theorems ({n_formal} with the region in the statement), "
        f"{filled} of {len(pairs)} pairs, covered cells {n_covered_cells} of {total_cells} | [II.4](#ii4-gaps) |",
        f"| [III. Bridge](#iii-bridge) | {len(BRIDGE_KINDS)} kinds | {len(bridge)} cards ({n_open} open); "
        f"located or proved untestable: samples {n_world_known['samples']} of {n_world}, "
        f"queries {n_world_known['queries']} of {n_world} | [III.3](#iii3-gaps) |",
    ]
    out += render_assumptions(by_axis, gen_axis, gen, insts, implies, coverage, link)
    out += render_theorems(prims, insts, thms, implies, gen, by_axis, cells, link)
    out += render_bridge(bridge, by_axis, brows, link)
    out += render_certificates(thms, link)
    out += render_questions(data, insts, thms, link)
    out += render_literature(data.get("literature", {}), thms, link)
    out.append("")
    return "\n".join(out)


def render_assumptions(by_axis, gen_axis, gen, insts, implies, coverage, link) -> list[str]:
    """Part I: primitives by axis, instances, generated primitives, coverage, gaps."""
    mark = {"defined": "", "informal": " *(informal)*", "planned": " *(planned)*"}
    out = [
        "",
        "## I. Assumption space",
        "",
        "Primitive status: *defined* in `formal/core/Assumptions`, *informal* when only an older",
        "declaration expresses it, *planned* when it has no Lean yet. Each axis is built from",
        "generators that are parametric over Mathlib (`generator`, `constructor`); named structures",
        "are their instances (→ marks a proved implication or a definitional specialization).",
        "",
        "### I.1 Primitives by axis",
        "",
    ]
    for axis in AXES:
        n_def = sum(1 for fam in by_axis[axis].values() for _, _, c in fam if c["status"] == "defined")
        n_all = sum(len(fam) for fam in by_axis[axis].values())
        out.append(f"- **{axis.capitalize()}** ({n_def} defined of {n_all})")
        for fam in sorted(by_axis[axis]):
            entries = []
            for pid, path, c in sorted(by_axis[axis][fam]):
                arrows = [c["specializes"]] if c.get("specializes") else []
                arrows += [d for d, _ in implies.get(pid, [])]
                entries.append(f"{link(pid, path)}{mark[c['status']]}"
                               + (f" → {', '.join(arrows)}" if arrows else ""))
            out.append(f"  - {fam}: " + ", ".join(entries))
    out += [
        "",
        "### I.2 Instances",
        "",
        "Named points or partly specified regions. An instance fixes primitives on the world axes",
        "(task, population, sampling); an axis marked unknown has no proved structure, as for a",
        "real-world task.",
        "",
        "| Instance | Kind | Fixes | Unknown |",
        "| --- | --- | --- | --- |",
    ]
    order = {k: i for i, k in enumerate(INSTANCE_KINDS)}
    for iid, (path, card, _, _) in sorted(insts.items(), key=lambda kv: (order[kv[1][1]["kind"]], kv[0])):
        fixes = "; ".join(f"{a}: {', '.join(ids)}" for a, ids in card["fixes"].items())
        out.append(f"| {link(iid, path)} | {card['kind']} | {fixes} | {', '.join(card['unknown']) or '—'} |")
    out += render_generated(gen_axis, gen, coverage, link)
    planned = sorted(pid for axis in AXES for fam in by_axis[axis].values()
                     for pid, _, c in fam if c["status"] == "planned")
    informal = sorted(pid for axis in AXES for fam in by_axis[axis].values()
                      for pid, _, c in fam if c["status"] == "informal")
    out += [
        "",
        "### I.4 Gaps",
        "",
        f"- Planned primitives, no Lean yet ({len(planned)}): "
        + (", ".join(f"`{p}`" for p in planned) or "none") + ".",
        f"- Informal primitives, only an older declaration ({len(informal)}): "
        + (", ".join(f"`{p}`" for p in informal) or "none") + ".",
    ]
    return out


def render_theorems(prims, insts, thms, implies, gen, by_axis, cells, link) -> list[str]:
    """Part II: theorems by quantity × modality, primitives × quantities × modalities,
    instances × quantities, gaps."""
    pairs = [(q, m) for q in QUANTITIES for m in MODALITIES]
    q_order = {q: i for i, q in enumerate(QUANTITIES)}
    m_order = {m: i for i, m in enumerate(MODALITIES)}
    out = [
        "",
        "## II. Theorem space",
        "",
        "### II.1 Theorems by quantity and modality",
        "",
        "| Quantity | " + " | ".join(m.capitalize() for m in MODALITIES) + " |",
        "| --- | " + " | ".join("---" for _ in MODALITIES) + " |",
    ]
    for q, name in QUANTITIES.items():
        row_cells = []
        for m in MODALITIES:
            items = [
                (tid, path, card)
                for tid, (path, card, _, _) in sorted(thms.items())
                if card["quantity"] == q and card["modality"] == m
            ]
            cell = "<br>".join(
                f"{link(tid, path)} ({card['status']}; region: {', '.join(card['region']) or 'all settings'}"
                f"{'' if card['region_lean'] == 'statement' else ', informal'})"
                for tid, path, card in items
            ) or "**none yet**"
            row_cells.append(cell)
        out.append(f"| {q} {name} | " + " | ".join(row_cells) + " |")
    universal = [
        (tid, path, card)
        for tid, (path, card, _, _) in sorted(
            thms.items(),
            key=lambda kv: (q_order[kv[1][1]["quantity"]], m_order[kv[1][1]["modality"]], kv[0]),
        )
        if not card["region"]
    ]
    univ_text = (
        ", ".join(
            f"{link(tid, path)} ({card['quantity']} {card['modality']})"
            for tid, path, card in universal
        )
        or "none"
    )
    out += [
        "",
        "Region *informal*: the Lean statement uses its own hypotheses, which the card maps to",
        "primitives by reading; the statement is not yet phrased through `Assumptions`.",
        "",
        "### II.2 Primitives × quantities × modalities",
        "",
        "Every hand-written primitive against the four quantities, grouped by axis and family. Each",
        "cell shows four symbols in order: `upper lower universal exact`. Let `C(p)` be the",
        "implication closure of `{p}` and `C(R)` that of a theorem's non-empty region `R`: for downward",
        "modalities (`upper`, `universal`, `exact`; `Holds.mono`), a theorem *covers* `p` when `R ⊆ C(p)`",
        "and *touches* `p` when `p ∈ C(R)`; for the upward modality (`lower`; `minimaxExcess_mono`),",
        "these swap (`p ∈ C(R)` covers, `R ⊆ C(p)` touches). Symbols: `●` covered by a proved",
        "theorem with the region in its statement, `●ⁱ` covered only by proved theorems with an",
        "informal region, `◐` touched (or covered only by non-proved cards), `·` open.",
        "",
        f"Hold on every region: {univ_text}.",
        "",
        "| Axis | Family | Primitive | " + " | ".join(QUANTITIES) + " |",
        "| --- | --- | --- | " + " | ".join("---" for _ in QUANTITIES) + " |",
    ]
    for axis in AXES:
        for fam in sorted(by_axis[axis]):
            for pid, path, _ in sorted(by_axis[axis][fam]):
                row_cells = [
                    " ".join(cells[(pid, q, m)] for m in MODALITIES)
                    for q in QUANTITIES
                ]
                out.append(f"| {axis} | {fam} | {link(pid, path)} | " + " | ".join(row_cells) + " |")
    axis_pids = {
        axis: [pid for fam in by_axis[axis].values() for pid, _, _ in fam]
        for axis in AXES
    }
    hand_ids = [pid for pid in prims if pid not in gen]
    out += [
        "",
        "Summary by quantity, modality and axis (`covered / partial / open`, where covered counts",
        "`●` and `●ⁱ`, partial counts `◐`, and open counts `·`):",
        "",
        "| Quantity × modality | " + " | ".join(AXES) + " | all |",
        "| --- | " + " | ".join("---" for _ in AXES) + " | --- |",
    ]
    for q, m in pairs:
        summary_cells = []
        for axis in AXES:
            pids = axis_pids[axis]
            cov = sum(1 for pid in pids if cells[(pid, q, m)] in {"●", "●ⁱ"})
            part = sum(1 for pid in pids if cells[(pid, q, m)] == "◐")
            opn = sum(1 for pid in pids if cells[(pid, q, m)] == "·")
            summary_cells.append(f"{cov} / {part} / {opn}")
        tcov = sum(1 for pid in hand_ids if cells[(pid, q, m)] in {"●", "●ⁱ"})
        tpart = sum(1 for pid in hand_ids if cells[(pid, q, m)] == "◐")
        topn = sum(1 for pid in hand_ids if cells[(pid, q, m)] == "·")
        out.append(f"| {q} {m} | " + " | ".join(summary_cells) + f" | {tcov} / {tpart} / {topn} |")
    all_cells = []
    for axis in AXES:
        pids = axis_pids[axis]
        cov = sum(1 for pid in pids for q, m in pairs if cells[(pid, q, m)] in {"●", "●ⁱ"})
        part = sum(1 for pid in pids for q, m in pairs if cells[(pid, q, m)] == "◐")
        opn = sum(1 for pid in pids for q, m in pairs if cells[(pid, q, m)] == "·")
        all_cells.append(f"{cov} / {part} / {opn}")
    tcov = sum(1 for pid in hand_ids for q, m in pairs if cells[(pid, q, m)] in {"●", "●ⁱ"})
    tpart = sum(1 for pid in hand_ids for q, m in pairs if cells[(pid, q, m)] == "◐")
    topn = sum(1 for pid in hand_ids for q, m in pairs if cells[(pid, q, m)] == "·")
    out.append(f"| **all** | " + " | ".join(all_cells) + f" | {tcov} / {tpart} / {topn} |")
    out += [
        "",
        f"Generated primitives ({len(gen)}, same rules):",
        "",
    ]
    for q, name in QUANTITIES.items():
        for m in MODALITIES:
            gcov = sum(1 for pid in gen if cells[(pid, q, m)] in {"●", "●ⁱ"})
            gtouch = sum(1 for pid in gen if cells[(pid, q, m)] == "◐")
            gopen = sum(1 for pid in gen if cells[(pid, q, m)] == "·")
            out.append(f"- {q} {name} ({m}): {gcov} covered, {gtouch} touched ({gopen} open).")
    out += [
        "",
        "### II.3 Instances × quantities",
        "",
        "An upper or universal theorem applies to an instance when every task, population and",
        "sampling primitive of its region holds for the instance (directly or by a proved",
        "implication); a lower bound applies when its region's world primitives imply the instance's",
        "(its hard settings lie in the instance), so a lower bound on all settings applies to none.",
        "Architecture, algorithm and objective primitives are choices of the learner. Modality marks: `↑`",
        "upper, `↓` lower, `≈` universal, `=` exact.",
        "",
        "| Instance | " + " | ".join(QUANTITIES) + " |",
        "| --- | " + " | ".join("---" for _ in QUANTITIES) + " |",
    ]
    order = {k: i for i, k in enumerate(INSTANCE_KINDS)}
    for iid, (path, card, _, _) in sorted(insts.items(), key=lambda kv: (order[kv[1][1]["kind"]], kv[0])):
        inst_cells = []
        for q in QUANTITIES:
            apply = [
                (tid, t["modality"])
                for tid, (_, t, _, _) in sorted(
                    thms.items(), key=lambda kv: (m_order[kv[1][1]["modality"]], kv[0])
                )
                if t["quantity"] == q and applies(card, t, prims, implies)
            ]
            inst_cells.append(
                ", ".join(f"`{tid}`{MODALITY_MARK[mod]}" for tid, mod in apply) or "·"
            )
        out.append(f"| {link(iid, path)} | " + " | ".join(inst_cells) + " |")
    empty = [
        f"{q} {m}" for q, m in pairs
        if not any(c["quantity"] == q and c["modality"] == m for _, c, _, _ in thms.values())
    ]
    informal = sorted(tid for tid, (_, c, _, _) in thms.items() if c["region_lean"] != "statement")
    total_cells = len(hand_ids) * len(pairs)
    open_by_qm = {
        (q, m): sum(1 for pid in hand_ids if cells[(pid, q, m)] == "·")
        for q, m in pairs
    }
    open_cells = sum(open_by_qm.values())
    untouched = sorted(pid for pid in hand_ids if all(cells[(pid, q, m)] == "·" for q, m in pairs))
    out += [
        "",
        "### II.4 Gaps",
        "",
        f"- Empty (quantity, modality) cells ({len(empty)} of {len(pairs)}): "
        + (", ".join(empty) or "none") + ".",
        f"- Open matrix cells ({open_cells} of {total_cells}): "
        + ", ".join(f"{q} {m}: {open_by_qm[(q, m)]}" for q, m in pairs) + ".",
        f"- Theorems whose region is informal ({len(informal)} of {len(thms)}): "
        + (", ".join(f"`{t}`" for t in informal) or "none") + ".",
        f"- Primitives with no covered or partial cell in any (quantity, modality) pair "
        f"({len(untouched)} of {len(hand_ids)}): "
        + (", ".join(f"`{u}`" for u in untouched) or "none") + ".",
    ]
    return out


def render_certificates(thms, link) -> list[str]:
    """Part III.4: guarantees about one saved artifact, each instantiating a theorem or a claim."""
    certs = certificate_cards()
    if not certs:
        return []
    out = ["", "### III.4 Certificates", "",
           "Guarantees about one saved artifact (a trained network, a committed pool), checked after",
           "the fact: each instantiates a theorem card or a spec claim with numbers the kernel checks,",
           "under the assumptions it lists ([certificates/](certificates/)).", "",
           "| Certificate | Instantiates | Claim | Assumes |", "| --- | --- | --- | --- |"]
    for cid, (path, c, _, _) in sorted(certs.items()):
        inst = link(c["theorem"], thms[c["theorem"]][0]) if c.get("theorem") in thms else f"`{c.get('spec', '')}` (spec)"
        out.append(f"| {link(cid, path)} | {inst} | {c['claim']} | {'; '.join(c['assumes'])} |")
    return out


def render_bridge(bridge, by_axis, brows, link) -> list[str]:
    """Part III: the bridge from real tasks to regions (atlas/bridge/)."""
    def format_cell(entry: tuple[list[str], list[str], str]) -> str:
        testable, untestable, status = entry
        if status == "split":
            return f"split: testable {', '.join(testable)}; untestable {', '.join(untestable)}"
        if status == "testable":
            return f"testable: {', '.join(testable)}"
        if status == "untestable":
            return f"untestable: {', '.join(untestable)}"
        return "open"

    out = [
        "",
        "## III. Bridge",
        "",
        "How to decide from samples or queries that a task lies near a region, what survives the",
        "move to the neighbourhood, and when no test can decide ([bridge/README.md](bridge/README.md)).",
        "Two access models: passive *samples* `(x, f x)` from the population, and membership",
        "*queries* at inputs chosen by the tester; queries simulate samples whenever the tester",
        "can draw from the population, so testable from samples ⇒ testable from queries, and",
        "untestable from queries ⇒ untestable from samples.",
        "Five kinds of card: a *distance* between tasks, populations or sampling laws, a",
        "*local-to-global* inequality (a local check fails rarely ⇒ the task is near the region,",
        "with a constant), a *tester* that estimates the violation rate or separation statistic, a",
        "*transfer* of guarantees to the neighbourhood, and a *limit* (a proved no-go result",
        "saying a region cannot be separated under the access model).",
        "",
        "### III.1 Cards",
        "",
        "| Card | Kind | Axis | Access | Region | Constant | Status |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    order = {k: i for i, k in enumerate(BRIDGE_KINDS)}
    for bid, (path, card, _, _) in sorted(bridge.items(), key=lambda kv: (order.get(kv[1][1]["kind"], 9), kv[0])):
        prims_str = ", ".join(f"`{p}`" for p in card.get("primitives", []))
        against_str = ", ".join(f"`{p}`" for p in card.get("against", []))
        if prims_str and against_str:
            region = f"{prims_str} vs {against_str}"
        elif prims_str:
            region = prims_str
        elif against_str:
            region = f"vs {against_str}"
        else:
            region = "—"
        out.append(
            f"| {link(bid, path)} | {card['kind']} | {card['axis']} | {card.get('access', '—')} | "
            f"{region} | {card.get('constant', '—')} | {card['status']} |"
        )
    out += [
        "",
        "### III.2 World primitives × bridge",
        "",
        "Architecture, algorithm and objective primitives are the learner's choices, known by",
        "construction, so they have no bridge status. Each access column records `testable`,",
        "`untestable`, `split` (both: the cards differ in hypotheses or `against`; compare them),",
        "or `open`, with simulation (`via samples` for queries; `via queries` for samples) and",
        "downward limit propagation (`via q`).",
        "",
        "| Axis | Family | Primitive | " + " | ".join(a.capitalize() for a in ACCESS) + " |",
        "| --- | --- | --- | " + " | ".join("---" for _ in ACCESS) + " |",
    ]
    world_axes = [a for a in AXES if a in WORLD]
    for axis in world_axes:
        for fam in sorted(by_axis[axis]):
            for pid, path, _ in sorted(by_axis[axis][fam]):
                row_cells = [format_cell(brows[pid][acc]) for acc in ACCESS]
                out.append(f"| {axis} | {fam} | {link(pid, path)} | " + " | ".join(row_cells) + " |")
    open_cards = sorted(bid for bid, (_, c, _, _) in bridge.items() if c["status"] == "open")
    no_distance = [a for a in world_axes if not any(
        c["kind"] == "distance" and c["axis"] == a for _, c, _, _ in bridge.values())]
    missing = [k for k in BRIDGE_KINDS if not any(c["kind"] == k for _, c, _, _ in bridge.values())]
    n_world = len(brows)
    out += [
        "",
        "### III.3 Gaps",
        "",
    ]
    for acc in ACCESS:
        open_by_axis = {
            a: sorted(
                pid for fam in by_axis[a].values() for pid, _, _ in fam
                if brows[pid][acc][2] == "open"
            )
            for a in world_axes
        }
        n_acc_open = sum(len(v) for v in open_by_axis.values())
        out.append(f"- World primitives open under {acc} ({n_acc_open} of {n_world}):")
        for a in world_axes:
            n_ax = sum(len(fam) for fam in by_axis[a].values())
            names = ", ".join(f"`{p}`" for p in open_by_axis[a]) or "none"
            out.append(f"  - {a} ({len(open_by_axis[a])} of {n_ax}): {names}.")
    out += [
        "- Open local-to-global cards (a check in Lean, no proved constant): "
        + (", ".join(f"`{b}`" for b in open_cards) or "none") + ".",
        "- World axes with no distance card: " + (", ".join(no_distance) or "none") + ".",
        "- Kinds with no card: " + (", ".join(missing) or "none") + ".",
    ]
    return out


def render_generated(gen_axis, gen, coverage, link) -> list[str]:
    """I.3: generated families and the coverage of Mathlib and TorchLean."""
    out = [
        "",
        "### I.3 Generated primitives",
        "",
        "Written by `tools/atlas/generate.py` from the enumerator `tools/atlas/Enumerate.lean`: one",
        "primitive per case of a generator found in Mathlib or TorchLean, as a Lean definition that",
        "the kernel checks (`formal/core/Assumptions/Generated/`), and one inclusion theorem per",
        "pair of bundled-map types where Mathlib's coercion keeps the function, per Mathlib lemma",
        "or instance `P x → Q x` between predicates, and per bundled map satisfying a predicate.",
        "*Cover* counts the inclusions left after transitive reduction (the edges drawn in a Hasse",
        "diagram).",
        "",
        "| Axis | Family | Primitives | Inclusions (cover) | Cards |",
        "| --- | --- | --- | --- | --- |",
    ]
    for axis in AXES:
        for fam in sorted(gen_axis[axis]):
            members = gen_axis[axis][fam]
            imps = [i for _, _, c in members for i in c.get("implies", [])]
            cover = sum(1 for i in imps if i.get("cover"))
            path = members[0][1]
            out.append(f"| {axis} | {fam} | {len(members)} | {len(imps)} ({cover}) | "
                       f"[{path.name}]({path.relative_to(ATLAS).as_posix()}) |")
    out += [
        "",
        "Coverage of Mathlib and TorchLean. Every case the enumerator finds is *generated*,",
        "*carded* (a hand-written card covers it), *skipped* (structurally outside the generator,",
        "e.g. a dependent codomain) or *failed* (the printed declaration does not elaborate);",
        "skipped and failed cases are listed with a reason in `tools/atlas/exclusions.toml`, and CI",
        "fails on any other. Per-case statuses: `tools/atlas/coverage.json`.",
        "",
        "| Source | Found | Generated | Carded | Skipped | Failed | Covered |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    total = {"found": 0, "generated": 0, "carded": 0, "skipped": 0, "failed": 0}
    for src, row in coverage_table(coverage).items():
        for k in total:
            total[k] += row.get(k, 0)
        pct = 100 * (row["generated"] + row["carded"]) / row["found"] if row["found"] else 0
        out.append(f"| {src} | {row['found']} | {row['generated']} | {row['carded']} | "
                   f"{row['skipped']} | {row['failed']} | {pct:.0f}% |")
    if total["found"]:
        pct = 100 * (total["generated"] + total["carded"]) / total["found"]
        out.append(f"| **all** | {total['found']} | {total['generated']} | {total['carded']} | "
                   f"{total['skipped']} | {total['failed']} | {pct:.0f}% |")
    return out


if __name__ == "__main__":
    sys.exit(main())
