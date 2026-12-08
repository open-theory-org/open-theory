"""Validate and render the scoped deep-learning assumption and proof maps."""

import re
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

ID = re.compile(r"[a-z][a-z0-9-]*\Z")
CLAIM_FORMS = {"upper", "lower", "exact", "universal", "comparison", "scaling", "trade-off"}
LEGACY_STATUS = {"proved": "lean-proved", "sorry": "lean-stated", "published": "published",
                 "open": "sourced-open"}
TARGET_STATUS = {"target", "conjecture", "published", "sourced-open", "refuted"}


def load_registry(directory, filename, fields):
    with (directory / filename).open("rb") as handle:
        raw = tomllib.load(handle)
    if set(raw) != fields:
        raise ValueError(f"{filename}: expected tables {', '.join(sorted(fields))}")
    return raw


def records(entries, kind, required, optional=()):
    result = {}
    for row in entries:
        key = row.get("id", "")
        if not isinstance(key, str) or not ID.fullmatch(key) or key in result:
            raise ValueError(f"{kind}: invalid or repeated id {key!r}")
        required_keys = {"id", *required}
        if not required_keys <= row.keys() or row.keys() - required_keys - set(optional):
            raise ValueError(f"{kind} {key}: unexpected or missing fields")
        result[key] = row
    if not result:
        raise ValueError(f"{kind}: no records")
    return result


def text(row, key):
    value = row.get(key)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{row['id']}: {key} requires nonempty text")
    return value.strip()


def references(row, key, known, *, required=False):
    values = row.get(key, [])
    if (not isinstance(values, list) or any(not isinstance(v, str) or v not in known for v in values)
            or len(set(values)) != len(values) or (required and not values)):
        raise ValueError(f"{row['id']}: {key} requires distinct known ids, found {values!r}")
    return values


def load(directory: Path, primitives, theorems, literature):
    scope = load_registry(directory, "scope.toml",
                          {"scope", "facet", "capability", "profile", "source", "literature_gap"})
    assumption_data = load_registry(directory, "assumptions.toml", {"assumption"})
    claim_data = load_registry(directory, "claims.toml", {"form", "target"})
    return compile_programme(scope, assumption_data, claim_data, primitives, theorems, literature)


def compile_programme(scope, assumption_data, claim_data, primitives, theorems, literature):
    definition = scope["scope"]
    if set(definition) != {"id", "title", "description", "boundary", "literature"}:
        raise ValueError("[scope]: unexpected or missing fields")
    for field in ("id", "title", "description", "boundary"):
        text(definition, field)
    literature_sources = {item["id"]: item for item in literature["sources"]}
    literature_ids = references(definition, "literature", literature_sources, required=True)
    literature_entries = [entry for entry in literature["entries"] if entry["source"] in literature_ids]
    facets = records(scope["facet"], "facet", ("title", "description", "required"))
    capabilities = records(scope["capability"], "capability", ("description",))
    profiles = records(scope["profile"], "profile",
                       ("title", "description", "assumptions", "capabilities", "example"))
    sources = records(scope["source"], "source", ("title", "url", "scope"))
    assumptions = records(assumption_data["assumption"], "assumption",
                          ("facet", "description"), ("atlas", "parameters"))
    forms = records(claim_data["form"], "form",
                    ("area", "subject", "observable", "mode", "description", "capabilities"), ("quantity",))
    targets = records(claim_data["target"], "target", ("profile", "form"),
                      ("atlas", "statement", "status", "source", "locator", "source_role", "requires"))

    for facet in facets.values():
        text(facet, "title")
        text(facet, "description")
        if not isinstance(facet["required"], bool):
            raise ValueError(f"{facet['id']}: required must be true or false")
    for cap in capabilities.values():
        text(cap, "description")
    for source in sources.values():
        text(source, "title")
        text(source, "scope")
        if not text(source, "url").startswith("https://"):
            raise ValueError(f"{source['id']}: source requires an HTTPS link")
    for assumption in assumptions.values():
        text(assumption, "description")
        if assumption["facet"] not in facets:
            raise ValueError(f"{assumption['id']}: unknown assumption facet {assumption['facet']}")
        if primitives is not None:
            references(assumption, "atlas", primitives)
        else:
            raw_atlas = assumption.get("atlas", [])
            if (not isinstance(raw_atlas, list)
                    or any(not isinstance(v, str) or not v.strip() for v in raw_atlas)
                    or len(set(raw_atlas)) != len(raw_atlas)):
                raise ValueError(f"{assumption['id']}: atlas requires distinct nonempty ids")
        parameters = assumption.get("parameters", [])
        if not isinstance(parameters, list) or any(
            not isinstance(value, str) or not all(part.strip() for part in value.partition(":"))
            for value in parameters
        ) or len({value.split(":", 1)[0].strip() for value in parameters}) != len(parameters):
            raise ValueError(f"{assumption['id']}: parameters need distinct names and types")
    used_assumptions = set()
    signatures = set()
    for profile in profiles.values():
        text(profile, "title")
        text(profile, "description")
        text(profile, "example")
        profile_assumptions = references(profile, "assumptions", assumptions, required=True)
        signature = frozenset(profile_assumptions)
        if signature in signatures:
            raise ValueError(f"{profile['id']}: repeated profile assumptions")
        signatures.add(signature)
        used_assumptions.update(profile_assumptions)
        references(profile, "capabilities", capabilities, required=True)
        present = {assumptions[key]["facet"] for key in profile_assumptions}
        missing = {key for key, facet in facets.items() if facet["required"]} - present
        if missing:
            raise ValueError(f"{profile['id']}: missing assumption facets {', '.join(sorted(missing))}")
    for form in forms.values():
        for field in ("area", "subject", "observable", "description"):
            text(form, field)
        references(form, "capabilities", capabilities, required=True)
        if form["mode"] not in CLAIM_FORMS or form.get("quantity", "T1") not in {"T1", "T2", "T3", "T4"}:
            raise ValueError(f"{form['id']}: invalid claim form or legacy quantity")

    cells = defaultdict(list)
    used_sources = set()
    rendered_targets = []
    for target in targets.values():
        profile = target["profile"]
        form = target["form"]
        if profile not in profiles or form not in forms:
            raise ValueError(f"{target['id']}: unknown profile or theorem form")
        extra = references(target, "requires", assumptions)
        if set(extra) & set(profiles[profile]["assumptions"]):
            raise ValueError(f"{target['id']}: needs only conditions beyond its profile")
        used_assumptions.update(extra)
        if "atlas" in target:
            if set(target) & {"status", "statement", "source", "locator", "source_role", "requires"}:
                raise ValueError(f"{target['id']}: an atlas alias inherits the existing claim and region")
            card_id = target["atlas"]
            if theorems is None:
                if not isinstance(card_id, str) or not card_id.strip():
                    raise ValueError(f"{target['id']}: atlas alias requires nonempty card id")
                record = {**target, "title": card_id, "statement": f"[legacy-atlas:{card_id}]",
                          "status": "legacy-atlas-alias"}
            else:
                if card_id not in theorems:
                    raise ValueError(f"{target['id']}: unknown atlas theorem {card_id}")
                path, card, title, statement = theorems[card_id]
                if (card["quantity"], card["modality"]) != (forms[form].get("quantity"), forms[form]["mode"]):
                    raise ValueError(f"{target['id']}: atlas theorem has a different quantity or modality")
                record = {**target, "title": title, "statement": statement.strip(),
                          "status": LEGACY_STATUS[card["status"]], "lean": card["lean"],
                          "region_lean": card["region_lean"], "region": card["region"],
                          "path": f"../theorems/{path.name}"}
        else:
            status = target.get("status")
            if status not in TARGET_STATUS:
                raise ValueError(f"{target['id']}: choose a statement status with supporting evidence")
            statement = text(target, "statement")
            evidence_role = {"published": "proof", "sourced-open": "poses", "refuted": "counterexample"}.get(
                status, "background"
            )
            if evidence_role != "background" and "source" not in target:
                raise ValueError(f"{target['id']}: {status} needs a source and locator")
            if "source" in target:
                source = target["source"]
                if source not in sources:
                    raise ValueError(f"{target['id']}: unknown source {source}")
                text(target, "locator")
                if target.get("source_role") != evidence_role:
                    raise ValueError(f"{target['id']}: {status} needs source role {evidence_role}")
                used_sources.add(source)
            elif {"locator", "source_role"} & target.keys():
                raise ValueError(f"{target['id']}: locator and source role need a source")
            record = {**target, "statement": statement}
        if any(other["statement"] == record["statement"] for other in cells[profile, form]):
            raise ValueError(f"{target['id']}: duplicate statement in {profile}/{form}")
        cells[profile, form].append(record)
        rendered_targets.append(record)

    slots = []
    for pid, profile in profiles.items():
        active = set(profile["capabilities"])
        for fid, form in forms.items():
            missing = [tag for tag in form["capabilities"] if tag not in active]
            matching = cells[pid, fid]
            if missing and matching:
                raise ValueError(f"{pid}/{fid}: an out-of-scope slot has a proof target")
            if not missing and not matching:
                raise ValueError(f"{pid}/{fid}: compatible slot needs a precise statement")
            slots.append({"profile": pid, "form": fid, "missing_capabilities": missing,
                          "targets": [target["id"] for target in matching]})
    used_capabilities = {tag for form in forms.values() for tag in form["capabilities"]}
    exercised = {tag for profile in profiles.values() for tag in profile["capabilities"]}
    if used_capabilities != capabilities.keys() or exercised != capabilities.keys():
        raise ValueError("each capability must occur in a profile and in a theorem form")
    if len({slot["form"] for slot in slots if slot["targets"]}) != len(forms):
        raise ValueError("every theorem form needs at least one compatible profile")
    if set(assumptions) != used_assumptions or set(sources) != used_sources:
        unused = sorted((set(assumptions) - used_assumptions) | (set(sources) - used_sources))
        raise ValueError(f"unused assumptions or sources: {', '.join(unused)}")

    gap_entries = defaultdict(list)
    for entry in literature_entries:
        if entry["outcome"] == "misfit":
            gap_entries[entry["need"]].append(f"{entry['source']}/{entry['id']}")
    gap_review = (
        records(scope["literature_gap"], "literature gap", ("disposition", "reason"), ("forms", "profiles"))
        if scope["literature_gap"] else {}
    )
    if gap_entries.keys() != gap_review.keys():
        difference = sorted(gap_entries.keys() ^ gap_review.keys())
        raise ValueError(f"literature misfit categories require one disposition each: {', '.join(difference)}")
    for row in gap_review.values():
        if row["disposition"] not in {"expressible", "partial", "deferred"}:
            raise ValueError(f"{row['id']}: invalid literature gap disposition")
        text(row, "reason")
        references(row, "profiles", profiles)
        references(row, "forms", forms, required=row["disposition"] != "deferred")

    return {"scope": definition, "facets": list(facets.values()), "capabilities": list(capabilities.values()),
            "profiles": list(profiles.values()), "sources": list(sources.values()),
            "literature": [literature_sources[key] for key in literature_ids],
            "literature_entries": literature_entries,
            "literature_gap_review": [{**row, "entries": gap_entries[key]} for key, row in gap_review.items()],
            "assumptions": list(assumptions.values()), "forms": list(forms.values()),
            "targets": rendered_targets, "slots": slots,
            "atlas_cards": [
                {"id": key, "title": title, "quantity": card["quantity"], "modality": card["modality"],
                 "status": LEGACY_STATUS[card["status"]], "path": f"../theorems/{path.name}"}
                for key, (path, card, title, _) in sorted((theorems or {}).items())
            ],
            "summary": {"compatible_slots": sum(bool(slot["targets"]) for slot in slots),
                        "total_slots": len(slots), "targets": dict(sorted(Counter(
                            target["status"] for target in rendered_targets).items()))}}


def load_literature(literature_dir: Path) -> dict:
    """Load the external literature stress-test corpus under `atlas/literature/`."""
    needs_raw = tomllib.loads((literature_dir / "needs.toml").read_text(encoding="utf-8"))
    known_needs = {row["id"] for row in needs_raw.get("need", [])}
    sources = []
    entries = []
    for path in sorted(literature_dir.glob("*.toml")):
        if path.name == "needs.toml":
            continue
        raw = tomllib.loads(path.read_text(encoding="utf-8"))
        src = raw["source"]
        sid = path.stem
        fits = outside = 0
        misfits: Counter[str] = Counter()
        seen_ids: set[str] = set()
        for row in raw.get("result", []):
            rid = row["id"]
            if rid in seen_ids:
                raise ValueError(f"{path.name}: duplicate result id {rid!r}")
            seen_ids.add(rid)
            if "outside" in row:
                outside += 1
                entries.append({"id": rid, "source": sid, "outcome": "outside"})
            elif "misfit" in row:
                need = row["need"]
                if need not in known_needs:
                    raise ValueError(f"{path.name}/{rid}: unknown need {need!r}")
                misfits[need] += 1
                entries.append({"id": rid, "source": sid, "outcome": "misfit", "need": need})
            else:
                fits += 1
                entries.append({"id": rid, "source": sid, "outcome": "fits"})
        sources.append({
            "id": sid,
            "title": src["title"],
            "fits": fits,
            "outside": outside,
            "misfits": dict(sorted(misfits.items())),
        })
    return {"sources": sources, "entries": entries, "needs": sorted(known_needs)}


def validate_standalone(programme_dir: Path, literature_dir: Path) -> dict:
    """Validate `atlas/programme/*.toml` and `atlas/literature/*.toml` without legacy markdown cards."""
    literature = load_literature(literature_dir)
    return load(programme_dir, None, None, literature)


def render(programme, primitives, atlas):
    header = ["Generated by `tests/regression/check_atlas.py --write` from this directory's TOML files.",
              "", programme["scope"]["description"], "", programme["scope"]["boundary"], ""]
    assumption_rows = defaultdict(list)
    for assumption in programme["assumptions"]:
        assumption_rows[assumption["facet"]].append(assumption)
    a = ["# Deep-learning assumptions", "", *header,
         "[Theorem map](theorems.md) · [All atlas primitives](../map.md#i-assumption-space)", "",
         "An atlas link identifies an existing ingredient. Its status is shown alongside the link.",
         "A family with no link is a specification for a future registry entry.", ""]
    for facet in programme["facets"]:
        a.extend([f"## {facet['title']}", "", facet["description"], ""])
        for assumption in assumption_rows[facet["id"]]:
            key = assumption["id"]
            parameters = ", ".join(assumption.get("parameters", []))
            a.extend([f"### {key}", "", assumption["description"], ""])
            if parameters:
                a.extend([f"Parameters: {parameters}.", ""])
            links = []
            for pid in assumption.get("atlas", []):
                path, card, _, _ = primitives[pid]
                loc = path.relative_to(atlas).as_posix()
                links.append(f"[`{pid}`](../{loc}) ({card['status']})")
            if links:
                a.extend(["Atlas ingredients: " + ", ".join(links) + ".", ""])
    a.extend(["## Profiles", ""])
    for profile in programme["profiles"]:
        keys = ", ".join(f"[`{key}`](#{key})" for key in profile["assumptions"])
        a.extend([f"### {profile['id']}", "", profile["description"], "", keys + ".", "",
                  f"Example. {profile['example']}", ""])

    forms = {row["id"]: row for row in programme["forms"]}
    targets = {row["id"]: row for row in programme["targets"]}
    sources = {row["id"]: row for row in programme["sources"]}
    by_profile = defaultdict(list)
    for slot in programme["slots"]:
        by_profile[slot["profile"]].append(slot)
    summary = programme["summary"]
    t = ["# Deep-learning theorem targets", "", *header, "[Assumption map](assumptions.md)", "",
         f"{summary['compatible_slots']} compatible slots out of {summary['total_slots']} pairs. "
         f"{len(targets)} targets: " + ", ".join(f"{n} {s}" for s, n in summary["targets"].items()) + ".", "",
         "A profile gives the background ingredients. The statement and its listed conditions give the",
         "actual quantifiers and hypotheses. An atlas alias retains its original statement and region.",
         "A target requests a proof or a formalization. A conjecture also needs mathematical resolution.",
         "Applicability describes the statement forms selected for the profile. It implies no proof transfer.",
         "",
         "## Claim forms", ""]
    for form in forms.values():
        t.append(f"- **{form['id']}** ({form['area']}, {form['mode']}; {form['subject']}; "
                 f"{form['observable']}). {form['description']}")
    t.extend(["", "## Targets by profile", ""])
    for profile in programme["profiles"]:
        pid = profile["id"]
        t.extend([f"### {profile['title']}", "", f"[Assumptions](assumptions.md#{pid})", ""])
        for slot in by_profile[pid]:
            for key in slot["targets"]:
                target = targets[key]
                t.extend([f"#### {key}", "", f"`{slot['form']}` · **{target['status']}**", ""])
                if target.get("requires"):
                    extra = ", ".join(f"[`{value}`](assumptions.md#{value})"
                                      for value in target["requires"])
                    t.extend([f"Additional conditions: {extra}.", ""])
                if "atlas" in target:
                    t.extend([f"[Atlas theorem]({target['path']}). Region alignment: "
                              f"`{target['region_lean']}`.", ""])
                t.extend([target["statement"], ""])
                if "source" in target:
                    source = sources[target["source"]]
                    t.extend([f"Source ({target['source_role']}). "
                              f"[{source['title']}]({source['url']}), {target['locator']}.", ""])
        absent = [f"`{slot['form']}` ({', '.join(slot['missing_capabilities'])})"
                  for slot in by_profile[pid] if slot["missing_capabilities"]]
        if absent:
            t.extend(["Outside this profile (missing capabilities): " + "; ".join(absent) + ".", ""])
    t.extend(["## Existing atlas cards", "",
              "The full atlas card catalogue retains its original regions and proof status.", "",
              "| Card | Quantity | Modality | Status |", "| --- | --- | --- | --- |"])
    for card in programme["atlas_cards"]:
        t.append(f"| [`{card['id']}`]({card['path']}) | {card['quantity']} | "
                 f"{card['modality']} | {card['status']} |")
    t.extend(["", "## Reference audit", "",
              "The atlas has classified the following reference sets. The counts measure fit of the",
              "literature to the original atlas grammar, separately from proof-target coverage here.", ""])
    for source in programme["literature"]:
        misfit = sum(source["misfits"].values())
        t.append(f"- [{source['title']}](../literature/{source['id']}.toml): "
                 f"{source['fits']} fit, {misfit} misfit, {source['outside']} outside.")
    t.extend(["", "The following review accounts for every original misfit category in the census.",
              "A form can be available while individual statements still need their exact regions.",
              "The [JSON export](map.json) includes the original per-claim dispositions and IDs.", ""])
    for gap in programme["literature_gap_review"]:
        form_links = ", ".join(f"`{key}`" for key in gap.get("forms", []))
        forms_note = f" Forms: {form_links}." if form_links else ""
        t.append(f"- **{gap['id']}** ({gap['disposition']}, {len(gap['entries'])} reference entries). "
                 f"{gap['reason']}{forms_note}")
    t.extend(["", "Additional primary-source checks cover the following explicitly selected claims.", ""])
    for source in sources.values():
        t.append(f"- [{source['title']}]({source['url']}). {source['scope']}")
    return {"assumptions.md": "\n".join(a), "theorems.md": "\n".join(t) + "\n"}
