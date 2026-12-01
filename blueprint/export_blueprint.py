#!/usr/bin/env python3
"""Export blueprint/src/content.tex to blueprint.json for the web platform.

Massot convention:
  - \\leanok on a definition/statement  → statement is in Lean
  - \\leanok inside the following proof → proof is kernel-checked
  - isVerified is true only when the proof is tagged (or the item is a
    definition with \\leanok and no proof environment)
"""

from __future__ import annotations

import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
CONTENT_TEX = ROOT_DIR / "blueprint" / "src" / "content.tex"
DEFAULT_OUTPUT = ROOT_DIR / "blueprint" / "blueprint.json"

ENV_RE = re.compile(
    r"\\begin\{(theorem|lemma|definition|conjecture|proposition|corollary)\}"
    r"(?:\[(.*?)\])?\s*\\label\{(.*?)\}(.*?)\\end\{\1\}",
    re.DOTALL,
)

PROOF_RE = re.compile(r"^\s*\\begin\{proof\}(.*?)\\end\{proof\}", re.DOTALL)

# Credit for a completed proof, written by the MCP tool commit_proof next to the statement's
# \leanok: `% proved-by: {"author": ..., "github": ..., "agent": ..., "date": "YYYY-MM-DD"}`.
PROVED_BY_RE = re.compile(r"^% proved-by: (\{.*\})\s*$", re.M)


def split_lean_names(raw: str | None) -> list[str]:
    if not raw:
        return []
    return [part.strip() for part in raw.split(",") if part.strip()]


def strip_macros(body: str) -> str:
    cleaned = re.sub(r"\\lean\{.*?\}", "", body, flags=re.DOTALL)
    cleaned = re.sub(r"\\leanok", "", cleaned)
    cleaned = re.sub(r"\\uses\{.*?\}", "", cleaned)
    cleaned = re.sub(r"\\notready", "", cleaned)
    cleaned = re.sub(r"\\mathlibok", "", cleaned)
    return cleaned.strip()


def blueprint_payload() -> dict:
    if not CONTENT_TEX.exists():
        print(f"Error: {CONTENT_TEX} does not exist", file=sys.stderr)
        sys.exit(1)

    text = CONTENT_TEX.read_text(encoding="utf-8")
    items = []

    for match in ENV_RE.finditer(text):
        kind, title, label, body = match.groups()
        lean_names = []
        for lean_match in re.finditer(r"\\lean\{(.*?)\}", body, re.DOTALL):
            lean_names.extend(split_lean_names(lean_match.group(1)))

        statement_ok = r"\leanok" in body
        uses_match = re.search(r"\\uses\{(.*?)\}", body, re.DOTALL)
        dependencies = (
            [u.strip() for u in uses_match.group(1).split(",") if u.strip()]
            if uses_match
            else []
        )

        after = text[match.end() :]
        proof_match = PROOF_RE.match(after)
        proof_ok = False
        proof_sketch = None
        bounty_usd = None
        if proof_match:
            proof_body = proof_match.group(1)
            proof_ok = r"\leanok" in proof_body
            proof_sketch = re.sub(r"\\leanok", "", proof_body).strip()
            bounty_match = re.search(
                r"Bounty\s+\\?\$?([0-9]+(?:\{,\}[0-9]+)?)",
                proof_sketch,
            )
            if bounty_match:
                bounty_usd = int(re.sub(r"[^0-9]", "", bounty_match.group(1)))

        if kind == "definition":
            is_verified = statement_ok
        else:
            is_verified = proof_ok

        # Atlas metadata (tests/regression/check_atlas.py): axis, family and status of a
        # primitive, quantity, modality and region of a theorem (`pillar` is kept equal to
        # `quantity` for consumers). `regionDependencies` are the primitive nodes of the region
        # the theorem holds on, distinct from its mathematical `dependencies`.
        atlas = None
        atlas_match = re.search(r"^% atlas(?:-theorem)?: (\{.*\})\s*$", body, re.M)
        if atlas_match:
            atlas = json.loads(atlas_match.group(1))
            if "quantity" in atlas and "pillar" not in atlas:
                atlas["pillar"] = atlas["quantity"]
            elif "pillar" in atlas and "quantity" not in atlas and atlas.get("space") == "theorem":
                atlas["quantity"] = atlas["pillar"]

        node = {
            "id": label,
            "kind": kind,
            "title": title or label,
            "leanName": lean_names[0] if lean_names else None,
            "leanNames": lean_names,
            "statementFormalized": statement_ok,
            "proofFormalized": proof_ok,
            "isVerified": is_verified,
            "dependencies": dependencies,
            "bountyUsd": bounty_usd,
            "informalSketch": proof_sketch,
        }
        if atlas is not None:
            node["atlas"] = atlas
            node["regionDependencies"] = atlas.get("region", [])
        proved_by = PROVED_BY_RE.search(body)
        if proved_by:
            node["provedBy"] = json.loads(proved_by.group(1))
        items.append(node)

    payload = {
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "toolchain": (ROOT_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "convention": "massot-leanblueprint",
        "nodesCount": len(items),
        "nodes": items,
    }

    return payload


def parse_blueprint(output_path: Path | None = None) -> dict:
    payload = blueprint_payload()
    out_file = Path(output_path) if output_path else DEFAULT_OUTPUT
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"[Blueprint Export] Wrote {payload['nodesCount']} nodes to {out_file}")
    return payload


def check_blueprint(path: Path = DEFAULT_OUTPUT) -> bool:
    """Compare without overwriting the file being checked."""
    try:
        existing = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    expected = blueprint_payload()
    existing.pop("generatedAt", None)
    expected.pop("generatedAt", None)
    return existing == expected


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--check":
        path = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_OUTPUT
        ok = check_blueprint(path)
        print("[OK] Blueprint is current" if ok else "[FAIL] Blueprint is stale; regenerate it")
        sys.exit(0 if ok else 1)
    else:
        out_arg = sys.argv[1] if len(sys.argv) > 1 else None
        parse_blueprint(out_arg)
