# mcp: OpenTheory for local agents

A stdio [MCP](https://modelcontextprotocol.io) server that lets an agent find open Lean proof
targets, check proofs with the Lean kernel and commit them. It runs on your checkout, starts
no network service and pushes nothing.

```bash
uv run tools/mcp/server.py             # or: pip install "mcp>=1.10,<2" && python3 tools/mcp/server.py
```

Run `lake build` once first: proofs are checked against the built imports.

## Client configuration

Claude Code:

```bash
claude mcp add opentheory -- uv run /path/to/open-theory/tools/mcp/server.py
```

Claude Desktop, Cursor and others (`mcpServers` in their JSON config):

```json
{
  "mcpServers": {
    "opentheory": {
      "command": "uv",
      "args": ["run", "/path/to/open-theory/tools/mcp/server.py"]
    }
  }
}
```

The server finds `lake` on `PATH`, `~/.elan/bin`, `/opt/homebrew/bin` or `/usr/local/bin`.

## Tools

| Tool | Changes the repo | What it does |
| --- | --- | --- |
| `list_targets` | no | Incomplete Lean declarations in the 6-layer `formal/core/` hierarchy, plus first-class `Problems.OpenClaim` entries from `atlas/strategic.json` |
| `get_target` | no | Lean declaration source, statement, file/line, completeness, and axiom policy |
| `check_proof` | no | Splices a proof into a copy of the file, runs `lake env lean` and `#print axioms` |
| `commit_proof` | new branch only | Re-checks, then commits the proof (with `Proved-By:` metadata in the commit message) to `proof/<name>` |
| `audit_repository` | build outputs only | The CI checks: 6-layer DAG, 3-zoom atlas (`check_atlas.py`), bibliography, statement lock, `lake build`, `lake exe certify_atlas --check`, axiom audit |

Certificate verification (`ot verify` and the verifier MCP/SDK) lives in
[open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier);
certificate production (`ot-certify`) lives in
[open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier).

A target is a Lean declaration name (`OpenTheory.alignment_nonneg`, or a unique suffix such as
`alignment_nonneg`).

## What a passing check means

A proof is the Lean text after the declaration's `:=`, usually a `by` block. The server keeps the
statement byte for byte and replaces only the body. `check_proof` reports `ok` only if all three hold:

- Lean compiles the file with the proof and reports no errors;
- `#print axioms` on the target lists only `propext`, `Classical.choice` and `Quot.sound`
  (the verifier's `ALLOWED_AXIOMS`), so `sorryAx`, `native_decide` and custom axioms fail;
- the proof contains no `sorry`/`admit` and opens no new command (`theorem`, `axiom`, `attribute`,
  `#exit`, `end`, …), so it cannot change anything but its own declaration.

`commit_proof` builds the commit in a private git index. Your branch, checkout and uncommitted work
stay as they were. It refuses when the Lean file has uncommitted changes, so the commit holds only
the proof. CI then rebuilds everything and reruns the whole-library axiom audit and `lake comparator`.

## Layout

- `server.py`: the MCP surface (tool schemas and descriptions), on the official `mcp` SDK.
- `opentheory_mcp/`: the logic, standard library only. Tested by `tests/regression/test_mcp_server.py`.
