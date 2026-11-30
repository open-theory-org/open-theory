# specs/: what a claim means and how it is checked

| Folder | Contents |
| --- | --- |
| [claims/](claims/) | Types of verifiable claims, their Lean statements, and their atlas region and theorem links |
| [properties/](properties/) | Properties a claim can be about: accuracy, robustness, causal, safety |
| [assumptions/](assumptions/) | Every assumption a certificate may rely on, by id and kind (`region`, `protocol`, `binding`) |
| [evidence/](evidence/) | What evidence each claim needs and who may produce it |
| [certificates/](certificates/) | Certificate formats |
| [protocols/](protocols/) | [Assurance levels](protocols/assurance-levels.md) and [verification steps](protocols/verification.md) |

Specs are versioned. A claim type is only `verified` once its Lean statement exists in `formal/`.
[coverage.md](coverage.md) lists every cell of the specification space (observable kind × domain
kind × aggregate) and its status ([docs/specs.md](../docs/specs.md)).
