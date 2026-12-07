# formal/: the mathematics (Lean 4 + Mathlib)

Library `OpenTheory`, root module [`OpenTheory.lean`](OpenTheory.lean). Theory modules live in `formal/core/<Layer>/` (`Foundations.…`, `Models.…`, `Assumptions.…`, `Theory.…`, `Bridge.…`, `Atlas.…`). Declarations keep the `OpenTheory.` namespace.

The certificate-verifier Lean runtime (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`) and `ot_kernel`/`ot_check` executables live in `open-theory-verifier`.

`formal/core/` is built bottom-up. Each layer imports only its own layer and the ones above it in this table (`tests/regression/check_layers.py`). Tensors, layers and their composition come from [TorchLean](https://github.com/lean-dojo/TorchLean).

| Layer | Contents |
| --- | --- |
| [Foundations](core/Foundations/) | Maths not specific to ML: data and samples, probability (including the binomial tail), linear algebra, ridge and first-order optimization, exact arithmetic (Kronecker substitution) |
| [Models](core/Models/) | Model semantics: compositional architecture grammar `Models/Grammar/` (`Arch`), MLP, attention, transformer, residual |
| [Assumptions](core/Assumptions/) | The assumption space ([docs/atlas.md](../docs/atlas.md)): `Setting`, a learning problem on six axes (population, task, sampling, architecture, algorithm, objective), compositional `Optimizer`/`Objective`/`ProblemSetting` grammars, regions and `Holds`, named instances |
| [Theory](core/Theory/) | Theorems, grouped by what they are about (see below) |
| [Bridge](core/Bridge/) | Local-to-global testers, no-go limits, and quantitative `Near ε R` perturbation transfer |
| [Atlas](core/Atlas/) | Atlas manifests and master predictive-theory integration modules |
| [vendors](vendors/) | Narrow, provenance-recorded ports (StatLean, SLT) |

`Theory/` is grouped by the object a theorem studies. Independently of the folder, every theorem is classified by one of the four quantities (T1 identifiability, T2 approximation, T3 optimization, T4 statistics) and one of the three modalities (`upper`, `lower`, `universal`) of `Theory/Pillars.lean`; the classification is in `atlas/theorems/`.

| Folder | Studies | Contents |
| --- | --- | --- |
| [Function](core/Theory/Function/) | one fixed model | expressivity, attention head-ablation fidelity, logit stability |
| [Learning](core/Theory/Learning/) | data → chosen model | generalization: finite classes, covering, Rademacher, PAC-Bayes, MLP, attention and transformer risk |
| [Training](core/Theory/Training/) | the training run | gradient flow, dynamics, parameterization (NTK, μP), singular learning theory and the plateau |
| [Representation](core/Theory/Representation/) | internal features | features, Gram matrices, alignment, feature-learning advantage |
| [Agents](core/Theory/Agents/) | a policy in an environment | empty: agent systems, decision theory, causal inference |

Rules: no `sorry` outside declared open targets, and only `propext`, `Classical.choice` and `Quot.sound`. See [docs/contributing](../docs/contributing/).
