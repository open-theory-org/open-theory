# The chain: data → certified region → theorem → guarantee

This is the first end-to-end chain in OpenTheory where every step is a kernel-checked theorem.
A tester queries an unknown task and certifies the region it lies in. A learning theorem proved
on that region then bounds the population risk of the trained model.

```bash
uv run --python 3.12 --no-project --with numpy python examples/bridge_chain/run.py   # about 2 s
```

The script writes [results.json](results.json). Seeds are fixed, so the output is deterministic.
Every row names the Lean theorem whose formula it evaluates (`lean_theorem`).

## What a certificate means

Every theorem here bounds the probability of a **joint event**. Fix the setting and the
threshold. Then, over the random queries and the random training sample,

> Pr(the tester accepts **and** the certificate is false) ≤ max(exp(−2mt²), δ).

The certificate is the stated region together with the stated risk bound. For the
first-accepting-threshold rows, the right-hand side is `K·exp(−2mt²) + δ`. This is **not** a
conditional probability given acceptance. A tester that almost never accepts satisfies the bound
trivially. A rejected row makes no claim at all.

The run uses `t = 0.02`, `m = 3745` (so `exp(−2mt²) ≈ 0.04998`) and `δ = 0.05`. The joint failure
bound is therefore 0.05 for a fixed threshold and 0.20 for the adaptive rows (`K = 3`). The
numbers of one seeded run are **evaluations of the theorems' formulas at that run's outcome**.
They are not observed frequencies. `run.py` rounds every certified bound **up**: to 10⁻⁶ in the
JSON file and to 10⁻⁴ on screen.

## The Lean theorems (`formal/core/Bridge/Demo/`)

| Rows | Lean theorem | Joint failure bound | Assumptions |
| --- | --- | --- | --- |
| (a) fixed `τ` | `OpenTheory.Bridge.Demo.sparseParity_chain` | `max(e^{−2mt²}, δ)` | uniform population on `𝔽₂^d`, noiseless task, IID sampling, parity architecture, 0-1 loss, any ERM |
| (a) first accepting `τ` on a grid of `K` | `OpenTheory.Bridge.Demo.sparseParity_chain_adaptive` (`Thresholds.lean`) | `K e^{−2mt²} + δ` | same |
| (b) additive region | `OpenTheory.Bridge.Demo.modularAddition_chain` | `max(e^{−2mt²}, δ)` | uniform population on `(ℤ/p)²`, noiseless task, IID sampling, architecture `a x₁ + b x₂`, 0-1 loss, any ERM, `τ + t ≤ 1/6` |
| (b) exact group law, three tests | `OpenTheory.Bridge.Demo.modularAddition_chain_exact` (`GroupLaw.lean`), location step `locate_groupLaw` | `max(e^{−2mt²}, δ)` | same, plus two sampled generator-vote tests, each on its own `m` queries |
| (c) real data | `OpenTheory.Bridge.Demo.heldout_certificate` (`RealWorld.lean`) | `δ = 1/20` | **IID superpopulation assumption** (see below); no structure on population or task; fixed model |

All of these specialize the generic `OpenTheory.Bridge.Chain.chain` (`Chain.lean`). That theorem
combines the bridge step `Chain.locate_below` with the T4 theorem `Chain.erm_risk_le_of_near`.

Formulas for a fixed threshold `τ`:
- (a) Region `Near(τ + t)` of the additive maps. Risk bound
  `τ + t + 2√((d log 2 + log(2/δ))/(2n))`.
- (b) Region `Near(κ(τ + t))` of the additive maps, with `κ = (3 − √5)/2`. Risk bound
  `κ(τ + t) + 2√((2 log p + log(2/δ))/(2n))`.
- (b, exact) The target is within `η = κ(τ + t)` of `(a, b) ↦ a + b`. The ERM predictor is within
  `2η + 2√((2 log p + log(2/δ))/(2n))` of it, in disagreement rate.

## Proved bounds vs measurements

| Column | Status |
| --- | --- |
| `certified_region`, `certified_risk_bound`, `certified_erm_dist_to_group_law`, `joint_failure_bound` | **proved**: the Lean theorem's formula at the run's parameters, rounded up. The certificate is the accepted row's claim, with the joint failure bound above. |
| `accepted`, `violations`, `vote_violations` | the testers' outcome on this draw. This is the input to the theorem. |
| `erm_population_risk`, `erm_dist_to_group_law` | measured, exact. The population is uniform on a finite space, so these are computed over every input. |
| `exact_dist_to_region`, `exact_rejection_rate` (a) | measured, exact, via the Walsh–Hadamard transform: `dist = (1 − max F̂)/2`, `rej = (1 − Σ F̂³)/2`. The certificate does not use them. |
| `dist_to_group_law`, `exact_rejection_rate` (b) | measured, exact, by enumeration. The certificate does not use them. |
| `corrupted_fraction` | the realized fraction of corrupted inputs, an upper bound on the target's distance to the region |
| (c) `certified_risk_bound` | **proved** under the IID assumption (exact binomial tail). Python computes the number. `examples/certified_accuracy/certify.py` has the Lean kernel re-check the error count and the tail inequality. |

## What one run gives

Each line below evaluates a theorem's formula on this seeded run. Each holds in the joint-event
sense above.
- **Clean target.**
  - Parity, `d = 20`: the tester accepts at `τ = 0`, and the certified risk bound is `≤ 6.19%`.
  - Modular addition, `p = 97`: same, with bound `≤ 7.94%`.
  - The measured risk is `0` in both cases.
  - With the vote tests, the ERM predictor is certified within `≤ 8.70%` of the group law.
- **1% of labels corrupted.**
  - `τ = 0` rejects, so no claim is made.
  - `τ = 0.05` accepts and certifies `≤ 11.19%` (parity) or `≤ 9.84%` (modular addition).
  - The measured risk is about `1%`.
- **5% corrupted.** Only the largest thresholds accept.
- **The gap between bound and measurement** has two sources:
  - The BLR constant: rejection ≈ 3 × distance, while the theorem only uses `distance ≤ rejection`.
  - The finite-class term `2√(…)`.

## Real data (c): an explicit IID assumption

The dataset is the scikit-learn 8×8 digits (`sklearn.datasets.load_digits`, 1797 images).
`examples/certified_accuracy` split it by a **seeded permutation of this fixed corpus**: 1400
training rows and 397 held-out rows, drawn without replacement. `heldout_certificate` assumes the
held-out rows are IID draws from the law on which the risk is measured.

The result therefore reads as follows: **under the assumption that the held-out rows are IID draws
from a superpopulation (the deployment law)**, the model has 16 errors on 397 held-out rows and
`Pr(≤ 16 errors and risk > 6.06%) ≤ 1/20`. That is, 6.06% is a 95% upper confidence bound on the
superpopulation risk. The split does not establish this assumption. For a finite-population
statement about the corpus itself, see the design-based certificates
(`Foundations.Probability.DesignSampling`), which are not used here.

## What is NOT proved (read before quoting numbers)

- **Thresholds.** A fixed-threshold row is a certificate only if `τ` was fixed before the
  queries were drawn. The rows labelled `first=…` use `sparseParity_chain_adaptive`, which pays
  for choosing the smallest accepting threshold on the grid: `K·exp(−2mt²) + δ`. There is no
  adaptive version for modular addition, so its rows are fixed-threshold only.
- **Noise is a fixed corruption, not random noise.** The theorems assume a noiseless task
  (`Task.Deterministic`). "Noise ε" here changes the labels of a fixed random set of inputs,
  drawn once from a seed. The target is then a deterministic function. Its distance to the
  region is **at most** the corrupted fraction, because the clean target lies in the region.
  Fresh per-example label noise (a noisy kernel) is not covered. `Assumptions.Near` has no task
  distance for kernels.
- **Sampling is IID.** Training examples and queries are drawn with replacement. The grokking
  protocol for modular addition samples without replacement
  (`Instances.ModularAddition.region`), and that protocol is not covered.
- **The learner is an exact ERM.** Over all `2^20` parities it is computed with the
  Walsh–Hadamard transform. Over all `97²` maps `a x₁ + b x₂` it is computed by enumeration. The
  theorems say nothing about gradient-trained networks.
- **Real data (c)** gets only the structure-free held-out certificate for one fixed model, under
  the IID assumption. No tester places an unknown real task in a region, so no learning theorem
  of a region applies to it.
