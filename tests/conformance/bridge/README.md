# Bridge Testers Conformance Harness

Numerical conformance harness for the property and two-sample testers formalized in
`formal/core/Bridge/`. It mirrors the Lean definitions in pure Python (standard
library only, fixed random seeds) and cross-checks completeness, Hoeffding
soundness, and exact local-to-global distance bounds on synthetic planted
families with exact enumerated distances.

## Files

| File | Role |
| --- | --- |
| `testers.py` | Generic IID local-check tester (`violations <= tau * m`), Hoeffding bounds, concrete checks, and exact `Fraction` distance/rejection oracles. |
| `planted.py` | Synthetic planted families (in-region, `eps`-corrupted, far-from-region) and exhaustive/enumerated function pools for small domains. |
| `run.py` | CLI runner printing the full conformance table, statistical justifications, and exhaustive local-to-global cross-checks. Exits non-zero on any `FAIL`. |
| `../../unit/test_bridge_testers.py` | Fast `unittest` suite (`< 20 s`) verifying oracles, boundary rules, fast conformance subset, and local-to-global cross-checks. |

## Alignment with `formal/core/Bridge/`

| Tester | Python check & query law | Lean declaration | Local-to-global constant |
| --- | --- | --- | --- |
| Generic tester | `m` IID queries `q ~ Q`, accept iff `violations <= tau * m` | `OpenTheory.Bridge.{violations,Accepts,accepts_of_forall,accept_le,locate}` (`Basic.lean`, `Tester.lean`) | — |
| Linearity (`F_2^d`) | `x, y ~ Unif(F_2^d)`, `f(x) + f(y) == f(x + y) mod 2` | `OpenTheory.Bridge.Linearity.{rej,dist,rej_eq_zero_of_isAddHom,blr}`, `Bridge.{linearityCheck,linearity_localToGlobal,locate_linearity}` | `c = 1` (proved) |
| Group invariance (`cyclic_shift`, `Z_p` anti-translation / shift) | `x ~ Unif(X)`, `g ~ Unif(G)`, `f(g · x) == f(x)` | `OpenTheory.Bridge.Invariance.invariance_localToGlobal` | `c = 1` (tight: `1 - max p_y <= 1 - sum p_y^2`) |
| `Z_p^2` additivity (modular addition) | `x, y ~ Unif(Z_p^2)`, `f(x) + f(y) == f(x + y) mod p` | `OpenTheory.Bridge.LinearityZMod.{rej,dist,blr,modularAddition_complete}`, `ModularAddition.target_isAddHom` | `c = (3 − √5)/2` when `rej < 1/6` (proved) |
| `k`-junta outside `J` | `x ~ Unif({0,1}^d)`, `i ~ Unif(J^c)`, `f(x^{oplus i}) == f(x)` | `OpenTheory.Bridge.Junta.{flipAt,flipRej,flipRej_eq_zero_of_junta,exists_junta_dist_le}`, `Assumptions.Task.Junta` | `c = |J^c| / 2` (proved) |
| Permutation symmetry | Uniform Boolean input and uniform coordinate permutation | `OpenTheory.Bridge.symmetryCheck`, `OpenTheory.Bridge.symmetry_localToGlobal` | `c = 1` (proved) |
| Generator votes | Uniform shift `y`, check `f(eᵢ + y) − f(y) = 1 mod p`, accept at violation threshold `1/2 − t` | `OpenTheory.Bridge.Demo.generatorCheck`, `OpenTheory.Bridge.Demo.generator_accept_le` (one vote at a time; the joint event of `locate_groupLaw` is not exercised) | Hoeffding tail when the vote rate is at most `1/2` |
| Lipschitz on all pairs | Uniform ordered pairs on the grid, including the diagonal | `OpenTheory.Bridge.Lipschitz.lipschitz_localToGlobal` | `c = N` (proved) |
| Lipschitz local pairs | Uniform ordered pairs of distance at most `r` | `OpenTheory.Bridge.lipschitzCheck` predicate with a restricted query law outside the all-pairs theorem | — |
| Two-sample shift | Independent IID samples of size `m` from each law, accept iff the maximum absolute test mean gap is at most `τ` | `OpenTheory.Bridge.Sampling.statistic`, `OpenTheory.Bridge.Sampling.Accepts`, `OpenTheory.Bridge.Sampling.soundness`, `OpenTheory.Bridge.Sampling.completeness` | `4 × \|𝒯\| × exp(−2ms²)` tail bound |

## Conformance Assertions & Statistical Justification

1. **Completeness** (`Bridge.accepts_of_forall`): Every in-region planted function
   has exact `rej(f) = 0` and exact `dist(f) = 0`, so `violations = 0 <= tau * m`
   on every run (empirical acceptance rate must equal `1.0000`).
2. **Soundness** (`Bridge.accept_le`): If `exact_rej(f) >= tau + t` (`t > 0`),
   Hoeffding's inequality guarantees `P(accept) <= exp(-2 m t^2)`. Over `R`
   independent runs with fixed seeds, the empirical acceptance rate must satisfy
   `emp_rate <= exp(-2 m t^2) + slack`. By Hoeffding on the `R` repeats, the
   probability of a spurious exceedance is at most `exp(-2 R slack^2)`:
   - Full mode (`m = 80, tau = 0.05, R = 500, slack = 0.07`): `< 0.0075`.
   - Fast mode (`m = 60, tau = 0.05, R = 250, slack = 0.09`): `< 0.0175`.
3. **Local-to-global (BLR linearity, `c = 1`)**: Exact `Fraction` verification of
   `exact_dist(f) <= exact_rej(f)` over all `2^(2^d)` Boolean functions on
   `F_2^d` for `d = 1, 2, 3, 4` (4 + 16 + 256 + 65,536 functions in full mode;
   `d <= 3` exhaustive + 280 planted `d = 4` functions in fast mode).
4. **Local-to-global (invariance, `c = 1`)**: Exact `Fraction` verification of
   `exact_dist(f) <= c * exact_rej(f)` exhaustively on cyclic shifts (`d = 2, 3`)
   and 1D `Z_p` shifts (`p = 3, 5, 7`), plus planted/seeded pools on `F_2^4` and
   `Z_5^2` modular-addition anti-translations.
5. **Local-to-global (modular additivity)**. For `r = rej < 1/6`, check
   `3r − 2d ≥ 0` and `(3r − 2d)² ≥ 5r²` with exact fractions. The
   pool includes single-entry corruptions at every input of `Z_5^2`.
6. **Local-to-global (permutation symmetry and Lipschitz)**. Check `dist ≤ rej`
   on every Boolean function on `F_2^3` and `dist ≤ N × rej` on planted grid
   functions with all `N²` ordered queries.
7. **Generator votes and sampling shift**. Each coordinate vote uses `τ = 1/2 − t`.
   For two-sample cases the population gap is exact. When it exceeds `τ + 2s`,
   check the empirical acceptance tail. When it is at most `τ − 2s`, check the
   empirical rejection tail. Both checks add the Monte Carlo slack to the Lean
   bound.

The report identifies the Lean declaration mirrored by each row. For generator
rows, the distance is to functions that always return the prescribed vote for
that coordinate generator.

## Running

```bash
# Full conformance harness (~1.5 s)
uv run --python 3.12 --no-project python tests/conformance/bridge/run.py

# Fast subset (~0.4 s)
uv run --python 3.12 --no-project python tests/conformance/bridge/run.py --fast

# Unit test discovery
uv run --python 3.11 --no-project python3 -m unittest discover -s tests/unit -p 'test_*.py'
```
