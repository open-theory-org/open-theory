#!/usr/bin/env python3
"""The chain data -> certified region -> theorem -> guarantee, run on data.

Each row names the Lean theorem whose formula it evaluates (README.md says which numbers are
proved bounds and which are measurements):

  (a) sparse parity on F2^d, fixed threshold   OpenTheory.Bridge.Demo.sparseParity_chain
      sparse parity, first accepting threshold OpenTheory.Bridge.Demo.sparseParity_chain_adaptive
  (b) modular addition mod p, additive region  OpenTheory.Bridge.Demo.modularAddition_chain
      modular addition, exact group law        OpenTheory.Bridge.Demo.modularAddition_chain_exact
  (c) scikit-learn 8x8 digits                  OpenTheory.Bridge.Demo.heldout_certificate

What the theorems give is a bound on a JOINT event for a fixed setting and a fixed threshold:
Pr(the tester accepts AND the certificate is false) <= max(exp(-2 m t^2), delta) (adaptive:
K exp(-2 m t^2) + delta). It is not a conditional probability given acceptance. The numbers
printed for one seeded run are evaluations of the theorems' formulas at that run's outcome.
Certified bounds are always rounded UP.

The Lean theorems are about a fixed noiseless target f. "Label noise" here is therefore a fixed
corruption: the labels of a fixed random set of inputs (density about eps, drawn once from a
seed) are changed. Such an f is at distance AT MOST the corrupted fraction from the region (the
clean target is one member of the region); that distance is what the tester measures. Fresh
per-example noise is not covered by the theorems.

Run:  uv run --python 3.12 --no-project --with numpy python examples/bridge_chain/run.py
"""
import json
import math
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "results.json"

DELTA = 0.05                 # learning failure probability (delta in the theorems)
T = 0.02                     # tester slack t
M = math.ceil(math.log(1 / DELTA) / (2 * T ** 2))   # exp(-2 m t^2) <= DELTA
NOISE = [0.0, 0.01, 0.05]
KAPPA = (3 - math.sqrt(5)) / 2                      # BLR constant over Z/p (LinearityZMod.blr)


def up(x, places=6):
    """Round a certified upper bound UP (so the rounded number is still a valid bound)."""
    if x is None:
        return None
    return math.ceil(x * 10 ** places) / 10 ** places


FAIL_FIXED = max(math.exp(-2 * M * T ** 2), DELTA)   # joint failure bound, fixed threshold


def tester(violations, m, tau):
    """Bridge.Accepts: at most tau * m failed queries."""
    return violations <= tau * m


# ---------------------------------------------------------------- (a) sparse parity

def wht(a):
    """Unnormalized Walsh-Hadamard transform: out[w] = sum_x a[x] (-1)^{<w, x>}."""
    a = a.astype(np.float64).copy()
    h = 1
    while h < len(a):
        a = a.reshape(-1, 2, h)
        a = np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], axis=1).reshape(-1)
        h *= 2
    return a


def popcount_parity(v):
    v = v.copy()
    out = np.zeros_like(v)
    while np.any(v):
        out ^= v & 1
        v >>= 1
    return out


def sparse_parity(d=20, k=3, n=20_000, taus=(0.0, 0.05, 0.2), seed=0):
    rng = np.random.default_rng(seed)
    N = 1 << d
    J = sorted(rng.choice(d, size=k, replace=False).tolist())
    wJ = sum(1 << i for i in J)
    xs = np.arange(N, dtype=np.int64)
    clean = popcount_parity(xs & wJ).astype(np.int8)
    eps_bound = 2 * math.sqrt((d * math.log(2) + math.log(2 / DELTA)) / (2 * n))
    rows = []
    for eps in NOISE:
        r = np.random.default_rng(seed + 1 + int(eps * 1000))
        flip = (r.random(N) < eps).astype(np.int8)     # fixed corruption: f is deterministic
        f = clean ^ flip
        F = 1.0 - 2.0 * f                               # (-1)^f
        Fhat = wht(F) / N
        dist = (1 - Fhat.max()) / 2                     # exact distance to the parities
        rej = (1 - np.sum(Fhat ** 3)) / 2               # exact BLR rejection rate
        # tester: m uniform query pairs (x, y), check f(x) + f(y) = f(x + y)
        qx, qy = r.integers(0, N, M), r.integers(0, N, M)
        viol = int(np.sum((f[qx] ^ f[qy]) != f[qx ^ qy]))
        # learner: n IID examples, ERM over all 2^d parities (exact, by Walsh-Hadamard)
        sx = r.integers(0, N, n)
        counts = np.bincount(sx, weights=F[sx], minlength=N)
        corr = wht(counts)                              # n - 2 * (training errors of w)
        w = int(np.argmax(corr))
        train_err = (n - corr[w]) / (2 * n)
        pred = popcount_parity(xs & w).astype(np.int8)
        risk = float(np.mean(pred != f))                # exact population risk of ERM
        common = dict(noise=eps, corrupted_fraction=float(flip.mean()),
                      exact_dist_to_region=float(dist), exact_rejection_rate=float(rej),
                      violations=viol, queries=M, erm_found_J=(w == wJ),
                      erm_training_error=float(train_err), erm_population_risk=risk)
        for tau in taus:
            acc = tester(viol, M, tau)
            rows.append(dict(common, tau=tau, lean_theorem="sparseParity_chain", accepted=bool(acc),
                             certified_region=up(tau + T) if acc else None,
                             certified_risk_bound=up(tau + T + eps_bound) if acc else None,
                             joint_failure_bound=up(FAIL_FIXED)))
        # the same queries, threshold chosen after the fact: the first accepting one on the grid
        first = next((tau for tau in taus if tester(viol, M, tau)), None)
        rows.append(dict(common, tau=f"first of {list(taus)}" if first is None else f"first={first}",
                         lean_theorem="sparseParity_chain_adaptive", accepted=first is not None,
                         certified_region=up(first + T) if first is not None else None,
                         certified_risk_bound=up(first + T + eps_bound) if first is not None else None,
                         joint_failure_bound=up(len(taus) * math.exp(-2 * M * T ** 2) + DELTA)))
    return dict(d=d, k=k, J=J, n=n, m=M, t=T, delta=DELTA, thresholds=list(taus),
                learning_term=eps_bound, rows=rows)


# ---------------------------------------------------------------- (b) modular addition

def modular_addition(p=97, n=5_000, taus=(0.0, 0.05, 0.14), seed=1):
    assert all(tau + T <= 1 / 6 for tau in taus), "BLR over Z/p needs tau + t <= 1/6"
    a, b = np.meshgrid(np.arange(p), np.arange(p), indexing="ij")
    a, b = a.reshape(-1), b.reshape(-1)                 # all p^2 inputs, index i = a p + b
    clean = (a + b) % p
    eps_bound = 2 * math.sqrt((2 * math.log(p) + math.log(2 / DELTA)) / (2 * n))
    rows = []
    for eps in NOISE:
        r = np.random.default_rng(seed + 1 + int(eps * 1000))
        bad = r.random(p * p) < eps
        f = np.where(bad, (clean + r.integers(1, p, p * p)) % p, clean)   # fixed corruption
        # exact rejection rate of the additivity check, over all (x, y) pairs
        idx = lambda u, v: u * p + v
        rej_num = 0
        for i in range(p * p):                          # row x = i, all y at once
            s1, s2 = (a[i] + a) % p, (b[i] + b) % p
            rej_num += int(np.sum((f[i] + f) % p != f[idx(s1, s2)]))
        rej = rej_num / (p * p) ** 2
        qx, qy = r.integers(0, p * p, M), r.integers(0, p * p, M)
        viol = int(np.sum((f[qx] + f[qy]) % p != f[idx((a[qx] + a[qy]) % p, (b[qx] + b[qy]) % p)]))
        # learner: n IID examples, ERM over all p^2 parameters (alpha, beta)
        sx = r.integers(0, p * p, n)
        sa, sb, sy = a[sx], b[sx], f[sx]
        best, best_err = None, None
        for al in range(p):
            pred = (al * sa[None, :] + np.arange(p)[:, None] * sb[None, :]) % p
            errs = np.sum(pred != sy[None, :], axis=1)
            be = int(np.argmin(errs))
            if best_err is None or errs[be] < best_err:
                best, best_err = (al, be), int(errs[be])
        risk = float(np.mean((best[0] * a + best[1] * b) % p != f))
        dist_law = float(np.mean(clean != f))          # exact distance to the group law (1, 1)
        erm_to_law = float(np.mean((best[0] * a + best[1] * b) % p != clean))
        # generator vote tests (GroupLaw.generatorCheck): f(x + y) - f(y) = 1 at x = (1,0), (0,1),
        # each on its own m uniform shifts y; accept at violation threshold 1/2 - t
        votes = []
        for gx in ((1, 0), (0, 1)):
            y = r.integers(0, p * p, M)
            shifted = idx((a[y] + gx[0]) % p, (b[y] + gx[1]) % p)
            votes.append(int(np.sum((f[shifted] - f[y]) % p != 1)))
        votes_ok = all(tester(v, M, 0.5 - T) for v in votes)
        common = dict(noise=eps, corrupted_fraction=float(bad.mean()), dist_to_group_law=dist_law,
                      exact_rejection_rate=rej, violations=viol, queries=M,
                      erm_parameters=list(best), erm_is_group_law=(best == (1, 1)),
                      erm_training_error=best_err / n, erm_population_risk=risk,
                      erm_dist_to_group_law=erm_to_law)
        for tau in taus:
            acc = tester(viol, M, tau)
            rows.append(dict(common, tau=tau, lean_theorem="modularAddition_chain", accepted=bool(acc),
                             certified_region=up(KAPPA * (tau + T)) if acc else None,
                             certified_risk_bound=up(KAPPA * (tau + T) + eps_bound) if acc else None,
                             joint_failure_bound=up(FAIL_FIXED)))
            acc3 = acc and votes_ok
            eta = KAPPA * (tau + T)
            rows.append(dict(common, tau=tau, lean_theorem="modularAddition_chain_exact",
                             vote_violations=votes, accepted=bool(acc3),
                             certified_region=up(eta) if acc3 else None,
                             certified_erm_dist_to_group_law=up(2 * eta + eps_bound) if acc3 else None,
                             joint_failure_bound=up(FAIL_FIXED)))
    return dict(p=p, n=n, m=M, t=T, delta=DELTA, kappa=KAPPA, thresholds=list(taus),
                learning_term=eps_bound, rows=rows)


# ---------------------------------------------------------------- (c) real dataset

def real_world():
    sys.path.insert(0, str(ROOT / "methods" / "statistical"))
    from pacbayes_mlp_certificate import error_count  # noqa: E402
    import binomial_bound  # noqa: E402
    art = json.loads((ROOT / "examples/certified_accuracy/model/pacbayes_digits64.json").read_text())
    rows = art["heldout_rows"]
    n, k = len(rows), error_count(art["model"], rows)
    a = binomial_bound.tightest_bound(n, k, 10_000, 20)
    return dict(dataset="scikit-learn 8x8 digits (sklearn.datasets.load_digits), 1797 images",
                split="seeded permutation of the fixed corpus: 1400 train, 397 held out "
                      "(without replacement)",
                assumption="IID superpopulation: the 397 held-out rows are treated as IID draws "
                           "from the deployment law; this is assumed, not established",
                heldout=n, errors=k, heldout_error=k / n,
                certified_risk_bound=a / 10_000,                  # integer basis points, exact
                failure_bound=1 / 20, lean_theorem="heldout_certificate",
                kernel_checked_by="python3 examples/certified_accuracy/certify.py")


CERTIFIED = {"certified_region", "certified_risk_bound", "certified_erm_dist_to_group_law",
             "joint_failure_bound"}


def show(title, res, keys, which):
    print(f"\n{title}")
    print("  " + " | ".join(f"{k:>12}" for k in keys))
    for r in res["rows"]:
        if r["lean_theorem"] in which:
            print("  " + " | ".join(f"{fmt(r.get(k), k in CERTIFIED):>12}" for k in keys))


def fmt(v, certified=False):
    if v is None:
        return "-"
    if isinstance(v, float):
        return f"{up(v, 4):.4f}" if certified else f"{v:.4f}"
    return str(v)


def main():
    t0 = time.time()
    a = sparse_parity()
    print("Each row: for this fixed setting and threshold, Pr(accept AND certificate false) <= "
          "joint_failure_bound (a joint event, not a conditional). Certified numbers rounded UP.")
    print(f"\n(a) sparse parity d={a['d']} k={a['k']} J={a['J']}: n={a['n']} examples, m={a['m']} "
          f"query pairs, t={T}, delta={DELTA}")
    keys = ["noise", "tau", "violations", "accepted", "certified_risk_bound", "joint_failure_bound",
            "erm_population_risk", "exact_dist_to_region"]
    show("    fixed threshold (Lean: sparseParity_chain)", a, keys, {"sparseParity_chain"})
    show("    first accepting threshold (Lean: sparseParity_chain_adaptive)", a, keys,
         {"sparseParity_chain_adaptive"})
    b = modular_addition()
    print(f"\n(b) modular addition p={b['p']}: n={b['n']}, m={b['m']}, t={T}, delta={DELTA}")
    show("    additive region (Lean: modularAddition_chain)", b,
         ["noise", "tau", "violations", "accepted", "certified_risk_bound", "joint_failure_bound",
          "erm_population_risk", "dist_to_group_law"], {"modularAddition_chain"})
    show("    group law, three tests (Lean: modularAddition_chain_exact)", b,
         ["noise", "tau", "vote_violations", "accepted", "certified_erm_dist_to_group_law",
          "joint_failure_bound", "erm_dist_to_group_law", "dist_to_group_law"],
         {"modularAddition_chain_exact"})
    c = real_world()
    print(f"\n(c) {c['dataset']}: {c['errors']}/{c['heldout']} held-out errors. Under the IID "
          f"superpopulation assumption, Pr(held-out errors <= {c['errors']}/{c['heldout']} AND risk > "
          f"{c['certified_risk_bound']:.2%}) <= 1/20 (Lean: heldout_certificate). The split is a "
          f"seeded permutation of a fixed corpus, so IID is assumed, not established.")
    OUT.write_text(json.dumps(dict(sparse_parity=a, modular_addition=b, real_world=c), indent=1) + "\n")
    print(f"\nwrote {OUT.relative_to(ROOT)} in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
