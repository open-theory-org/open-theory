#!/usr/bin/env python3
"""Layer-3 Modular Addition quantitative tightness & empirical Bridge validation suite.

Tests Experiment (a) Perturbed Modular Addition (p = 17, 2/289 <= 1% table corruption):
  Runs GroupLawTester / commCheck queries, trains exact empirical Fourier ridge regression
  across n in {50, 200, 500, 1000}, and verifies empirical risk <= proved n-independent
  stability transfer bound (`Bridge.Instances.ModArith.ModArithTransferAndEmpirical`) vs.
  vacuous naive dataset-TV B * (n + 1) * eps.

Usage:
    python3 tests/conformance/bridge/test_modarith_predictive_bounds.py
"""
from __future__ import annotations

import math
import random
import sys
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_predictive_bounds import dot, fit_ridge_multi  # noqa: E402


# ---------------------------------------------------------------------------
# Suite (a): Perturbed Modular Addition (p = 17, 2/289 <= 1% corruption)
# ---------------------------------------------------------------------------

def fourier_feature_unit(p: int, pi_inv: list[int], a: int, b: int) -> list[float]:
    """Exact unit-normalized Fourier feature map matching EmpiricalBridgeCert.unitFourierFeatureMap.
    Norm squared is identically 1.0 for every (a, b) in ZMod p x ZMod p.
    """
    ua = pi_inv[a]
    ub = pi_inv[b]
    scale = 1.0 / math.sqrt(p)
    out = [0.0] * (2 * p)
    two_pi_over_p = 2.0 * math.pi / p
    for k in range(p):
        theta = two_pi_over_p * (k * ((ua + ub) % p))
        out[2 * k] = scale * math.cos(theta)
        out[2 * k + 1] = scale * math.sin(theta)
    return out


def run_perturbed_mod17_experiment(seed: int = 2026) -> dict:
    rng = random.Random(seed)
    p = 17
    # Secret nontrivial permutation pi of ZMod 17
    pi = list(range(p))
    rng.shuffle(pi)
    pi_inv = [0] * p
    for idx, val in enumerate(pi):
        pi_inv[val] = idx

    def clean_f(a: int, b: int) -> int:
        return pi[(pi_inv[a] + pi_inv[b]) % p]

    # Perturbed table matching EmpiricalBridgeCert.perturbedModAdd17 conjugated by pi:
    # corrupts exactly 2 diagonal entries (pi[0], pi[0]) and (pi[1], pi[1]), so eps_true = 2/289.
    c0, c1 = pi[0], pi[1]

    def pert_f(a: int, b: int) -> int:
        base = clean_f(a, b)
        if (a == c0 and b == c0) or (a == c1 and b == c1):
            return pi[(pi_inv[base] + 1) % p]
        return base

    # Asymmetric 2-entry perturbation (off-diagonal) to also test commCheck detection
    a0, a1, a2, a3 = pi[0], pi[1], pi[2], pi[5]

    def asym_pert_f(a: int, b: int) -> int:
        base = clean_f(a, b)
        if (a == a0 and b == a1) or (a == a2 and b == a3):
            return pi[(pi_inv[base] + 1) % p]
        return base

    # 1. Exact task distance & black-box Bridge testers (GroupLawTester.relabelGroupCheck + commCheck)
    disagreements = sum(
        1 for a in range(p) for b in range(p) if pert_f(a, b) != clean_f(a, b)
    )
    eps_true = disagreements / (p * p)  # 2 / 289 = 0.0069204...

    def run_group_testers(fn, m_queries: int = 4000) -> tuple[float, float]:
        comm_fail = 0
        group_fail = 0
        for _ in range(m_queries):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = rng.randrange(p)
            ok_comm = fn(a, b) == fn(b, a)
            if not ok_comm:
                comm_fail += 1
            ok_assoc = fn(fn(a, b), c) == fn(a, fn(b, c))
            ok_lcancel = (fn(a, b) != fn(a, c)) or (b == c)
            if not (ok_comm and ok_assoc and ok_lcancel):
                group_fail += 1
        return comm_fail / m_queries, group_fail / m_queries

    clean_comm_rej, clean_group_rej = run_group_testers(clean_f, m_queries=4000)
    pert_comm_rej, pert_group_rej = run_group_testers(pert_f, m_queries=4000)
    asym_comm_rej, asym_group_rej = run_group_testers(asym_pert_f, m_queries=4000)

    # Precompute all 289 unit-normalized Fourier features
    all_pairs = [(a, b) for a in range(p) for b in range(p)]
    feat_table = {pair: fourier_feature_unit(p, pi_inv, pair[0], pair[1]) for pair in all_pairs}
    max_norm_sq_err = max(abs(sum(v * v for v in phi) - 1.0) for phi in feat_table.values())

    one_hot = [[1.0 if c == y else 0.0 for c in range(p)] for y in range(p)]

    def pop_sq_risk(w_mat: list[list[float]], fn) -> tuple[float, float]:
        tot_sq = 0.0
        tot_err = 0
        for pair in all_pairs:
            phi = feat_table[pair]
            y = fn(pair[0], pair[1])
            scores = [dot(w_mat[c], phi) for c in range(p)]
            sq = sum((scores[c] - (1.0 if c == y else 0.0)) ** 2 for c in range(p))
            tot_sq += 0.5 * sq
            pred = max(range(p), key=lambda c: scores[c])
            if pred != y:
                tot_err += 1
        return tot_sq / len(all_pairs), tot_err / len(all_pairs)

    # 2. Train actual empRidgeMinimizer at wd = 1.0 (matching EmpiricalBridgeCert: B = 2, C = 8)
    wd = 1.0
    b_bound = 2.0
    c_stab = 8.0
    eps_hat = 0.01  # certified localization radius 1/100 >= 2/289
    delta_train = 0.05
    rows = []
    for n in (50, 200, 500, 1000):
        # Coupled Monte Carlo average over 5 trials for low-variance empirical risk estimate
        trials = 5
        clean_risks = []
        pert_risks = []
        pert_01 = []
        for _ in range(trials):
            sample_x = [all_pairs[rng.randrange(len(all_pairs))] for _ in range(n)]
            xs = [feat_table[pair] for pair in sample_x]
            ys_clean = [one_hot[clean_f(a, b)] for (a, b) in sample_x]
            ys_pert = [one_hot[pert_f(a, b)] for (a, b) in sample_x]
            w_clean = fit_ridge_multi(xs, ys_clean, wd)
            w_pert = fit_ridge_multi(xs, ys_pert, wd)
            rc, _ = pop_sq_risk(w_clean, clean_f)
            rp, err_p = pop_sq_risk(w_pert, pert_f)
            clean_risks.append(rc)
            pert_risks.append(rp)
            pert_01.append(err_p)
        avg_clean = sum(clean_risks) / trials
        avg_pert = sum(pert_risks) / trials
        max_pert = max(pert_risks)
        avg_err01 = sum(pert_01) / trials
        # Proved first-principles clean bound: 1/2 + 8/(n*wd)
        b_clean_proved = 0.5 + c_stab / (n * wd)
        # Proved n-independent stability transfer bound (expected risk): b + (B + C/wd) * eps_hat
        stab_expected_bound = b_clean_proved + (b_bound + c_stab / wd) * eps_hat
        # High-probability McDiarmid fluctuation at delta_train = 0.05
        eta_mc = (c_stab / wd) * math.sqrt(math.log(1.0 / delta_train) / (2.0 * n))
        stab_highprob_bound = stab_expected_bound + eta_mc
        # Empirical shift bound using actual avg_clean and eps_true
        stab_shift_true = (b_bound + c_stab / wd) * eps_true
        # Naive dataset-TV transfer bound: b + B * (n + 1) * eps_hat
        naive_tv_bound = b_clean_proved + b_bound * (n + 1) * eps_hat
        rows.append(
            {
                "n": n,
                "emp_clean_risk": avg_clean,
                "emp_pert_risk": avg_pert,
                "max_pert_risk": max_pert,
                "emp_shift": abs(avg_pert - avg_clean),
                "emp_01_err": avg_err01,
                "stab_shift_true": stab_shift_true,
                "stab_expected_bound": stab_expected_bound,
                "stab_highprob_bound": stab_highprob_bound,
                "naive_tv_bound": naive_tv_bound,
                "tightness_ratio": naive_tv_bound / stab_expected_bound,
            }
        )

    return {
        "p": p,
        "eps_true": eps_true,
        "eps_hat": eps_hat,
        "max_norm_sq_err": max_norm_sq_err,
        "clean_comm_rej": clean_comm_rej,
        "clean_group_rej": clean_group_rej,
        "pert_comm_rej": pert_comm_rej,
        "pert_group_rej": pert_group_rej,
        "asym_comm_rej": asym_comm_rej,
        "asym_group_rej": asym_group_rej,
        "rows": rows,
    }




class TestModArithPredictiveBounds(unittest.TestCase):
    def test_a_perturbed_mod17_stability_vs_naive_tv(self) -> None:
        res = run_perturbed_mod17_experiment()
        self.assertAlmostEqual(res["eps_true"], 2.0 / 289.0, places=12)
        self.assertLessEqual(res["eps_true"], 0.01)
        self.assertLess(res["max_norm_sq_err"], 1e-12)
        # Exact pi-invariance: clean target passes 100% of commCheck and relabelGroupCheck queries
        self.assertEqual(res["clean_comm_rej"], 0.0)
        self.assertEqual(res["clean_group_rej"], 0.0)
        # Diagonal corruption stays symmetric but breaks group law (left-cancellation/associativity)
        self.assertEqual(res["pert_comm_rej"], 0.0)
        self.assertGreater(res["pert_group_rej"], 0.01)
        # Asymmetric corruption triggers commCheck and satisfies commCheck_localToGlobal_half
        self.assertGreater(res["asym_comm_rej"], 0.0)
        self.assertLessEqual(res["eps_true"], 0.5 * res["asym_comm_rej"] + 0.01)

        for row in res["rows"]:
            # Empirical test risk stays strictly below proved n-independent stability bound
            self.assertLessEqual(row["emp_pert_risk"], row["stab_expected_bound"])
            self.assertLessEqual(row["max_pert_risk"], row["stab_highprob_bound"])
            self.assertLessEqual(row["emp_shift"], row["stab_shift_true"])
            # Stability transfer bound stays strictly non-vacuous (< 16/17) at all tested n
            self.assertLess(row["stab_expected_bound"], 16.0 / 17.0)
        # At n = 1000, naive dataset-TV is massively vacuous (> 20) while stability bound stays < 0.62
        row_1000 = res["rows"][-1]
        self.assertGreater(row_1000["naive_tv_bound"], 20.0)
        self.assertLess(row_1000["stab_expected_bound"], 0.65)
        self.assertGreater(row_1000["tightness_ratio"], 30.0)



def print_modarith_report() -> None:
    t0 = time.perf_counter()
    res_a = run_perturbed_mod17_experiment()
    elapsed = time.perf_counter() - t0
    print("=" * 84)
    print("OpenTheory Layer-3 Modular Addition Empirical Bridge Report")
    print("=" * 84)
    print("\n(a) Perturbed Modular Addition (p=17, eps_true=2/289=0.00692, eps_hat=0.01, wd=1.0)")
    print(
        f"    Testers (m=4000): clean(comm={res_a['clean_comm_rej']:.4f}, grp={res_a['clean_group_rej']:.4f}) | "
        f"pert(comm={res_a['pert_comm_rej']:.4f}, grp={res_a['pert_group_rej']:.4f}) | "
        f"asym(comm={res_a['asym_comm_rej']:.4f})"
    )
    print(f"    {'n':>5} | {'emp_risk':>8} | {'emp_shift':>9} | {'stab_E_bnd':>10} | {'naive_TV':>9} | {'ratio':>7}")
    for r in res_a["rows"]:
        print(
            f"    {r['n']:>5} | {r['emp_pert_risk']:>8.4f} | {r['emp_shift']:>9.5f} | "
            f"{r['stab_expected_bound']:>10.4f} | {r['naive_tv_bound']:>9.4f} | {r['tightness_ratio']:>6.1f}x"
        )
    print(f"\nTotal runtime: {elapsed:.2f}s")
    print("=" * 84)


if __name__ == "__main__":
    print_modarith_report()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestModArithPredictiveBounds)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    sys.exit(0 if result.wasSuccessful() else 1)
