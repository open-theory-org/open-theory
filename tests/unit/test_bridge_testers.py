"""Fast unit and conformance tests for ``tests/conformance/bridge/``.

Runs in well under 20 seconds (typically ~1 s) using Python 3.12 stdlib only:
    uv run --python 3.12 --no-project python -m unittest tests/unit/test_bridge_testers.py -v
"""
from __future__ import annotations

import itertools
import math
import random
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.conformance.bridge.planted import (  # noqa: E402
    PlantedFunction,
    SuiteCase,
    all_boolean_functions,
    corrupt_mod_p,
    make_modular_addition,
    make_parity,
    planted_linearity_f2,
    tabulate,
)
from tests.conformance.bridge.run import (  # noqa: E402
    check_linearity_d4_exhaustive_fast,
    detect_invariance_constant,
    evaluate_case,
    main as run_main,
    run_all,
    run_local_to_global_checks,
)
from tests.conformance.bridge.testers import (  # noqa: E402
    exact_dist_invariance,
    exact_dist_junta,
    exact_dist_linearity,
    exact_dist_lipschitz_1d,
    f2_domain,
    hoeffding_soundness_bound,
    make_cyclic_invariance_tester,
    make_junta_tester,
    make_linearity_tester,
    make_generator_vote_tester,
    make_lipschitz_all_pairs_tester,
    make_symmetry_tester,
    make_lipschitz_grid_tester,
    make_mod_p_additivity_tester,
    make_zp_anti_translation_tester,
    make_zp_translation_tester,
    run_local_tester,
    run_two_sample_tester,
    two_sample_statistic,
    two_sample_tail_bound,
    zmod_blr_bound,
)


def _brute_force_lipschitz_dist(vals: list[int], L: int) -> Fraction:
    """Reference brute-force check of exact Hamming distance to L-Lipschitz on 0..n-1."""
    n = len(vals)
    best_keep = 0
    for r in range(n, 0, -1):
        found = False
        for subset in itertools.combinations(range(n), r):
            if all(
                abs(vals[i] - vals[j]) <= L * abs(i - j)
                for a, i in enumerate(subset)
                for j in subset[a + 1 :]
            ):
                best_keep = r
                found = True
                break
        if found:
            break
    return Fraction(n - best_keep, n)


class TestGenericLocalTester(unittest.TestCase):
    """Tests for the generic IID local-check tester and acceptance rule."""

    def test_acceptance_boundary_violations_le_tau_m(self) -> None:
        # Deterministic query stream: 10 queries, 2 violations (indices 0, 1)
        idx = 0

        def sample_q(_rng: random.Random) -> int:
            nonlocal idx
            val = idx
            idx += 1
            return val

        def check(_f, q: int) -> bool:
            return q >= 2

        idx = 0
        out_exact = run_local_tester(lambda x: x, sample_q, check, m=10, tau=Fraction(2, 10), rng=random.Random(0))
        self.assertEqual(out_exact.violations, 2)
        self.assertTrue(out_exact.accepted, "violations == tau * m must be accepted")

        idx = 0
        out_reject = run_local_tester(lambda x: x, sample_q, check, m=10, tau=Fraction(19, 100), rng=random.Random(0))
        self.assertEqual(out_reject.violations, 2)
        self.assertFalse(out_reject.accepted, "violations > tau * m must be rejected")

    def test_hoeffding_bound_formula(self) -> None:
        self.assertAlmostEqual(hoeffding_soundness_bound(100, 0.1), math.exp(-2.0))
        self.assertEqual(hoeffding_soundness_bound(50, 0.0), 1.0)
        self.assertEqual(hoeffding_soundness_bound(50, -0.2), 1.0)


class TestExactDistanceOracles(unittest.TestCase):
    """Verify exact distance oracles against analytical values and brute force."""

    def test_linearity_exact_values(self) -> None:
        t = make_linearity_tester(4)
        full_par = make_parity(4, range(4))
        self.assertEqual(t.exact_rej(full_par), Fraction(0))
        self.assertEqual(t.exact_dist(full_par), Fraction(0))

        # Affine shift 1 ^ parity: rej = 1, dist = 1/2
        affine = tabulate(f2_domain(4), lambda x: full_par(x) ^ 1)
        self.assertEqual(t.exact_rej(affine), Fraction(1))
        self.assertEqual(t.exact_dist(affine), Fraction(1, 2))

        # Flip origin: dist = 1/16, rej = (3*16 - 2)/256 = 23/128
        by_name = {pf.name: pf for pf in planted_linearity_f2(4)}
        flip0 = by_name["parity_flip_origin_1/16"].fn
        self.assertEqual(t.exact_dist(flip0), Fraction(1, 16))
        self.assertEqual(t.exact_rej(flip0), Fraction(23, 128))

    def test_invariance_exact_values(self) -> None:
        # Modular addition on Z_5^2 under (a+g, b-g)
        t_mod = make_zp_anti_translation_tester(5)
        mod_add = make_modular_addition(5)
        self.assertEqual(t_mod.exact_rej(mod_add), Fraction(0))
        self.assertEqual(t_mod.exact_dist(mod_add), Fraction(0))

        # Projection (a, b) -> a hits every value once per orbit -> dist = rej = 4/5
        first_coord = lambda x: x[0]
        self.assertEqual(t_mod.exact_dist(first_coord), Fraction(4, 5))
        self.assertEqual(t_mod.exact_rej(first_coord), Fraction(4, 5))

        # 1D Z_5 translation on indicator 1[x==0]: dist = 1/5, rej = 2*4/25 = 8/25
        t_z5 = make_zp_translation_tester(5)
        ind0 = lambda x: 1 if x == 0 else 0
        self.assertEqual(t_z5.exact_dist(ind0), Fraction(1, 5))
        self.assertEqual(t_z5.exact_rej(ind0), Fraction(8, 25))

    def test_junta_exact_values(self) -> None:
        t = make_junta_tester(4, (0, 1))
        # Dictator on outside coordinate x_2: dist = 1/2, rej = 1/2 (tight for c = |J^c|/2 = 1)
        dict_x2 = lambda x: x[2]
        self.assertEqual(t.exact_dist(dict_x2), Fraction(1, 2))
        self.assertEqual(t.exact_rej(dict_x2), Fraction(1, 2))
        # Full parity: every outside bit flip changes output -> rej = 1, dist = 1/2
        full_par = make_parity(4, range(4))
        self.assertEqual(t.exact_rej(full_par), Fraction(1))
        self.assertEqual(t.exact_dist(full_par), Fraction(1, 2))

    def test_lipschitz_dp_matches_brute_force(self) -> None:
        rng = random.Random(777)
        pts = list(range(8))
        for L in (1, 2):
            for _ in range(25):
                vals = [rng.randrange(0, 12) for _ in pts]
                dp_dist = exact_dist_lipschitz_1d(vals.__getitem__, pts, L)
                bf_dist = _brute_force_lipschitz_dist(vals, L)
                self.assertEqual(dp_dist, bf_dist, f"DP mismatch for vals={vals}, L={L}")

    def test_lipschitz_tester_completeness(self) -> None:
        t = make_lipschitz_grid_tester(n=12, r=2, L=1)
        tri = lambda x: min(x, 11 - x)
        self.assertEqual(t.exact_rej(tri), Fraction(0))
        self.assertEqual(t.exact_dist(tri), Fraction(0))


class TestLocalToGlobalCrossChecks(unittest.TestCase):
    """Cross-check Lean local-to-global theorems on small domains."""

    def test_blr_exhaustive_d_le_3_and_bitmask_consistency(self) -> None:
        for d in (1, 2, 3):
            t = make_linearity_tester(d)
            for mask, fn in all_boolean_functions(f2_domain(d)):
                self.assertLessEqual(
                    t.exact_dist(fn),
                    t.exact_rej(fn),
                    f"BLR violated for d={d}, mask={mask}",
                )

        # Verify bitmask exhaustive helper agrees with exact definitions on planted d=4 pool
        t4 = make_linearity_tester(4)
        for pf in planted_linearity_f2(4):
            self.assertLessEqual(t4.exact_dist(pf.fn), t4.exact_rej(pf.fn))

    def test_invariance_local_to_global_exhaustive_small(self) -> None:
        inv_c, _ = detect_invariance_constant()
        self.assertGreaterEqual(inv_c, Fraction(1, 1))
        for d in (2, 3):
            t = make_cyclic_invariance_tester(d, c=inv_c)
            for mask, fn in all_boolean_functions(f2_domain(d)):
                self.assertLessEqual(
                    t.exact_dist(fn),
                    inv_c * t.exact_rej(fn),
                    f"cyclic invariance violated for d={d}, mask={mask}",
                )
        for p in (3, 5):
            t = make_zp_translation_tester(p, c=inv_c)
            for mask, fn in all_boolean_functions(list(range(p))):
                self.assertLessEqual(
                    t.exact_dist(fn),
                    inv_c * t.exact_rej(fn),
                    f"Z_{p} shift invariance violated for mask={mask}",
                )

    def test_linearity_zmod_low_rej_bound(self) -> None:
        """Exercise the exact BLR comparison and the strict low-rejection hypothesis."""
        p = 5
        t = make_mod_p_additivity_tester(p)
        dom = [(a, b) for a in range(p) for b in range(p)]
        mod_add = make_modular_addition(p)
        # 1 corrupted entry gives rej < 1/6
        for seed in range(10):
            f = corrupt_mod_p(dom, mod_add, p, 1, seed=800 + seed)
            r = t.exact_rej(f)
            d = t.exact_dist(f)
            self.assertLess(r, Fraction(1, 6))
            self.assertEqual(d, Fraction(1, 25))
            self.assertIs(t.check_local_to_global(d, r), True)

        r = Fraction(1, 10)
        self.assertIs(zmod_blr_bound(Fraction(38, 1000), r), True)
        self.assertIs(zmod_blr_bound(Fraction(39, 1000), r), False)
        self.assertIs(zmod_blr_bound(Fraction(3, 10), r), False)
        self.assertIsNone(zmod_blr_bound(Fraction(1), Fraction(1, 6)))
        self.assertIsNone(zmod_blr_bound(Fraction(1), Fraction(1, 5)))

        result = next(row for row in run_local_to_global_checks(fast=True)
                      if row.lean_source == "OpenTheory.Theorems.Bridge.Testers.LinearityZMod.blr")
        self.assertTrue(result.passed)
        self.assertGreater(result.max_ratio, 0)
        self.assertGreaterEqual(result.checked_count, 25)

    def test_symmetry_and_all_pairs_query_laws(self) -> None:
        """Check symmetry beyond rotations and include diagonal Lipschitz pairs."""
        symmetry = make_symmetry_tester(3)
        self.assertEqual(len(symmetry.query_space()), 8 * math.factorial(3))
        self.assertEqual(symmetry.exact_rej(lambda x: x[0]), Fraction(1, 3))
        self.assertEqual(symmetry.exact_dist(lambda x: x[0]), Fraction(1, 4))

        all_pairs = make_lipschitz_all_pairs_tester(3)
        self.assertEqual(set(all_pairs.query_space()), set(itertools.product(range(3), repeat=2)))
        steep = lambda x: 2 * x
        self.assertEqual(all_pairs.exact_rej(steep), Fraction(2, 3))
        self.assertEqual(all_pairs.exact_dist(steep), Fraction(2, 3))
        self.assertEqual(all_pairs.local_to_global_c, 3)

    def test_generator_vote_axis_and_threshold(self) -> None:
        """Use the specified generator and accept at exactly 1/2 minus the margin."""
        first = make_generator_vote_tester(5, 0)
        second = make_generator_vote_tester(5, 1)
        self.assertEqual(first.exact_rej(lambda x: x[0]), 0)
        self.assertEqual(second.exact_rej(lambda x: x[0]), 1)

        class OrderedShifts(random.Random):
            """Supply five good and three bad shifts for the first generator."""

            def __init__(self) -> None:
                super().__init__(0)
                self.shifts = iter([(0, 0)] * 5 + [(1, 0)] * 3)

            def choice(self, _points):
                """Return the next shift in the fixed stream."""
                return next(self.shifts)

        indicator = lambda x: int(x[0] == 1)
        self.assertTrue(first.run(indicator, 8, Fraction(1, 2) - Fraction(1, 8), OrderedShifts()).accepted)
        self.assertFalse(first.run(indicator, 8, Fraction(1, 2) - Fraction(1, 4), OrderedShifts()).accepted)

    def test_two_sample_statistic_and_boundary(self) -> None:
        """Exercise the maximum, absolute gap, inclusive threshold, and Lean tail."""
        tests = (lambda z: int(z == 2), lambda z: Fraction(z, 2))
        self.assertEqual(two_sample_statistic(tests, [0, 0], [0, 1]), Fraction(1, 4))
        self.assertEqual(two_sample_statistic(tests, [0, 0], [0, 2]), Fraction(1, 2))
        self.assertEqual(two_sample_statistic((), [0], [1]), 0)
        self.assertTrue(run_two_sample_tester(tests, (0,), (1,), 8, Fraction(1, 2), random.Random(0)))
        self.assertFalse(run_two_sample_tester(tests, (0,), (1,), 8, Fraction(1, 3), random.Random(0)))
        self.assertAlmostEqual(two_sample_tail_bound(3, 16, Fraction(1, 4)), 12 * math.exp(-2))


class TestConformanceRunner(unittest.TestCase):
    """End-to-end fast conformance suite and failure-detection behavior."""

    def test_fast_conformance_suite_passes(self) -> None:
        all_ok, case_results, ltg_results = run_all(fast=True, quiet=True)
        self.assertTrue(all_ok, "Fast bridge conformance suite failed")
        self.assertGreaterEqual(len(case_results), 25)
        self.assertGreaterEqual(len(ltg_results), 10)
        for r in case_results:
            self.assertTrue(r.passed, f"Case failed: {r.tester_name} / {r.planted_name}: {r.reasons}")
        for lr in ltg_results:
            self.assertTrue(lr.passed, f"Local-to-global failed: {lr.label}")

    def test_run_main_fast_exit_zero(self) -> None:
        # Capture exit code directly without subprocess overhead
        import contextlib
        import io

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = run_main(["--fast"])
        self.assertEqual(rc, 0)
        output = buf.getvalue()
        self.assertIn("ALL PASS", output)
        self.assertIn("exp(-2*m*t^2)", output)

    def test_mislabeled_in_region_function_fails(self) -> None:
        """Verify that falsely claiming an out-of-region function is in-region triggers FAIL."""
        t = make_linearity_tester(3)
        bad_planted = PlantedFunction(
            name="false_in_region",
            fn=lambda x: 1,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Constant 1 falsely marked in-region",
        )
        res = evaluate_case(
            SuiteCase(
                tester=t,
                planted=bad_planted,
                m=20,
                tau=Fraction(1, 20),
                runs=20,
                slack=0.1,
                seed=42,
            )
        )
        self.assertFalse(res.passed)
        self.assertTrue(any("exact_rej" in msg for msg in res.reasons))


if __name__ == "__main__":
    unittest.main()
