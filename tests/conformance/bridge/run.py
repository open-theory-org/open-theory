#!/usr/bin/env python3
"""Conformance runner for OpenTheory bridge property testers.

Evaluates all tester x planted-family cases, checks completeness, Hoeffding
soundness, and small-domain local-to-global inequalities, prints a conformance table with
statistical justifications, and exits non-zero on any failure.

Usage:
    uv run --python 3.12 --no-project python tests/conformance/bridge/run.py [--fast]
    uv run --python 3.12 --no-project python -m tests.conformance.bridge.run [--fast]
"""
from __future__ import annotations

import argparse
import random
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

# Support direct execution (`python tests/conformance/bridge/run.py`) as well
# as module execution (`python -m tests.conformance.bridge.run`).
ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.conformance.bridge.planted import (  # noqa: E402
    SamplingCase,
    SuiteCase,
    all_boolean_functions,
    build_conformance_suite,
    enumerated_d4_linearity_pool,
    make_modular_addition,
    make_modular_difference,
    planted_cyclic_invariance,
    planted_junta,
    planted_lipschitz_grid,
    planted_sampling_cases,
    planted_zp_modadd_invariance,
    random_mod_p_fn,
)
from tests.conformance.bridge.testers import (  # noqa: E402
    LocalCheckTester,
    TargetFn,
    empirical_acceptance_rate,
    f2_domain,
    hoeffding_soundness_bound,
    make_cyclic_invariance_tester,
    make_junta_tester,
    make_linearity_tester,
    make_lipschitz_all_pairs_tester,
    make_mod_p_additivity_tester,
    make_symmetry_tester,
    make_zp_anti_translation_tester,
    make_zp_translation_tester,
    mc_flakiness_bound,
    run_two_sample_tester,
    two_sample_statistic,
    two_sample_tail_bound,
)


@dataclass(frozen=True)
class CaseResult:
    """Measured conformance outcome for one (tester, planted family) row."""

    tester_name: str
    planted_name: str
    in_region: bool
    exact_rej: Fraction | None
    exact_dist: Fraction | None
    accept_rate: float
    accept_count: int
    runs: int
    m: int
    tau: Fraction
    slack: float
    hoeffding_bound: float | None
    bound_label: str
    passed: bool
    reasons: tuple[str, ...]
    lean_source: str
    population_gap: Fraction | None = None


@dataclass(frozen=True)
class LocalToGlobalResult:
    """Outcome of an exhaustive/enumerated local-to-global numerical cross-check."""

    label: str
    constant_c: Fraction | str
    checked_count: int
    violations: int
    max_ratio: Fraction
    max_ratio_witness: str
    passed: bool
    lean_source: str


def detect_invariance_constant() -> tuple[Fraction, str]:
    """Return the constant and declaration for the invariant population query law."""
    return Fraction(1), "OpenTheory.Theorems.Bridge.Testers.Invariance.invariance_localToGlobal"


def evaluate_case(case: SuiteCase) -> CaseResult:
    """Run all conformance assertions for a single (tester, planted) pair."""
    tester = case.tester
    planted = case.planted
    rej_exact = tester.exact_rej(planted.fn)
    dist_exact = tester.exact_dist(planted.fn)
    emp_rate, accepts = empirical_acceptance_rate(
        tester,
        planted.fn,
        m=case.m,
        tau=case.tau,
        runs=case.runs,
        seed=case.seed,
    )

    reasons: list[str] = []

    # Assertion 1: Completeness
    if planted.in_region:
        if rej_exact != 0:
            reasons.append(f"in-region but exact_rej={rej_exact} != 0")
        if dist_exact != 0:
            reasons.append(f"in-region but exact_dist={dist_exact} != 0")
        if emp_rate != 1.0:
            reasons.append(f"completeness failed: accept_rate={emp_rate:.4f} != 1.0")
        bound_val: float | None = 1.0
        bound_label = "1.0000 (compl)"
    else:
        if dist_exact <= 0:
            reasons.append(f"out-of-region planted fn has exact_dist={dist_exact} <= 0")
        if planted.expected_dist_upper is not None and dist_exact > planted.expected_dist_upper:
            reasons.append(
                f"exact_dist={dist_exact} > expected upper bound {planted.expected_dist_upper}"
            )
        # Assertion 2: Hoeffding Soundness
        if rej_exact > case.tau:
            t = float(rej_exact - case.tau)
            if case.generator_margin is not None:
                if rej_exact < Fraction(1, 2):
                    reasons.append("planted minority vote has vote rate above 1/2")
                t = float(case.generator_margin)
            h_bound = hoeffding_soundness_bound(case.m, t)
            limit = h_bound + case.slack
            bound_val = h_bound
            bound_label = f"{h_bound:.4f}+{case.slack:.2f}"
            if emp_rate > limit:
                reasons.append(
                    f"soundness failed: accept_rate={emp_rate:.4f} > "
                    f"exp(-2*{case.m}*{t:.4f}^2)+{case.slack:.2f}={limit:.4f}"
                )
        else:
            bound_val = None
            bound_label = "N/A (rej<=tau)"

    if tester.check_local_to_global(dist_exact, rej_exact) is False:
        reasons.append(f"local-to-global violated at dist={dist_exact}, rej={rej_exact}")

    return CaseResult(
        tester_name=tester.name,
        planted_name=planted.name,
        in_region=planted.in_region,
        exact_rej=rej_exact,
        exact_dist=dist_exact,
        accept_rate=emp_rate,
        accept_count=accepts,
        runs=case.runs,
        m=case.m,
        tau=case.tau,
        slack=case.slack,
        hoeffding_bound=bound_val,
        bound_label=bound_label,
        passed=not reasons,
        reasons=tuple(reasons),
        lean_source=tester.lean_alignment,
    )


def evaluate_sampling_case(case: SamplingCase) -> CaseResult:
    """Check empirical soundness or completeness against the two-sample tail."""
    gap = two_sample_statistic(case.tests, case.population_p, case.population_q)
    rng = random.Random(case.seed)
    accepts = sum(
        run_two_sample_tester(case.tests, case.population_p, case.population_q,
                              case.m, case.tau, rng)
        for _ in range(case.runs)
    )
    rate = accepts / case.runs
    bound = two_sample_tail_bound(len(case.tests), case.m, case.margin)
    reasons = []
    if gap != case.expected_gap:
        reasons.append(f"population gap={gap}, expected {case.expected_gap}")
    if gap <= case.tau - 2 * case.margin:
        tail_rate = 1 - rate
        tail_label = "reject"
        declaration = "OpenTheory.Theorems.Bridge.Sampling.completeness"
    elif gap > case.tau + 2 * case.margin:
        tail_rate = rate
        tail_label = "accept"
        declaration = "OpenTheory.Theorems.Bridge.Sampling.soundness"
    else:
        tail_rate = 0.0
        tail_label = "N/A"
        declaration = "OpenTheory.Theorems.Bridge.Sampling.Accepts"
        reasons.append("planted gap does not exercise a Lean tail bound")
    if tail_rate > bound + case.slack:
        reasons.append(f"{tail_label} rate {tail_rate:.4f} exceeds {bound + case.slack:.4f}")
    return CaseResult(
        tester_name="two_sample_shift",
        planted_name=case.name,
        in_region=gap == 0,
        exact_rej=None,
        exact_dist=None,
        accept_rate=rate,
        accept_count=accepts,
        runs=case.runs,
        m=case.m,
        tau=case.tau,
        slack=case.slack,
        hoeffding_bound=bound,
        bound_label=f"{tail_label}: {bound:.4f}+{case.slack:.2f}",
        passed=not reasons,
        reasons=tuple(reasons),
        lean_source=declaration,
        population_gap=gap,
    )


def check_local_to_global_pool(
    label: str,
    tester: LocalCheckTester,
    functions: Iterable[tuple[str, TargetFn]],
    lean_source: str,
    *,
    conditional_constant: str | None = None,
) -> LocalToGlobalResult:
    """Check the tester's exact bound on all functions meeting its hypotheses."""
    constant_c = conditional_constant if conditional_constant is not None else tester.local_to_global_c
    if constant_c is None:
        raise ValueError("local-to-global pool requires a theorem constant")
    checked = 0
    violations = 0
    max_ratio = Fraction(0)
    witness = "none"
    for name, fn in functions:
        r_val = tester.exact_rej(fn)
        d_val = tester.exact_dist(fn)
        holds = tester.check_local_to_global(d_val, r_val)
        if holds is None:
            continue
        checked += 1
        if not holds:
            violations += 1
        if r_val > 0:
            ratio = d_val / r_val
            if ratio > max_ratio:
                max_ratio = ratio
                witness = f"{name} (dist={d_val}, rej={r_val})"
    return LocalToGlobalResult(
        label=label,
        constant_c=constant_c,
        checked_count=checked,
        violations=violations,
        max_ratio=max_ratio,
        max_ratio_witness=witness,
        passed=(violations == 0 and checked > 0),
        lean_source=lean_source,
    )


def check_linearity_d4_exhaustive_fast() -> LocalToGlobalResult:
    """Exhaustively check BLR ``dist(f) <= rej(f)`` on all 65,536 functions ``F_2^4 -> Z_2``.

    Directly evaluates the exact definitions of ``Linearity.dist`` and
    ``Linearity.rej`` via bitmask counting over all 16 linear masks and all
    256 ordered pairs ``(x, y)`` (independent of the Fourier proof in Lean).
    """
    xs = f2_domain(4)
    # Precompute 16-bit truth-table masks of all 16 linear functionals on F_2^4
    linear_masks = [
        sum(((sum(ai & xi for ai, xi in zip(a, x)) & 1) << idx) for idx, x in enumerate(xs))
        for a in xs
    ]
    # Precompute for each y in 0..15 the permutation table x |-> x ^ y
    # Since lexicographic order of F_2^4 matches integer bits 0..15,
    # index(x + y) == index(x) ^ index(y).
    # For each y in 0..15, build the bit-permutation map on 16-bit truth tables
    # split into two 8-bit halves for instant lookup!
    xor_perm_lo = [[0] * 256 for _ in range(16)]
    xor_perm_hi = [[0] * 256 for _ in range(16)]
    for y in range(16):
        for byte in range(256):
            lo_out = 0
            hi_out = 0
            for b in range(8):
                if (byte >> b) & 1:
                    lo_out |= 1 << (b ^ y)
                    hi_out |= 1 << ((b + 8) ^ y)
            xor_perm_lo[y][byte] = lo_out
            xor_perm_hi[y][byte] = hi_out

    violations = 0
    max_ratio = Fraction(0)
    witness = "none"
    all_ones = 0xFFFF

    for mask in range(65536):
        # Exact dist * 16 = min_a popcount(mask ^ linear_mask[a])
        best_disagree = 16
        for lm in linear_masks:
            d = (mask ^ lm).bit_count()
            if d < best_disagree:
                best_disagree = d
                if d == 0:
                    break

        # Exact rej * 256 = sum_{y=0..15} popcount(mask ^ f(y)_rep ^ f(x ^ y))
        lo = mask & 0xFF
        hi = mask >> 8
        bad_pairs = 0
        for y in range(16):
            fy_mask = all_ones if ((mask >> y) & 1) else 0
            f_xy_mask = xor_perm_lo[y][lo] | xor_perm_hi[y][hi]
            bad_pairs += (mask ^ fy_mask ^ f_xy_mask).bit_count()

        # Compare dist = best_disagree / 16 <= bad_pairs / 256  <=>  16 * best_disagree <= bad_pairs
        if 16 * best_disagree > bad_pairs:
            violations += 1
        if bad_pairs > 0:
            # ratio = (best_disagree / 16) / (bad_pairs / 256) = (16 * best_disagree) / bad_pairs
            if max_ratio == 0 or (16 * best_disagree) * max_ratio.denominator > max_ratio.numerator * bad_pairs:
                max_ratio = Fraction(16 * best_disagree, bad_pairs)
                witness = f"mask=0x{mask:04x} (dist={Fraction(best_disagree, 16)}, rej={Fraction(bad_pairs, 256)})"

    return LocalToGlobalResult(
        label="linearity BLR exhaustive F2^4 (all 65,536 fns)",
        constant_c=Fraction(1, 1),
        checked_count=65536,
        violations=violations,
        max_ratio=max_ratio,
        max_ratio_witness=witness,
        passed=(violations == 0),
        lean_source="OpenTheory.Theorems.Bridge.Testers.Linearity.blr (c = 1)",
    )


def run_local_to_global_checks(*, fast: bool = False) -> list[LocalToGlobalResult]:
    """Check the proved local-to-global bounds on exhaustive or planted pools."""
    results: list[LocalToGlobalResult] = []
    inv_c, inv_source = detect_invariance_constant()

    # Assertion 3: Linearity BLR (c = 1) for d <= 4
    for d in (1, 2, 3):
        tester = make_linearity_tester(d)
        fns = [(f"mask={m}", fn) for m, fn in all_boolean_functions(f2_domain(d))]
        results.append(
            check_local_to_global_pool(
                label=f"linearity BLR exhaustive F2^{d} (all {1 << (1 << d)} fns)",
                tester=tester,
                functions=fns,
                lean_source="OpenTheory.Theorems.Bridge.Testers.Linearity.blr (c = 1)",
            )
        )

    # d = 4 planted enumerated pool (direct definition check)
    t_lin4 = make_linearity_tester(4)
    results.append(
        check_local_to_global_pool(
            label="linearity BLR planted pool F2^4",
            tester=t_lin4,
            functions=enumerated_d4_linearity_pool(num_random=50 if fast else 120),
            lean_source="OpenTheory.Theorems.Bridge.Testers.Linearity.blr (c = 1)",
        )
    )

    if not fast:
        results.append(check_linearity_d4_exhaustive_fast())

    # Assertion 4: Invariance local-to-global (c = 1)
    for d in (2, 3):
        tester = make_cyclic_invariance_tester(d, c=inv_c)
        fns = [(f"mask={m}", fn) for m, fn in all_boolean_functions(f2_domain(d))]
        results.append(
            check_local_to_global_pool(
                label=f"invariance cyclic_shift exhaustive F2^{d}",
                tester=tester,
                functions=fns,
                lean_source=inv_source,
            )
        )

    t_cyc4 = make_cyclic_invariance_tester(4, c=inv_c)
    cyc4_pool = [(pf.name, pf.fn) for pf in planted_cyclic_invariance(4)] + enumerated_d4_linearity_pool(
        num_random=40 if fast else 100, seed=9101
    )
    results.append(
        check_local_to_global_pool(
            label="invariance cyclic_shift planted+pool F2^4",
            tester=t_cyc4,
            functions=cyc4_pool,
            lean_source=inv_source,
        )
    )

    for p in (3, 5, 7):
        tester = make_zp_translation_tester(p, c=inv_c)
        fns = [(f"mask={m}", fn) for m, fn in all_boolean_functions(list(range(p)))]
        results.append(
            check_local_to_global_pool(
                label=f"invariance Z_{p}_shift exhaustive (all {1 << p} bool fns)",
                tester=tester,
                functions=fns,
                lean_source=inv_source,
            )
        )

    t_mod5 = make_zp_anti_translation_tester(5, c=inv_c)
    dom5 = [(a, b) for a in range(5) for b in range(5)]
    mod5_pool = [(pf.name, pf.fn) for pf in planted_zp_modadd_invariance(5)] + [
        (f"rand_z5_{i}", random_mod_p_fn(dom5, 5, seed=9200 + i))
        for i in range(40 if fast else 100)
    ]
    results.append(
        check_local_to_global_pool(
            label="invariance Z_5_modadd planted+pool Z_5^2",
            tester=t_mod5,
            functions=mod5_pool,
            lean_source=inv_source,
        )
    )

    # Companion check: Junta local-to-global (c = |J^c| / 2, Bridge.Junta.exists_junta_dist_le)
    t_junta3 = make_junta_tester(3, (0,))
    results.append(
        check_local_to_global_pool(
            label="junta exhaustive F2^3, J=[0] (c = |J^c|/2 = 1)",
            tester=t_junta3,
            functions=[(f"mask={m}", fn) for m, fn in all_boolean_functions(f2_domain(3))],
            lean_source="OpenTheory.Theorems.Bridge.Testers.Junta.exists_junta_dist_le (c = |J^c|/2)",
        )
    )
    t_junta4 = make_junta_tester(4, (0, 1))
    junta4_pool = [(pf.name, pf.fn) for pf in planted_junta(4, (0, 1))] + enumerated_d4_linearity_pool(
        num_random=40 if fast else 100, seed=9301
    )
    results.append(
        check_local_to_global_pool(
            label="junta planted+pool F2^4, J=[0,1] (c = 1)",
            tester=t_junta4,
            functions=junta4_pool,
            lean_source="OpenTheory.Theorems.Bridge.Testers.Junta.exists_junta_dist_le (c = |J^c|/2)",
        )
    )

    zmod = make_mod_p_additivity_tester(5)
    add = make_modular_addition(5)
    points = zmod.domain()
    additivity_pool = [
        ("modular_addition", add),
        ("modular_difference", make_modular_difference(5)),
        ("affine_shift", lambda x: (add(x) + 1) % 5),
    ]
    for i, point in enumerate(points):
        additivity_pool.append((
            f"single_flip_{i}",
            lambda x, point=point: (add(x) + (x == point)) % 5,
        ))
    results.append(check_local_to_global_pool(
        "Z_5^2 additivity (rej < 1/6)", zmod, additivity_pool,
        "OpenTheory.Theorems.Bridge.Testers.LinearityZMod.blr", conditional_constant="(3−√5)/2",
    ))

    symmetry = make_symmetry_tester(3)
    results.append(check_local_to_global_pool(
        "permutation symmetry exhaustive F2^3", symmetry,
        ((f"mask={mask}", fn) for mask, fn in all_boolean_functions(symmetry.domain())),
        "OpenTheory.Theorems.Bridge.Testers.symmetry_localToGlobal",
    ))

    lipschitz = make_lipschitz_all_pairs_tester(16)
    results.append(check_local_to_global_pool(
        "Lipschitz all ordered pairs (N=16)", lipschitz,
        ((pf.name, pf.fn) for pf in planted_lipschitz_grid(16)),
        "OpenTheory.Theorems.Bridge.Testers.Lipschitz.lipschitz_localToGlobal",
    ))

    return results


def format_report(
    case_results: Sequence[CaseResult],
    ltg_results: Sequence[LocalToGlobalResult],
    elapsed_s: float,
) -> str:
    """Format the full conformance report with statistical justification and table."""
    lines: list[str] = []
    sample = case_results[0]
    flaky_prob = mc_flakiness_bound(sample.runs, sample.slack)
    inv_c, inv_source = detect_invariance_constant()

    lines.append("=" * 108)
    lines.append("OpenTheory Bridge Testers — Conformance Report (Synthetic Planted Structure)")
    lines.append("=" * 108)
    lines.append("Statistical justification (mirroring formal/core/Theorems/Bridge/{Basic,Tester,Testers/Linearity}.lean):")
    lines.append(
        "  1. Completeness (Theorems.Bridge.accepts_of_forall): f in R => exact_rej(f) = 0 => "
        "violations = 0 <= tau*m deterministically (accept_rate = 1.0000)."
    )
    lines.append(
        f"  2. Soundness (Theorems.Bridge.accept_le, Hoeffding): if exact_rej(f) >= tau + t (t > 0), "
        f"P(accept) <= exp(-2*m*t^2) with m={sample.m}, tau={float(sample.tau):.4f}."
    )
    lines.append(
        f"     Over R={sample.runs} independent repeats (fixed seeds), empirical rate satisfies "
        f"P(rate > exp(-2*m*t^2) + {sample.slack:.2f}) <= exp(-2*R*slack^2) = {flaky_prob:.5f}."
    )
    lines.append(
        "  3. Local-to-global (linearity): OpenTheory.Theorems.Bridge.Testers.Linearity.blr proves "
        "exact_dist(f) <= 1 * exact_rej(f) for all f : F_2^d -> Z_2 (c = 1)."
    )
    lines.append(
        f"  4. Local-to-global (invariance): exact_dist(f) <= {inv_c} * exact_rej(f) "
        f"[{inv_source}]."
    )
    lines.append("  5. Generator votes use tau = 1/2 - t and the tail exp(-2*m*t^2) when vote rate <= 1/2.")
    lines.append("  6. Two-sample tails use 4*|T|*exp(-2*m*s^2) with gap margins tau +/- 2*s.")
    lines.append("")

    # Table header
    hdr = (
        f"{'Tester':<42} | {'Planted Family':<24} | {'Exact Rej':>10} | "
        f"{'Exact Dist':>10} | {'Pop. Gap':>8} | {'Acc Rate':>8} | {'Tail Bound':>21} | "
        f"{'Status':<6} | Lean declaration"
    )
    sep = "-" * len(hdr)
    lines.append(hdr)
    lines.append(sep)
    for r in case_results:
        status = "PASS" if r.passed else "FAIL"
        rejection, distance, gap = (
            f"{float(value):.4f}" if value is not None else "—"
            for value in (r.exact_rej, r.exact_dist, r.population_gap)
        )
        lines.append(
            f"{r.tester_name:<42} | {r.planted_name:<24} | {rejection:>10} | "
            f"{distance:>10} | {gap:>8} | {r.accept_rate:>8.4f} | {r.bound_label:>21} | "
            f"{status:<6} | {r.lean_source}"
        )
        for reason in r.reasons:
            lines.append(f"    -> FAILURE: {reason}")
    lines.append(sep)
    lines.append("")

    # Local-to-global numerical cross-check table
    lines.append("Local-to-Global Exhaustive / Enumerated Cross-Checks (exact Fraction arithmetic):")
    ltg_hdr = (
        f"{'Check':<50} | {'c':>9} | {'Checked':>8} | {'Viol':>4} | "
        f"{'Max dist/rej':>12} | {'Status':<6} | Lean declaration"
    )
    ltg_sep = "-" * len(ltg_hdr)
    lines.append(ltg_hdr)
    lines.append(ltg_sep)
    for lr in ltg_results:
        status = "PASS" if lr.passed else "FAIL"
        lines.append(
            f"{lr.label:<50} | {str(lr.constant_c):>9} | {lr.checked_count:>8d} | "
            f"{lr.violations:>4d} | {float(lr.max_ratio):>12.4f} | {status:<6} | {lr.lean_source}"
        )
    lines.append(ltg_sep)

    suite_pass = sum(1 for r in case_results if r.passed)
    ltg_pass = sum(1 for lr in ltg_results if lr.passed)
    overall_ok = (suite_pass == len(case_results)) and (ltg_pass == len(ltg_results))
    lines.append("")
    lines.append(
        f"Summary: {suite_pass}/{len(case_results)} conformance rows PASS, "
        f"{ltg_pass}/{len(ltg_results)} local-to-global cross-checks PASS "
        f"({elapsed_s:.2f}s) -> {'ALL PASS' if overall_ok else 'FAILED'}"
    )
    return "\n".join(lines)


def run_all(*, fast: bool = False, quiet: bool = False) -> tuple[bool, list[CaseResult], list[LocalToGlobalResult]]:
    """Execute the full (or fast) conformance suite and return ``(all_ok, rows, ltg)``."""
    t0 = time.perf_counter()
    cases = build_conformance_suite(fast=fast)
    case_results = [evaluate_case(c) for c in cases]
    case_results.extend(evaluate_sampling_case(c) for c in planted_sampling_cases(fast=fast))
    ltg_results = run_local_to_global_checks(fast=fast)
    elapsed = time.perf_counter() - t0
    if not quiet:
        print(format_report(case_results, ltg_results, elapsed))
    all_ok = all(r.passed for r in case_results) and all(lr.passed for lr in ltg_results)
    return all_ok, case_results, ltg_results


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Conformance harness for OpenTheory bridge property testers."
    )
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Run a fast subset suitable for quick CI checks (< 20s).",
    )
    args = parser.parse_args(argv)
    all_ok, _, _ = run_all(fast=args.fast, quiet=False)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
