"""Synthetic planted function families with known exact distances to regions.

Provides structured in-region, epsilon-corrupted, and far-from-region target
functions and pairs of sampling laws for the atlas bridge, plus exhaustive
enumeration helpers for small-domain local-to-global cross-checks.

All random constructions use explicit fixed seeds and pure Python ``random``.
"""
from __future__ import annotations

import itertools
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Iterable, Iterator, Sequence

from .testers import (
    LocalCheckTester,
    TargetFn,
    f2_domain,
    make_cyclic_invariance_tester,
    make_junta_tester,
    make_generator_vote_tester,
    make_lipschitz_all_pairs_tester,
    make_symmetry_tester,
    make_linearity_tester,
    make_lipschitz_grid_tester,
    make_mod_p_additivity_tester,
    make_zp_anti_translation_tester,
    make_zp_translation_tester,
)


@dataclass(frozen=True)
class PlantedFunction:
    """A concrete target function with known structural relation to a region."""

    name: str
    fn: TargetFn
    in_region: bool
    expected_dist_upper: Fraction | None
    description: str


@dataclass(frozen=True)
class SuiteCase:
    """One (tester, planted family) pair in the conformance suite."""

    tester: LocalCheckTester
    planted: PlantedFunction
    m: int
    tau: Fraction
    runs: int
    slack: float
    seed: int
    generator_margin: Fraction | None = None


@dataclass(frozen=True)
class SamplingCase:
    """Two finite uniform lists defining a planted pair of sampling laws."""

    name: str
    population_p: tuple[int, ...]
    population_q: tuple[int, ...]
    expected_gap: Fraction
    tests: tuple[TargetFn, ...]
    m: int
    tau: Fraction
    margin: Fraction
    runs: int
    slack: float
    seed: int


def planted_sampling_cases(*, fast: bool = False) -> list[SamplingCase]:
    """Supply equal laws, small shift, and large shifts detected by either test."""
    tests = (lambda z: int(z == 1), lambda z: int(z == 2))
    p = (0,) * 9 + (1,)
    families = [
        ("same_nondegenerate_law", p, p, Fraction(0)),
        ("small_shift", p, (0,) * 4 + (1,), Fraction(1, 10)),
        ("shift_first_test", p, (1,), Fraction(9, 10)),
        ("shift_second_test", p, (2,), Fraction(1)),
    ]
    return [
        SamplingCase(name, left, right, gap, tests, 192 if fast else 256,
                     Fraction(2, 5), Fraction(1, 8), 250 if fast else 500,
                     0.09 if fast else 0.07, 20260501 + i)
        for i, (name, left, right, gap) in enumerate(families)
    ]


def tabulate(domain: Sequence[Any], fn: TargetFn) -> TargetFn:
    """Materialize ``fn`` as a dictionary lookup table for fast repeated queries."""
    table = {x: fn(x) for x in domain}
    return table.__getitem__


def flip_fraction_bool(
    domain: Sequence[Any],
    base_fn: TargetFn,
    num_flips: int,
    seed: int,
    indices: Sequence[int] | None = None,
) -> TargetFn:
    """Return a copy of binary ``base_fn`` with ``num_flips`` labels flipped (mod 2)."""
    table = {x: base_fn(x) & 1 for x in domain}
    if indices is None:
        rng = random.Random(seed)
        chosen = rng.sample(list(domain), num_flips)
    else:
        chosen = [domain[i] for i in indices]
    for x in chosen:
        table[x] ^= 1
    return table.__getitem__


def corrupt_mod_p(
    domain: Sequence[Any],
    base_fn: TargetFn,
    p: int,
    num_corrupt: int,
    seed: int,
) -> TargetFn:
    """Return a copy of ``Z_p``-valued ``base_fn`` with ``num_corrupt`` entries shifted by +1 mod p."""
    table = {x: base_fn(x) % p for x in domain}
    rng = random.Random(seed)
    for x in rng.sample(list(domain), num_corrupt):
        table[x] = (table[x] + 1) % p
    return table.__getitem__


def random_bool_fn(domain: Sequence[Any], seed: int) -> TargetFn:
    """Uniform random Boolean function on ``domain`` with fixed ``seed``."""
    rng = random.Random(seed)
    table = {x: rng.randrange(2) for x in domain}
    return table.__getitem__


def random_mod_p_fn(domain: Sequence[Any], p: int, seed: int) -> TargetFn:
    """Uniform random ``Z_p``-valued function on ``domain`` with fixed ``seed``."""
    rng = random.Random(seed)
    table = {x: rng.randrange(p) for x in domain}
    return table.__getitem__


# ---------------------------------------------------------------------------
# Named mathematical constructors
# ---------------------------------------------------------------------------


def make_parity(d: int, J: Iterable[int]) -> TargetFn:
    """Sparse parity ``x |-> (sum_{i in J} x_i) mod 2`` on ``F_2^d``."""
    j_tuple = tuple(sorted(set(J)))
    xs = f2_domain(d)
    return tabulate(xs, lambda x: sum(x[i] for i in j_tuple) & 1)


def make_majority(d: int) -> TargetFn:
    """Majority ``x |-> 1[sum(x) > d / 2]`` on ``{0,1}^d``."""
    xs = f2_domain(d)
    return tabulate(xs, lambda x: 1 if 2 * sum(x) > d else 0)


def make_cyclic_adj_ones(d: int) -> TargetFn:
    """Cyclic-shift invariant (non-symmetric for d >= 4) indicator of adjacent 1s."""
    xs = f2_domain(d)
    return tabulate(
        xs,
        lambda x: 1 if any(x[i] == 1 and x[(i + 1) % d] == 1 for i in range(d)) else 0,
    )


def make_quad_bent_d4() -> TargetFn:
    """Bent function ``x0*x1 + x2*x3 mod 2`` on ``F_2^4`` (distance 3/8 from all linear maps)."""
    xs = f2_domain(4)
    return tabulate(xs, lambda x: ((x[0] & x[1]) ^ (x[2] & x[3])) & 1)


def make_modular_addition(p: int) -> TargetFn:
    """Modular addition ``(a, b) |-> (a + b) % p`` (``ModularAddition.target``)."""
    dom = [(a, b) for a in range(p) for b in range(p)]
    return tabulate(dom, lambda x: (x[0] + x[1]) % p)


def make_modular_difference(p: int) -> TargetFn:
    """Modular difference ``(a, b) |-> (a - b) % p``."""
    dom = [(a, b) for a in range(p) for b in range(p)]
    return tabulate(dom, lambda x: (x[0] - x[1]) % p)


def make_modular_product(p: int) -> TargetFn:
    """Modular product ``(a, b) |-> (a * b) % p``."""
    dom = [(a, b) for a in range(p) for b in range(p)]
    return tabulate(dom, lambda x: (x[0] * x[1]) % p)


# ---------------------------------------------------------------------------
# Planted families per tester
# ---------------------------------------------------------------------------


def planted_linearity_f2(d: int = 4) -> list[PlantedFunction]:
    """Planted functions for BLR linearity over ``F_2^d``."""
    xs = f2_domain(d)
    n = len(xs)
    full_par = make_parity(d, range(d))
    sparse_j = tuple(range(0, d, 2))
    sparse_par = make_parity(d, sparse_j)

    families: list[PlantedFunction] = [
        PlantedFunction(
            name="zero",
            fn=tabulate(xs, lambda _x: 0),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Zero homomorphism (in-region)",
        ),
        PlantedFunction(
            name="full_parity",
            fn=full_par,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Full parity on F_2^{d} (in-region)",
        ),
        PlantedFunction(
            name=f"sparse_parity_{''.join(map(str, sparse_j))}",
            fn=sparse_par,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Sparse parity on J={list(sparse_j)} (in-region)",
        ),
        PlantedFunction(
            name=f"parity_flip_origin_1/{n}",
            fn=flip_fraction_bool(xs, full_par, 1, seed=100, indices=[0]),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description="Full parity with f(0) flipped (dist = 1/2^d, rej = (3*2^d - 2)/4^d)",
        ),
        PlantedFunction(
            name=f"parity_flip_1/{n}",
            fn=flip_fraction_bool(xs, sparse_par, 1, seed=101, indices=[1]),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description="Sparse parity with 1 nonzero point flipped (dist <= 1/2^d)",
        ),
        PlantedFunction(
            name=f"parity_flip_2/{n}",
            fn=flip_fraction_bool(xs, full_par, 2, seed=102),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description="Full parity with 2 labels flipped (dist <= 2/2^d)",
        ),
        PlantedFunction(
            name=f"parity_flip_4/{n}",
            fn=flip_fraction_bool(xs, full_par, 4, seed=103),
            in_region=False,
            expected_dist_upper=Fraction(4, n),
            description="Full parity with 4 labels flipped (dist <= 4/2^d)",
        ),
        PlantedFunction(
            name="affine_1_xor_parity",
            fn=tabulate(xs, lambda x: full_par(x) ^ 1),
            in_region=False,
            expected_dist_upper=Fraction(1, 2),
            description="Affine shift 1 + parity (f(0)=1 fails IsAddHom, rej=1, dist=1/2)",
        ),
        PlantedFunction(
            name="majority",
            fn=make_majority(d),
            in_region=False,
            expected_dist_upper=None,
            description="Majority on F_2^d (far from linear)",
        ),
        PlantedFunction(
            name="random_bool",
            fn=random_bool_fn(xs, seed=104),
            in_region=False,
            expected_dist_upper=None,
            description="Seeded random Boolean function (far from linear)",
        ),
    ]
    if d == 4:
        families.insert(
            -1,
            PlantedFunction(
                name="quad_bent",
                fn=make_quad_bent_d4(),
                in_region=False,
                expected_dist_upper=Fraction(3, 8),
                description="Quadratic bent x0*x1 + x2*x3 on F_2^4 (exact dist = 3/8)",
            ),
        )
    return families


def planted_cyclic_invariance(d: int = 4) -> list[PlantedFunction]:
    """Planted functions for cyclic-shift invariance on ``{0,1}^d``."""
    xs = f2_domain(d)
    n = len(xs)
    full_par = make_parity(d, range(d))
    maj = make_majority(d)
    cyc_adj = make_cyclic_adj_ones(d)
    # Index 1 is (0, ..., 0, 1), which lies in a non-trivial orbit of size d.
    return [
        PlantedFunction(
            name="full_parity",
            fn=full_par,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Full parity (symmetric, hence cyclic-invariant)",
        ),
        PlantedFunction(
            name="majority",
            fn=maj,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Majority (symmetric, cyclic-invariant, yet far from linear)",
        ),
        PlantedFunction(
            name="cyclic_adj_ones",
            fn=cyc_adj,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Adjacent-ones indicator (cyclic-invariant, non-symmetric)",
        ),
        PlantedFunction(
            name=f"cyclic_flip_1/{n}",
            fn=flip_fraction_bool(xs, full_par, 1, seed=201, indices=[1]),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description="Full parity with 1 orbit element flipped (dist = 1/2^d)",
        ),
        PlantedFunction(
            name=f"cyclic_flip_2/{n}",
            fn=flip_fraction_bool(xs, cyc_adj, 2, seed=202, indices=[1, 3]),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description="Cyclic-invariant target with 2 labels flipped (dist <= 2/2^d)",
        ),
        PlantedFunction(
            name="dictator_x0",
            fn=tabulate(xs, lambda x: x[0]),
            in_region=False,
            expected_dist_upper=None,
            description="Coordinate dictator x_0 (far from cyclic-invariant)",
        ),
        PlantedFunction(
            name="sparse_parity_01",
            fn=make_parity(d, (0, 1)),
            in_region=False,
            expected_dist_upper=None,
            description="Sparse parity x_0 + x_1 (far from cyclic-invariant)",
        ),
        PlantedFunction(
            name="random_bool",
            fn=random_bool_fn(xs, seed=203),
            in_region=False,
            expected_dist_upper=None,
            description="Seeded random Boolean function (far from cyclic-invariant)",
        ),
    ]


def planted_zp_modadd_invariance(p: int = 5) -> list[PlantedFunction]:
    """Planted functions for ``Z_p`` anti-translation ``(a+g, b-g)`` on ``Z_p^2``."""
    dom = [(a, b) for a in range(p) for b in range(p)]
    n = len(dom)
    mod_add = make_modular_addition(p)
    return [
        PlantedFunction(
            name="modular_addition",
            fn=mod_add,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"(a + b) mod {p} (ModularAddition.target_invariant)",
        ),
        PlantedFunction(
            name="modular_addition_sq",
            fn=tabulate(dom, lambda x: ((x[0] + x[1]) ** 2) % p),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"(a + b)^2 mod {p} (orbit-invariant, non-additive)",
        ),
        PlantedFunction(
            name=f"mod_add_corrupt_2/{n}",
            fn=corrupt_mod_p(dom, mod_add, p, 2, seed=301),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description=f"Modular addition with 2/{n} entries corrupted",
        ),
        PlantedFunction(
            name=f"mod_add_corrupt_5/{n}",
            fn=corrupt_mod_p(dom, mod_add, p, 5, seed=302),
            in_region=False,
            expected_dist_upper=Fraction(5, n),
            description=f"Modular addition with 5/{n} entries corrupted",
        ),
        PlantedFunction(
            name="modular_difference",
            fn=make_modular_difference(p),
            in_region=False,
            expected_dist_upper=Fraction(p - 1, p),
            description=f"(a - b) mod {p} (far from anti-translation invariant)",
        ),
        PlantedFunction(
            name="first_coord",
            fn=tabulate(dom, lambda x: x[0]),
            in_region=False,
            expected_dist_upper=Fraction(p - 1, p),
            description="Projection (a, b) |-> a (far from anti-translation invariant)",
        ),
        PlantedFunction(
            name="random_mod_p",
            fn=random_mod_p_fn(dom, p, seed=303),
            in_region=False,
            expected_dist_upper=None,
            description=f"Seeded random Z_{p}-valued function on Z_{p}^2",
        ),
    ]


def planted_zp_translation(p: int = 7) -> list[PlantedFunction]:
    """Planted functions for 1D ``Z_p`` translation ``x |-> (x + g) % p``."""
    dom = list(range(p))
    const0 = tabulate(dom, lambda _x: 0)
    return [
        PlantedFunction(
            name="constant_0",
            fn=const0,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Constant 0 on Z_{p} (in-region)",
        ),
        PlantedFunction(
            name=f"indicator_zero_1/{p}",
            fn=tabulate(dom, lambda x: 1 if x == 0 else 0),
            in_region=False,
            expected_dist_upper=Fraction(1, p),
            description=f"Indicator 1[x=0] on Z_{p} (exact dist = 1/{p})",
        ),
        PlantedFunction(
            name="identity_mod_p",
            fn=tabulate(dom, lambda x: x),
            in_region=False,
            expected_dist_upper=Fraction(p - 1, p),
            description=f"Identity x |-> x on Z_{p} (exact dist = {p - 1}/{p})",
        ),
        PlantedFunction(
            name="random_bool_zp",
            fn=random_bool_fn(dom, seed=352),
            in_region=False,
            expected_dist_upper=None,
            description=f"Seeded random Boolean function on Z_{p}",
        ),
    ]


def planted_mod_p_additivity(p: int = 5) -> list[PlantedFunction]:
    """Planted functions for ``Z_p^2 -> Z_p`` additivity (``ModularAddition.target_isAddHom``)."""
    dom = [(a, b) for a in range(p) for b in range(p)]
    n = len(dom)
    mod_add = make_modular_addition(p)
    return [
        PlantedFunction(
            name="modular_addition",
            fn=mod_add,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"(a + b) mod {p} (ModularAddition.target_isAddHom)",
        ),
        PlantedFunction(
            name="modular_difference",
            fn=make_modular_difference(p),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"(a - b) mod {p} (also an additive homomorphism)",
        ),
        PlantedFunction(
            name=f"mod_add_corrupt_1/{n}",
            fn=corrupt_mod_p(dom, mod_add, p, 1, seed=400),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description=f"Modular addition with one changed entry",
        ),
        PlantedFunction(
            name=f"mod_add_corrupt_2/{n}",
            fn=corrupt_mod_p(dom, mod_add, p, 2, seed=401),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description=f"Modular addition with 2/{n} entries corrupted",
        ),
        PlantedFunction(
            name="affine_mod_add_plus_1",
            fn=tabulate(dom, lambda x: (x[0] + x[1] + 1) % p),
            in_region=False,
            expected_dist_upper=None,
            description=f"(a + b + 1) mod {p} (affine shift, rej = 1)",
        ),
        PlantedFunction(
            name="modular_product",
            fn=make_modular_product(p),
            in_region=False,
            expected_dist_upper=None,
            description=f"(a * b) mod {p} (bilinear, far from additive)",
        ),
        PlantedFunction(
            name="random_mod_p",
            fn=random_mod_p_fn(dom, p, seed=402),
            in_region=False,
            expected_dist_upper=None,
            description=f"Seeded random Z_{p}-valued function on Z_{p}^2",
        ),
    ]


def planted_symmetry(d: int = 4) -> list[PlantedFunction]:
    """Plant symmetric Boolean functions and a cyclic-only invariant."""
    points = f2_domain(d)
    majority = make_majority(d)
    adjacent = make_cyclic_adj_ones(d)
    return [
        PlantedFunction("majority", majority, True, Fraction(0), "Depends only on weight"),
        PlantedFunction("parity", make_parity(d, range(d)), True, Fraction(0), "Weight parity"),
        PlantedFunction("majority_one_flip", flip_fraction_bool(points, majority, 1, seed=0,
                        indices=[1]), False, Fraction(1, len(points)), "Flip one weight-one input"),
        PlantedFunction("cyclic_adjacent_ones", adjacent, False, None,
                        "Cyclic symmetry distinguishes adjacent from opposite ones"),
    ]


def planted_generator_votes(p: int, axis: int) -> list[PlantedFunction]:
    """Plant unanimous and absent generator votes, independently for each axis."""
    return [
        PlantedFunction("modular_addition", make_modular_addition(p), True, Fraction(0),
                        "Both coordinate generators vote 1"),
        PlantedFunction("projection_on_axis", lambda x: x[axis], True, Fraction(0),
                        "This generator votes 1"),
        PlantedFunction("projection_off_axis", lambda x: x[1 - axis], False, None,
                        "Only the other generator votes 1"),
        PlantedFunction("constant_zero", lambda _x: 0, False, None, "Every vote is 0"),
        PlantedFunction("vote_below_half",
                        lambda x: x[axis] if x[1 - axis] < p // 2 else 0,
                        False, None, "Exactly floor(p/2) out of p fibers vote 1"),
    ]


def planted_junta(d: int = 4, J: tuple[int, ...] = (0, 1)) -> list[PlantedFunction]:
    """Planted functions for ``|J|``-junta outside ``J`` on ``{0,1}^d``."""
    xs = f2_domain(d)
    n = len(xs)
    j_set = set(J)
    outside = [i for i in range(d) if i not in j_set]
    out0 = outside[0]
    sparse_par = make_parity(d, J)
    and_j = tabulate(xs, lambda x: 1 if all(x[i] == 1 for i in J) else 0)
    return [
        PlantedFunction(
            name="sparse_parity_J",
            fn=sparse_par,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Parity on J={list(J)} (Parity.target_junta)",
        ),
        PlantedFunction(
            name="and_J",
            fn=and_j,
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Conjunction on J={list(J)} (non-linear {len(J)}-junta)",
        ),
        PlantedFunction(
            name=f"junta_flip_1/{n}",
            fn=flip_fraction_bool(xs, sparse_par, 1, seed=501, indices=[0]),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description="Sparse parity on J with 1 label flipped (dist = 1/2^d)",
        ),
        PlantedFunction(
            name=f"junta_flip_2/{n}",
            fn=flip_fraction_bool(xs, and_j, 2, seed=502, indices=[0, 5]),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description="J-junta with 2 labels flipped (dist <= 2/2^d)",
        ),
        PlantedFunction(
            name=f"dictator_x{out0}",
            fn=tabulate(xs, lambda x: x[out0]),
            in_region=False,
            expected_dist_upper=Fraction(1, 2),
            description=f"Outside dictator x_{out0} (tight junta bound: dist = (|J^c|/2)*rej)",
        ),
        PlantedFunction(
            name="full_parity",
            fn=make_parity(d, range(d)),
            in_region=False,
            expected_dist_upper=Fraction(1, 2),
            description="Full parity (every outside bit flips output, rej = 1, dist = 1/2)",
        ),
        PlantedFunction(
            name="majority",
            fn=make_majority(d),
            in_region=False,
            expected_dist_upper=None,
            description="Majority (depends on outside coordinates)",
        ),
        PlantedFunction(
            name="random_bool",
            fn=random_bool_fn(xs, seed=503),
            in_region=False,
            expected_dist_upper=None,
            description="Seeded random Boolean function (far from J-junta)",
        ),
    ]


def planted_lipschitz_grid(n: int = 16, L: int = 1) -> list[PlantedFunction]:
    """Planted functions for ``L``-Lipschitz testing on ``{0, 1, ..., n-1}``."""
    pts = list(range(n))

    def spike_fn(indices: Sequence[int]) -> TargetFn:
        table = {x: L * x for x in pts}
        for idx in indices:
            table[idx] += 10 * L
        return table.__getitem__

    rng = random.Random(601)
    rand_table = {x: rng.randrange(0, 6 * L * n // 4 + 4) for x in pts}

    return [
        PlantedFunction(
            name="constant_0",
            fn=tabulate(pts, lambda _x: 0),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Constant 0 (in-region)",
        ),
        PlantedFunction(
            name="linear_slope_L",
            fn=tabulate(pts, lambda x: L * x),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description=f"Linear slope {L}*x (tightly L-Lipschitz, in-region)",
        ),
        PlantedFunction(
            name="triangle_wave",
            fn=tabulate(pts, lambda x: L * min(x, n - 1 - x)),
            in_region=True,
            expected_dist_upper=Fraction(0),
            description="Triangle wave with slope +-L (in-region)",
        ),
        PlantedFunction(
            name=f"lip_spike_1/{n}",
            fn=spike_fn([n // 2]),
            in_region=False,
            expected_dist_upper=Fraction(1, n),
            description=f"Linear slope L with 1/{n} interior spike (+10L)",
        ),
        PlantedFunction(
            name=f"lip_spike_2/{n}",
            fn=spike_fn([n // 3, (2 * n) // 3]),
            in_region=False,
            expected_dist_upper=Fraction(2, n),
            description=f"Linear slope L with 2/{n} interior spikes (+10L)",
        ),
        PlantedFunction(
            name="steep_slope_3L",
            fn=tabulate(pts, lambda x: 3 * L * x),
            in_region=False,
            expected_dist_upper=None,
            description=f"Steep linear {3 * L}*x (violates L-Lipschitz at every pair)",
        ),
        PlantedFunction(
            name="alternating_spike",
            fn=tabulate(pts, lambda x: (4 * L) * (x & 1)),
            in_region=False,
            expected_dist_upper=Fraction(1, 2),
            description=f"Alternating 0 / {4 * L} wave (exact dist = 1/2)",
        ),
        PlantedFunction(
            name="random_grid",
            fn=rand_table.__getitem__,
            in_region=False,
            expected_dist_upper=None,
            description="Seeded random integer values on grid (far from L-Lipschitz)",
        ),
    ]


# ---------------------------------------------------------------------------
# Exhaustive & planted enumeration helpers for local-to-global cross-checks
# ---------------------------------------------------------------------------


def all_boolean_functions(domain: Sequence[Any]) -> Iterator[tuple[int, TargetFn]]:
    """Yield ``(mask, fn)`` for all ``2^|domain|`` Boolean functions on ``domain``."""
    dom = list(domain)
    n = len(dom)
    for mask in range(1 << n):
        table = {dom[i]: (mask >> i) & 1 for i in range(n)}
        yield mask, table.__getitem__


def enumerated_d4_linearity_pool(num_random: int = 100, seed: int = 9001) -> list[tuple[str, TargetFn]]:
    """Rich deterministic pool of ``F_2^4 -> Z_2`` functions for BLR cross-checks.

    Covers all 16 linear functionals, all 16 single-bit flips of parity, all
    C(16, 2) = 120 two-bit flips of parity, affine shifts, quadratic bent,
    all symmetric weight-threshold functions, and ``num_random`` random tables.
    """
    xs = f2_domain(4)
    full_par = make_parity(4, range(4))
    pool: list[tuple[str, TargetFn]] = []
    # All 16 linear functionals
    for idx, a in enumerate(xs):
        pool.append((f"linear_{idx}", tabulate(xs, lambda x, a=a: sum(ai & xi for ai, xi in zip(a, x)) & 1)))
    # All 16 single-bit flips of full parity
    for i in range(16):
        pool.append((f"par_1flip_{i}", flip_fraction_bool(xs, full_par, 1, seed=0, indices=[i])))
    # All 120 two-bit flips of full parity
    for i, j in itertools.combinations(range(16), 2):
        pool.append((f"par_2flip_{i}_{j}", flip_fraction_bool(xs, full_par, 2, seed=0, indices=[i, j])))
    # Affine shifts, bent, symmetric thresholds
    pool.append(("const_1", tabulate(xs, lambda _x: 1)))
    pool.append(("affine_par", tabulate(xs, lambda x: full_par(x) ^ 1)))
    pool.append(("quad_bent", make_quad_bent_d4()))
    for thresh in range(5):
        pool.append((f"thresh_ge_{thresh}", tabulate(xs, lambda x, t=thresh: 1 if sum(x) >= t else 0)))
    # Seeded random functions
    for r_idx in range(num_random):
        pool.append((f"rand_{r_idx}", random_bool_fn(xs, seed=seed + r_idx)))
    return pool


# ---------------------------------------------------------------------------
# Full & fast conformance suite builders
# ---------------------------------------------------------------------------


def build_conformance_suite(
    *,
    fast: bool = False,
    tau: Fraction = Fraction(1, 20),
    base_seed: int = 20260401,
) -> list[SuiteCase]:
    """Assemble the tester x planted-family conformance matrix.

    Parameter choices and Hoeffding flakiness justification:
    - Full mode: ``m = 80`` queries, ``runs = 500`` repeats, ``slack = 0.07``.
      Monte Carlo exceedance probability ``<= exp(-2 * 500 * 0.07^2) = exp(-4.9) < 0.0075``.
    - Fast mode (for unit tests < 20s): ``m = 60``, ``runs = 250``, ``slack = 0.09``.
      Monte Carlo exceedance probability ``<= exp(-2 * 250 * 0.09^2) = exp(-4.05) < 0.0175``.
    """
    m = 60 if fast else 80
    runs = 250 if fast else 500
    slack = 0.09 if fast else 0.07

    groups: list[tuple[LocalCheckTester, list[PlantedFunction]]] = [
        (make_linearity_tester(d=4), planted_linearity_f2(d=4)),
        (make_cyclic_invariance_tester(d=4), planted_cyclic_invariance(d=4)),
        (make_zp_anti_translation_tester(p=5), planted_zp_modadd_invariance(p=5)),
        (make_zp_translation_tester(p=7), planted_zp_translation(p=7)),
        (make_mod_p_additivity_tester(p=5), planted_mod_p_additivity(p=5)),
        (make_junta_tester(d=4, J=(0, 1)), planted_junta(d=4, J=(0, 1))),
        (make_lipschitz_grid_tester(n=16, r=2, L=1), planted_lipschitz_grid(n=16, L=1)),
    ]

    cases: list[SuiteCase] = []
    seed_cursor = base_seed
    for tester, families in groups:
        if not fast:
            selected = families
        else:
            in_reg = [pf for pf in families if pf.in_region][:2]
            corrupted = [pf for pf in families if (not pf.in_region) and pf.expected_dist_upper is not None][:1]
            far = [families[-1]]
            seen: set[str] = set()
            selected = []
            for pf in in_reg + corrupted + far:
                if pf.name not in seen:
                    seen.add(pf.name)
                    selected.append(pf)
        for planted in selected:
            cases.append(
                SuiteCase(
                    tester=tester,
                    planted=planted,
                    m=m,
                    tau=tau,
                    runs=runs,
                    slack=slack,
                    seed=seed_cursor,
                )
            )
            seed_cursor += 1
    for tester, families in [
        (make_symmetry_tester(4), planted_symmetry(4)),
        (make_lipschitz_all_pairs_tester(16), planted_lipschitz_grid(16)),
    ]:
        for planted in families:
            cases.append(SuiteCase(tester, planted, m, tau, runs, slack, seed_cursor))
            seed_cursor += 1

    margin = Fraction(1, 8)
    for axis in (0, 1):
        tester = make_generator_vote_tester(5, axis)
        for planted in planted_generator_votes(5, axis):
            cases.append(SuiteCase(tester, planted, m, Fraction(1, 2) - margin,
                                   runs, slack, seed_cursor, generator_margin=margin))
            seed_cursor += 1
    return cases
