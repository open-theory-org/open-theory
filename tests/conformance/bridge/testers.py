"""Local-check bridge testers mirroring ``formal/core/Theorems/Bridge/``.

This module implements the generic IID local-check tester and concrete checks
corresponding to OpenTheory's assumption-space primitives (``Assumptions.World.Task``)
and bridge theorems (``Theorems.Bridge.*``):

- Generic local-check tester: draw ``m`` IID queries ``q ~ Q``, count
  violations ``not check(f, q)``, accept iff ``violations <= tau * m``.
  Mirrors ``OpenTheory.Theorems.Bridge.violations``, ``OpenTheory.Theorems.Bridge.Accepts``,
  ``OpenTheory.Theorems.Bridge.accepts_of_forall``, ``OpenTheory.Theorems.Bridge.accept_le``,
  and ``OpenTheory.Theorems.Bridge.locate`` in ``formal/core/Theorems/Bridge/Basic.lean`` and
  ``formal/core/Theorems/Bridge/Tester.lean``.
- Linearity over ``F_2^d`` (BLR): mirrors ``OpenTheory.Theorems.Bridge.linearityCheck``,
  ``OpenTheory.Theorems.Bridge.Testers.Linearity.{rej,dist,rej_eq_zero_of_isAddHom,blr}``, and
  ``OpenTheory.Theorems.Bridge.Testers.{linearity_localToGlobal,locate_linearity}`` (``c = 1``).
- Group invariance: mirrors ``OpenTheory.Theorems.Bridge.invarianceCheck``,
  ``OpenTheory.Assumptions.World.Task.Invariant``, and
  ``OpenTheory.Assumptions.Instances.ModArith.addTarget_invariant``.
  The invariant query law has local-to-global constant 1.
- ``k``-junta outside ``J``: mirrors ``OpenTheory.Assumptions.World.Task.Junta`` and
  ``OpenTheory.Theorems.Bridge.Testers.Junta.{flipAt,flipRej,flipRej_eq_zero_of_junta,exists_junta_dist_le}``
  (``c = |J^c| / 2``); queries ``(x, i)`` with ``x`` uniform on ``{0,1}^d`` and
  ``i`` uniform in ``{0,...,d-1} \\ J``, checking ``f(x^{oplus i}) == f(x)``.
- Modular-addition / ``Z_p`` additivity: mirrors
  ``OpenTheory.Theorems.Bridge.Testers.LinearityZMod.{rej,dist,blr}`` and
  ``OpenTheory.Theorems.Instances.ModArith.Bridge.ModularAddition.modularAddition_complete``
  (``dist <= ((3 - sqrt(5)) / 2) * rej`` when ``rej < 1/6``).
- Permutation symmetry uses every coordinate permutation (constant 1).
- Generator votes use uniform shifts and the prescribed vote 1.
- Lipschitz uses uniform ordered pairs (constant N), with a separate local-pairs variant.
- Two-sample shift uses the maximum empirical mean gap over a finite test battery.

All exact rejection probabilities ``exact_rej`` and exact distances
``exact_dist_*`` are returned as exact ``fractions.Fraction`` values to avoid
floating-point rounding artifacts in numerical cross-checks of Lean statements.
"""
from __future__ import annotations

import itertools
import math
import random
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Iterable, Sequence

TargetFn = Callable[[Any], Any]
CheckFn = Callable[[TargetFn, Any], bool]
QuerySampler = Callable[[random.Random], Any]


@dataclass(frozen=True)
class TesterOutcome:
    """Result of one execution of a generic local-check tester."""

    accepted: bool
    violations: int
    m: int
    tau: Fraction

    @property
    def empirical_rej(self) -> Fraction:
        return Fraction(self.violations, self.m)


@dataclass(frozen=True)
class LocalCheckTester:
    """Bundle pairing a local check, its query law Q, and exact distance oracle.

    Attributes:
        name: Human-readable tester identifier.
        check: Predicate ``check(f, q) -> bool`` returning ``True`` when ``f``
            satisfies the local constraint at query ``q`` (violation iff
            ``False``).
        sample_query: Draws one IID query ``q ~ Q`` using a ``random.Random``.
        query_space: Returns all queries in the uniform finite query space
            ``Q`` (used to compute exact ``rej(f)``).
        domain: Returns all inputs in the finite domain ``X``.
        exact_dist_fn: Computes exact Hamming distance from ``f`` to the
            associated assumption region under the uniform population on ``X``.
        local_to_global_c: Proven constant ``c`` such that
            ``exact_dist(f) <= c * exact_rej(f)`` for all ``f`` on ``X``, or
            ``None`` when there is no unconditional rational bound to check.
        conditional_bound: Optional exact comparison returning None outside its hypotheses.
        lean_alignment: Reference to the corresponding Lean module/theorem or
            alignment marker.
    """

    name: str
    check: CheckFn
    sample_query: QuerySampler
    query_space: Callable[[], list[Any]]
    domain: Callable[[], list[Any]]
    exact_dist_fn: Callable[[TargetFn], Fraction]
    local_to_global_c: Fraction | None
    lean_alignment: str
    conditional_bound: Callable[[Fraction, Fraction], bool | None] | None = None

    def check_local_to_global(self, distance: Fraction, rejection: Fraction) -> bool | None:
        """Return the exact comparison, or None when no bound applies."""
        if self.conditional_bound is not None:
            return self.conditional_bound(distance, rejection)
        if self.local_to_global_c is not None:
            return distance <= self.local_to_global_c * rejection
        return None

    def run(
        self,
        f: TargetFn,
        m: int,
        tau: float | Fraction,
        rng: random.Random,
    ) -> TesterOutcome:
        """Run ``m`` IID queries and accept iff ``violations <= tau * m``."""
        return run_local_tester(f, self.sample_query, self.check, m, tau, rng)

    def exact_rej(self, f: TargetFn) -> Fraction:
        """Exact violation probability under uniform ``Q``."""
        return exact_rej(f, self.query_space(), self.check)

    def exact_dist(self, f: TargetFn) -> Fraction:
        """Exact Hamming distance to the region under uniform ``X``."""
        return self.exact_dist_fn(f)


def run_local_tester(
    f: TargetFn,
    sample_query: QuerySampler,
    check: CheckFn,
    m: int,
    tau: float | Fraction,
    rng: random.Random,
) -> TesterOutcome:
    """Generic IID local-check tester.

    Draws ``m`` IID queries ``q_1, ..., q_m ~ Q``, counts violations
    ``not check(f, q_i)``, and accepts iff ``violations <= tau * m``.

    Mirrors ``OpenTheory.Theorems.Bridge.violations`` and ``OpenTheory.Theorems.Bridge.Accepts``
    in ``formal/core/Theorems/Bridge/Basic.lean`` (``(violations check f qs : ℝ) ≤ τ * m``).
    """
    if m <= 0:
        raise ValueError(f"m must be positive, got {m}")
    tau_frac = tau if isinstance(tau, Fraction) else Fraction(str(tau))
    if tau_frac < 0 or tau_frac > 1:
        raise ValueError(f"tau must be in [0, 1], got {tau}")
    violations = 0
    for _ in range(m):
        q = sample_query(rng)
        if not check(f, q):
            violations += 1
    accepted = Fraction(violations) <= tau_frac * m
    return TesterOutcome(accepted=accepted, violations=violations, m=m, tau=tau_frac)


def exact_rej(f: TargetFn, queries: Iterable[Any], check: CheckFn) -> Fraction:
    """Exact rejection probability ``|{q in Q : not check(f, q)}| / |Q|``."""
    total = 0
    bad = 0
    for q in queries:
        total += 1
        if not check(f, q):
            bad += 1
    if total == 0:
        raise ValueError("query space must be non-empty")
    return Fraction(bad, total)


def hoeffding_soundness_bound(m: int, t: float) -> float:
    """Hoeffding upper bound ``exp(-2 * m * t^2)`` on tester false-accept rate.

    For IID Bernoulli(p) violation indicators with ``p = rej(f) >= tau + t``
    (``t > 0``), ``P(violations <= tau * m) <= exp(-2 * m * t^2)``.

    Mirrors ``OpenTheory.Theorems.Bridge.accept_le`` in ``formal/core/Theorems/Bridge/Tester.lean``.
    """
    if m <= 0:
        raise ValueError(f"m must be positive, got {m}")
    if t <= 0.0:
        return 1.0
    return math.exp(-2.0 * m * t * t)


def mc_flakiness_bound(runs: int, slack: float) -> float:
    """Hoeffding bound ``exp(-2 * runs * slack^2)`` on Monte Carlo exceedance.

    Upper bounds ``P(emp_accept_rate > true_accept_rate + slack)`` over
    ``runs`` independent repeats of the tester.
    """
    if runs <= 0 or slack <= 0.0:
        return 1.0
    return math.exp(-2.0 * runs * slack * slack)


def empirical_acceptance_rate(
    tester: LocalCheckTester,
    f: TargetFn,
    m: int,
    tau: float | Fraction,
    runs: int,
    seed: int,
) -> tuple[float, int]:
    """Run ``tester`` ``runs`` independent times with fixed ``seed``.

    Returns ``(accept_rate, accept_count)``.
    """
    if runs <= 0:
        raise ValueError(f"runs must be positive, got {runs}")
    rng = random.Random(seed)
    accepts = 0
    for _ in range(runs):
        if tester.run(f, m=m, tau=tau, rng=rng).accepted:
            accepts += 1
    return accepts / runs, accepts


# ---------------------------------------------------------------------------
# 1. Linearity over F_2^d (BLR) — mirrors formal/core/Theorems/Bridge/Testers/Linearity.lean
# ---------------------------------------------------------------------------


def f2_domain(d: int) -> list[tuple[int, ...]]:
    """All ``2^d`` vectors in ``F_2^d = {0, 1}^d`` in lexicographic order."""
    if d < 0:
        raise ValueError(f"dimension d must be >= 0, got {d}")
    return list(itertools.product((0, 1), repeat=d))


def f2_add(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    """Addition in ``F_2^d``: coordinatewise sum mod 2."""
    return tuple((a + b) & 1 for a, b in zip(x, y))


def f2_dot(a: tuple[int, ...], x: tuple[int, ...]) -> int:
    """Inner product ``<a, x> mod 2`` over ``F_2^d``."""
    return sum(ai & xi for ai, xi in zip(a, x)) & 1


def linearity_check(f: TargetFn, q: tuple[tuple[int, ...], tuple[int, ...]]) -> bool:
    """BLR local additivity check: ``(f(x) + f(y)) mod 2 == f(x + y) mod 2``.

    Mirrors ``OpenTheory.Theorems.Bridge.Testers.Linearity.rej`` (violation iff
    ``f p.1 + f p.2 != f (p.1 + p.2)`` in ``ZMod 2``).
    """
    x, y = q
    return ((f(x) + f(y)) & 1) == (f(f2_add(x, y)) & 1)


def exact_dist_linearity(f: TargetFn, d: int) -> Fraction:
    """Exact minimum Hamming distance from ``f : F_2^d -> Z_2`` to ``IsAddHom``.

    Enumerates all ``2^d`` additive homomorphisms ``g_a(x) = <a, x> mod 2``
    and computes ``min_a dist(f, g_a)``, mirroring
    ``OpenTheory.Theorems.Bridge.Testers.Linearity.dist`` and ``OpenTheory.Theorems.Bridge.Testers.Linearity.blr``.
    """
    xs = f2_domain(d)
    vals = [f(x) & 1 for x in xs]
    best = len(xs)
    for a in xs:
        disagree = sum(
            1 for x, fx in zip(xs, vals) if fx != f2_dot(a, x)
        )
        if disagree < best:
            best = disagree
    return Fraction(best, len(xs))


def make_linearity_tester(d: int) -> LocalCheckTester:
    """Construct the BLR linearity tester on ``F_2^d -> Z_2``.

    Query law ``Q``: uniform ordered pairs ``(x, y) in F_2^d x F_2^d``.
    Local-to-global constant ``c = 1`` matches ``OpenTheory.Theorems.Bridge.Testers.Linearity.blr``.
    """
    xs = f2_domain(d)
    n = len(xs)

    def sample_query(rng: random.Random) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (xs[rng.randrange(n)], xs[rng.randrange(n)])

    def query_space() -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
        return [(x, y) for x in xs for y in xs]

    return LocalCheckTester(
        name=f"linearity(F2^{d})",
        check=linearity_check,
        sample_query=sample_query,
        query_space=query_space,
        domain=lambda: list(xs),
        exact_dist_fn=lambda f: exact_dist_linearity(f, d),
        local_to_global_c=Fraction(1, 1),
        lean_alignment=(
            "OpenTheory.Theorems.Bridge.linearityCheck / "
            "OpenTheory.Theorems.Bridge.Testers.{linearity_localToGlobal,locate_linearity} & "
            "OpenTheory.Theorems.Bridge.Testers.Linearity.{rej,dist,blr} (c = 1)"
        ),
    )


# ---------------------------------------------------------------------------
# 1b. Additivity over Z_p^2 -> Z_p (for modular addition)
# ---------------------------------------------------------------------------


def mod_p_additivity_check(p: int) -> CheckFn:
    """Additivity check on ``Z_p^2 -> Z_p``: ``(f(x) + f(y)) % p == f(x + y) % p``."""

    def _check(f: TargetFn, q: tuple[tuple[int, int], tuple[int, int]]) -> bool:
        x, y = q
        xy = ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
        return ((f(x) + f(y)) % p) == (f(xy) % p)

    return _check


def exact_dist_mod_p_additivity(f: TargetFn, p: int) -> Fraction:
    """Exact minimum Hamming distance from ``f : Z_p^2 -> Z_p`` to ``IsAddHom``.

    Enumerates all ``p^2`` group homomorphisms ``(a, b) |-> (c1*a + c2*b) % p``.
    """
    xs = [(a, b) for a in range(p) for b in range(p)]
    vals = [f(x) % p for x in xs]
    best = len(xs)
    for c1 in range(p):
        for c2 in range(p):
            disagree = sum(
                1 for (a, b), fx in zip(xs, vals) if fx != ((c1 * a + c2 * b) % p)
            )
            if disagree < best:
                best = disagree
    return Fraction(best, len(xs))


def zmod_blr_bound(distance: Fraction, rejection: Fraction) -> bool | None:
    """Check the exact irrational BLR bound for rejection strictly below 1/6."""
    if rejection >= Fraction(1, 6):
        return None
    gap = 3 * rejection - 2 * distance
    return gap >= 0 and gap**2 >= 5 * rejection**2


def make_mod_p_additivity_tester(p: int) -> LocalCheckTester:
    """Additivity tester on ``Z_p^2 -> Z_p`` (mirrors ``ModArith.addTarget_isAddHom``)."""
    xs = [(a, b) for a in range(p) for b in range(p)]
    n = len(xs)

    def sample_query(rng: random.Random) -> tuple[tuple[int, int], tuple[int, int]]:
        return (xs[rng.randrange(n)], xs[rng.randrange(n)])

    def query_space() -> list[tuple[tuple[int, int], tuple[int, int]]]:
        return [(x, y) for x in xs for y in xs]

    return LocalCheckTester(
        name=f"additivity(Z_{p}^2)",
        check=mod_p_additivity_check(p),
        sample_query=sample_query,
        query_space=query_space,
        domain=lambda: list(xs),
        exact_dist_fn=lambda f: exact_dist_mod_p_additivity(f, p),
        local_to_global_c=None,
        lean_alignment="OpenTheory.Theorems.Bridge.linearityCheck / OpenTheory.Theorems.Bridge.Testers.LinearityZMod.blr",
        conditional_bound=zmod_blr_bound,
    )


# ---------------------------------------------------------------------------
# 2. Group invariance — mirrors Assumptions.World.Task.Invariant & Theorems.Bridge.Testers.Invariance
# ---------------------------------------------------------------------------


def invariance_check(act: Callable[[Any, Any], Any]) -> CheckFn:
    """Group invariance check on query ``(x, g)``: ``f(act(g, x)) == f(x)``."""

    def _check(f: TargetFn, q: tuple[Any, Any]) -> bool:
        x, g = q
        return f(act(g, x)) == f(x)

    return _check


def compute_orbits(
    domain: Sequence[Any],
    group: Sequence[Any],
    act: Callable[[Any, Any], Any],
) -> list[list[Any]]:
    """Partition finite ``domain`` into exact orbits under the action of ``group``."""
    visited: set[Any] = set()
    orbits: list[list[Any]] = []
    for x0 in domain:
        if x0 in visited:
            continue
        orbit: list[Any] = []
        queue = deque([x0])
        visited.add(x0)
        while queue:
            u = queue.popleft()
            orbit.append(u)
            for g in group:
                v = act(g, u)
                if v not in visited:
                    visited.add(v)
                    queue.append(v)
        orbits.append(orbit)
    return orbits


def exact_dist_invariance(
    f: TargetFn,
    domain: Sequence[Any],
    group: Sequence[Any],
    act: Callable[[Any, Any], Any],
) -> Fraction:
    """Exact minimum Hamming distance from ``f`` to any ``G``-invariant function.

    An invariant function is constant on each orbit ``O`` of ``G`` in ``X``.
    The closest invariant function assigns each orbit its plurality value of
    ``f``, giving ``sum_O (|O| - max_y |{x in O : f(x) = y}|) / |X|``.
    """
    orbits = compute_orbits(domain, group, act)
    disagreements = 0
    for orbit in orbits:
        counts = Counter(f(x) for x in orbit)
        max_count = max(counts.values())
        disagreements += len(orbit) - max_count
    return Fraction(disagreements, len(domain))


def cyclic_shift_action(k: int, x: tuple[int, ...]) -> tuple[int, ...]:
    """Left cyclic shift of coordinate tuple ``x`` by ``k mod len(x)``."""
    d = len(x)
    if d == 0:
        return x
    shift = k % d
    return x[shift:] + x[:shift]


def zp_anti_translation_action(p: int) -> Callable[[int, tuple[int, int]], tuple[int, int]]:
    """Action ``g . (a, b) = ((a + g) % p, (b - g) % p)`` of ``Z_p`` on ``Z_p^2``.

    Mirrors ``OpenTheory.Assumptions.Instances.ModArith.addTarget_invariant``.
    """

    def _act(g: int, x: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] + g) % p, (x[1] - g) % p)

    return _act


def zp_translation_action(p: int) -> Callable[[int, int], int]:
    """Additive translation ``g . x = (x + g) % p`` of ``Z_p`` on ``Z_p``."""

    def _act(g: int, x: int) -> int:
        return (x + g) % p

    return _act


def make_invariance_tester(
    name: str,
    domain: Sequence[Any],
    group: Sequence[Any],
    act: Callable[[Any, Any], Any],
    c: Fraction = Fraction(1, 1),
    lean_alignment: str = (
        "OpenTheory.Theorems.Bridge.invarianceCheck / OpenTheory.Theorems.Bridge.Testers.Invariance.locate_invariance"
    ),
) -> LocalCheckTester:
    """Construct a group-invariance tester with uniform ``x in X`` and ``g in G``."""
    dom_list = list(domain)
    grp_list = list(group)
    n_x = len(dom_list)
    n_g = len(grp_list)

    def sample_query(rng: random.Random) -> tuple[Any, Any]:
        return (dom_list[rng.randrange(n_x)], grp_list[rng.randrange(n_g)])

    def query_space() -> list[tuple[Any, Any]]:
        return [(x, g) for x in dom_list for g in grp_list]

    return LocalCheckTester(
        name=name,
        check=invariance_check(act),
        sample_query=sample_query,
        query_space=query_space,
        domain=lambda: list(dom_list),
        exact_dist_fn=lambda f: exact_dist_invariance(f, dom_list, grp_list, act),
        local_to_global_c=c,
        lean_alignment=lean_alignment,
    )


def make_cyclic_invariance_tester(
    d: int,
    c: Fraction = Fraction(1, 1),
) -> LocalCheckTester:
    """Group-invariance tester for cyclic coordinate shifts ``Z_d`` on ``{0,1}^d``."""
    return make_invariance_tester(
        name=f"invariance(cyclic_shift, F2^{d})",
        domain=f2_domain(d),
        group=list(range(d)),
        act=cyclic_shift_action,
        c=c,
    )


def make_zp_anti_translation_tester(
    p: int,
    c: Fraction = Fraction(1, 1),
) -> LocalCheckTester:
    """Group-invariance tester for ``Z_p`` action ``(a+g, b-g)`` on ``Z_p^2``.

    Directly mirrors ``OpenTheory.Assumptions.Instances.ModArith.addTarget_invariant``.
    """
    return make_invariance_tester(
        name=f"invariance(Z_{p}_modadd, Z_{p}^2)",
        domain=[(a, b) for a in range(p) for b in range(p)],
        group=list(range(p)),
        act=zp_anti_translation_action(p),
        c=c,
    )


def make_symmetry_tester(d: int) -> LocalCheckTester:
    """Mirror symmetryCheck with uniform inputs and uniform coordinate permutations."""
    return make_invariance_tester(
        name=f"symmetry(F2^{d})",
        domain=f2_domain(d),
        group=list(itertools.permutations(range(d))),
        act=lambda permutation, x: tuple(x[i] for i in permutation),
        lean_alignment="OpenTheory.Theorems.Bridge.symmetryCheck / OpenTheory.Theorems.Bridge.Testers.locate_symmetry",
    )


def make_generator_vote_tester(p: int, axis: int) -> LocalCheckTester:
    """Mirror generatorCheck for the coordinate generator on the given axis."""
    if p <= 0 or axis not in (0, 1):
        raise ValueError("generator vote requires p > 0 and axis 0 or 1")
    points = list(itertools.product(range(p), repeat=2))

    def check(f: TargetFn, y: tuple[int, int]) -> bool:
        """Check that the generator difference at shift y equals 1 modulo p."""
        shifted = ((y[0] + (axis == 0)) % p, (y[1] + (axis == 1)) % p)
        return (f(shifted) - f(y) - 1) % p == 0

    def distance(f: TargetFn) -> Fraction:
        """Measure Hamming distance to targets voting 1 at every shift on this axis."""
        fibers = [Counter() for _ in range(p)]
        for y in points:
            fibers[y[1 - axis]][(f(y) - y[axis]) % p] += 1
        return Fraction(p * p - sum(max(fiber.values()) for fiber in fibers), p * p)

    return LocalCheckTester(
        name=f"generator_vote(e{axis + 1}, Z_{p}^2)",
        check=check,
        sample_query=lambda rng: rng.choice(points),
        query_space=lambda: points.copy(),
        domain=lambda: points.copy(),
        exact_dist_fn=distance,
        local_to_global_c=None,
        lean_alignment="OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLaw.{generatorCheck,generator_accept_le} (one vote; the joint event of locate_groupLaw is not exercised)",
    )


def make_zp_translation_tester(
    p: int,
    c: Fraction = Fraction(1, 1),
) -> LocalCheckTester:
    """Group-invariance tester for 1D ``Z_p`` translations ``x |-> (x + g) % p``."""
    return make_invariance_tester(
        name=f"invariance(Z_{p}_shift, Z_{p})",
        domain=list(range(p)),
        group=list(range(p)),
        act=zp_translation_action(p),
        c=c,
    )


# ---------------------------------------------------------------------------
# 3. k-junta outside J — mirrors OpenTheory.Assumptions.World.Task.Junta
# ---------------------------------------------------------------------------


def flip_bit(x: tuple[int, ...], i: int) -> tuple[int, ...]:
    """Return ``x`` with coordinate ``i`` flipped (``x[i] ^ 1``)."""
    lst = list(x)
    lst[i] ^= 1
    return tuple(lst)


def junta_check(f: TargetFn, q: tuple[tuple[int, ...], int]) -> bool:
    """Junta local check on ``(x, i)`` with ``i not in J``: ``f(x^{oplus i}) == f(x)``."""
    x, i = q
    return f(flip_bit(x, i)) == f(x)


def exact_dist_junta(f: TargetFn, d: int, J: Iterable[int]) -> Fraction:
    """Exact minimum Hamming distance from ``f : {0,1}^d -> Y`` to ``Junta J``.

    Groups inputs by their projection ``x_J`` and takes the plurality label on
    each fiber ``{x : x_J = u}``.
    """
    j_sorted = tuple(sorted(set(J)))
    xs = f2_domain(d)
    fibers: dict[tuple[int, ...], list[Any]] = {}
    for x in xs:
        key = tuple(x[i] for i in j_sorted)
        fibers.setdefault(key, []).append(f(x))
    disagreements = 0
    for vals in fibers.values():
        counts = Counter(vals)
        disagreements += len(vals) - max(counts.values())
    return Fraction(disagreements, len(xs))


def make_junta_tester(d: int, J: Iterable[int]) -> LocalCheckTester:
    """Construct the ``k``-junta tester outside ``J`` on ``{0,1}^d``.

    Query law ``Q``: ``x`` uniform in ``{0,1}^d``, coordinate ``i`` uniform in
    ``{0,...,d-1} \\ J``. Local-to-global constant ``c = |outside| / 2`` follows
    from hybrid path coupling / hypercube Poincaré on each fiber.
    """
    j_set = set(J)
    if not j_set.issubset(range(d)):
        raise ValueError(f"J={J} contains coordinate outside 0..{d - 1}")
    outside = [i for i in range(d) if i not in j_set]
    if not outside:
        raise ValueError("J must be a proper subset of {0, ..., d-1} so outside is non-empty")
    xs = f2_domain(d)
    n_x = len(xs)
    n_out = len(outside)
    j_sorted = tuple(sorted(j_set))

    def sample_query(rng: random.Random) -> tuple[tuple[int, ...], int]:
        return (xs[rng.randrange(n_x)], outside[rng.randrange(n_out)])

    def query_space() -> list[tuple[tuple[int, ...], int]]:
        return [(x, i) for x in xs for i in outside]

    return LocalCheckTester(
        name=f"junta(d={d}, J={list(j_sorted)})",
        check=junta_check,
        sample_query=sample_query,
        query_space=query_space,
        domain=lambda: list(xs),
        exact_dist_fn=lambda f: exact_dist_junta(f, d, j_sorted),
        local_to_global_c=Fraction(n_out, 2),
        lean_alignment=(
            "OpenTheory.Theorems.Bridge.Testers.Junta.{flipAt,flipRej,flipRej_eq_zero_of_junta,exists_junta_dist_le} "
            "(c = |J^c| / 2)"
        ),
    )


# ---------------------------------------------------------------------------
# 4. Lipschitz at scale r — mirrors OpenTheory.Assumptions.World.Task.Lipschitz
# ---------------------------------------------------------------------------


def lipschitz_check(
    L: int | Fraction | float,
    metric: Callable[[Any, Any], int | Fraction | float],
) -> CheckFn:
    """Lipschitz local check on ``(x, x')``: ``|f(x) - f(x')| <= L * metric(x, x')``."""
    L_exact = L if isinstance(L, (int, Fraction)) else Fraction(str(L))

    def _check(f: TargetFn, q: tuple[Any, Any]) -> bool:
        x, xp = q
        fx = f(x)
        fxp = f(xp)
        d_val = metric(x, xp)
        diff = abs(fx - fxp)
        if isinstance(diff, float) or isinstance(d_val, float):
            return diff <= float(L_exact) * float(d_val)
        return Fraction(diff) <= L_exact * Fraction(d_val)

    return _check


def exact_dist_lipschitz_1d(
    f: TargetFn,
    points: Sequence[int | Fraction],
    L: int | Fraction,
) -> Fraction:
    """Exact minimum Hamming distance from ``f`` to globally ``L``-Lipschitz functions on 1D ``points``.

    By the McShane-Whitney extension theorem, ``f|_S`` extends to a globally
    ``L``-Lipschitz function on ``points`` iff ``f|_S`` is ``L``-Lipschitz on
    ``S``. On a sorted 1D domain, the compatibility relation
    ``x_i < x_j and |f(x_i) - f(x_j)| <= L * (x_j - x_i)`` is a strict partial
    order (transitivity holds by the triangle inequality), so the maximum
    compatible subset size equals the longest chain length, computed exactly
    in ``O(N^2)`` by dynamic programming.
    """
    pts = sorted(points)
    n = len(pts)
    if n == 0:
        raise ValueError("points must be non-empty")
    L_exact = Fraction(L)
    vals = [Fraction(f(x)) for x in pts]
    dp = [1] * n
    for j in range(n):
        best = 1
        xj = Fraction(pts[j])
        vj = vals[j]
        for i in range(j):
            if abs(vj - vals[i]) <= L_exact * (xj - Fraction(pts[i])):
                if dp[i] + 1 > best:
                    best = dp[i] + 1
        dp[j] = best
    max_agree = max(dp)
    return Fraction(n - max_agree, n)


def make_lipschitz_grid_tester(
    n: int,
    r: int,
    L: int | Fraction = 1,
) -> LocalCheckTester:
    """Lipschitz tester at scale ``r`` on the 1D grid ``{0, 1, ..., n-1}``.

    Query space: all ordered pairs ``(x, x')`` with ``|x - x'| <= r``, sampled
    uniformly. This restricted query law differs from the all-pairs Lean theorem.
    """
    if n <= 1:
        raise ValueError(f"grid size n must be >= 2, got {n}")
    if r < 1:
        raise ValueError(f"scale r must be >= 1, got {r}")
    L_exact = Fraction(L)
    pts = list(range(n))
    pairs = [(x, xp) for x in pts for xp in pts if abs(x - xp) <= r]
    n_pairs = len(pairs)

    def sample_query(rng: random.Random) -> tuple[int, int]:
        return pairs[rng.randrange(n_pairs)]

    return LocalCheckTester(
        name=f"lipschitz_local_pairs(grid={n}, r={r}, L={L_exact})",
        check=lipschitz_check(L_exact, lambda a, b: abs(a - b)),
        sample_query=sample_query,
        query_space=lambda: list(pairs),
        domain=lambda: list(pts),
        exact_dist_fn=lambda f: exact_dist_lipschitz_1d(f, pts, L_exact),
        local_to_global_c=None,
        lean_alignment=(
            "OpenTheory.Theorems.Bridge.lipschitzCheck (predicate only, restricted query law)"
        ),
    )


def make_lipschitz_all_pairs_tester(n: int, L: int | Fraction = 1) -> LocalCheckTester:
    """Mirror Lipschitz.locate_lipschitz on a 1D grid, including diagonal pairs."""
    if n <= 0 or L < 0:
        raise ValueError("all-pairs Lipschitz requires n > 0 and L >= 0")
    points = list(range(n))
    return LocalCheckTester(
        name=f"lipschitz_all_pairs(N={n}, L={L})",
        check=lipschitz_check(L, lambda a, b: abs(a - b)),
        sample_query=lambda rng: (rng.randrange(n), rng.randrange(n)),
        query_space=lambda: list(itertools.product(points, repeat=2)),
        domain=lambda: points.copy(),
        exact_dist_fn=lambda f: exact_dist_lipschitz_1d(f, points, L),
        local_to_global_c=Fraction(n),
        lean_alignment="OpenTheory.Theorems.Bridge.Testers.Lipschitz.locate_lipschitz",
    )


def two_sample_statistic(
    tests: Sequence[TargetFn], sample_p: Sequence[Any], sample_q: Sequence[Any],
) -> Fraction:
    """Compute the maximum absolute difference in test means, with empty maximum zero."""
    gap = Fraction(0)
    for test in tests:
        mean_p = Fraction(sum(map(test, sample_p))) / len(sample_p)
        mean_q = Fraction(sum(map(test, sample_q))) / len(sample_q)
        gap = max(gap, abs(mean_p - mean_q))
    return gap


def run_two_sample_tester(
    tests: Sequence[TargetFn], population_p: Sequence[Any], population_q: Sequence[Any],
    m: int, tau: Fraction, rng: random.Random,
) -> bool:
    """Draw independent IID samples from finite uniform lists and accept at gap <= tau."""
    if m <= 0:
        raise ValueError("sample size must be positive")
    sample_p = [rng.choice(population_p) for _ in range(m)]
    sample_q = [rng.choice(population_q) for _ in range(m)]
    return two_sample_statistic(tests, sample_p, sample_q) <= tau


def two_sample_tail_bound(num_tests: int, m: int, s: Fraction) -> float:
    """Return the Sampling.soundness and Sampling.completeness bound for tests in [0, 1]."""
    return 4 * num_tests * math.exp(-2 * m * float(s)**2)
