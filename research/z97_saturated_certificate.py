"""Exact rational certificate for the saturated z=97 case of Erdős #1052.

Reproduce with Python 3.10+ and SymPy. The primes tested here are below 2^64,
where SymPy's primality checks are deterministic. All inequality checks use
Fraction. The Lean output checks the final arithmetic for the 11 rows.
"""

import argparse
from collections import deque
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path

from sympy import factorint, isprime

CORE = 97
SATURATED = frozenset({3, 5, 7, 13, 103, 193, 1543, 49663})
MAX_SUCCESSOR = 10**14
WEIGHT_DEPTH = 8
FIBER_EXPONENTS = (34, 30, 25, 21)


def abundance(p):
    return Fraction(p + 1, p)


def default_weight(p):
    return Fraction(p + 1, p - 1)


@cache
def factors_of_successor(p):
    assert p + 1 < 2**64
    factors = {int(q): int(e) for q, e in factorint(p + 1).items()}
    assert prod(q**e for q, e in factors.items()) == p + 1
    assert all(isprime(q) for q in factors)
    return factors


def is_prime(p):
    assert 0 <= p < 2**64
    return isprime(p)


@cache
def implication_closure(known, excluded):
    """Return the positive state, the sources already used, and the extra-prime cutoff."""
    known = set(known)
    excluded = set(excluded) | {CORE}
    sources = {}
    pending = deque(sorted(known))
    lower = prod(abundance(p) for p in known)
    while pending:
        p = pending.popleft()
        if p in excluded or p % 2 == 0 or (p != 5 and p % 3 == 2) or p % 5 == 4:
            return None
        for q, exponent in factors_of_successor(p).items():
            if q in (2, CORE):
                continue
            if q in excluded or exponent != 1 or q == 5 or sources.get(q, p) != p:
                return None
            sources[q] = p
            if q not in known:
                lower *= abundance(q)
                known.add(q)
                pending.append(q)
        if lower >= 2:
            return None
    cutoff = int(lower / (2 - lower)) + 1
    return frozenset(known), sources, cutoff


@cache
def successors_below_cutoff(known, excluded, q):
    known, sources, cutoff = implication_closure(known, excluded)
    far = min(MAX_SUCCESSOR, 2 * q * max(cutoff, q + 1) - 1)
    odd_products = [q]
    for r in sorted(known):
        if r > q and r not in sources:
            odd_products += [u * r for u in odd_products if 2 * u * r - 1 < far]

    small = set()
    for u in odd_products:
        while 2 * u - 1 < far:
            successor = 2 * u - 1
            while successor < far:
                if (
                    successor not in excluded
                    and successor not in known
                    and successor >= cutoff
                    and successor % 3 == 1
                    and successor % 5 != 4
                    and is_prime(successor)
                    and implication_closure(known | {successor}, excluded) is not None
                ):
                    small.add(successor)
                successor = 2 * successor + 1
            u *= CORE
    return far, sorted(small)


@cache
def weight(known, excluded, q, depth):
    """Upper bound for the chain beginning at q, or 1 when q is absent."""
    state = implication_closure(known | {q}, excluded)
    if state is None:
        return Fraction(1)
    known, sources, _ = state
    default = default_weight(q)
    if depth == 0 or q > MAX_SUCCESSOR:
        return default
    if q == 5:
        return abundance(q)
    if q in sources:
        p = sources[q]
        least = min(r for r in factors_of_successor(p) if r not in (2, CORE))
        if least == q:
            return min(default, abundance(q) * weight(known, excluded, p, depth - 1))
        return abundance(q)
    far, small = successors_below_cutoff(known, excluded, q)
    after_q = max([default_weight(far)] + [weight(known, excluded, p, depth - 1) for p in small])
    return min(default, abundance(q) * after_q)


def start_primes_and_tail():
    listed = [2**i - 1 for i in range(2, 33) if is_prime(2**i - 1)]
    # Once k <= 32 are handled, use the minimum 2^33-1 in the doubling tail bound.
    tail = Fraction(2**33, 2**33 - 4)
    for j, exponent in enumerate(FIBER_EXPONENTS, 1):
        u = CORE**j
        listed += [u * 2**i - 1 for i in range(1, exponent + 1) if is_prime(u * 2**i - 1)]
        tail *= Fraction(u * 2**exponent, u * 2**exponent - 2)
    rest = CORE ** (1 + len(FIBER_EXPONENTS))
    tail *= Fraction(rest, rest - 3)
    return listed, tail


START_PRIMES, TAIL = start_primes_and_tail()


def bound_factors(known, excluded):
    state = implication_closure(known, excluded)
    if state is None:
        return None
    known, _, _ = state
    known_twos = sum(factors_of_successor(p)[2] for p in known)
    m_lower = 2 + 4 * ((known_twos + 1) // 4)
    assert m_lower >= known_twos >= 23
    factors = [Fraction(2**m_lower + 1, 2**m_lower), Fraction(CORE**32 + 1, CORE**32), TAIL]
    factors += [weight(known, excluded, q, WEIGHT_DEPTH) for q in START_PRIMES]
    return [f for f in factors if f != 1]


def verify_all_states():
    # Split on the first undecided prime from the successful finite search when the bound requires it.
    decision_order = (210943, 317857, 397303, 524287, 1048573, 1197367, 1938253, 3160063, 3178423)
    rows = []

    def assess(known, excluded):
        factors = bound_factors(known, excluded)
        if factors is None:
            return
        upper = prod(factors)
        if upper < 2:
            rows.append((known - SATURATED, excluded, factors, upper))
            return
        p = next(q for q in decision_order if q not in known | excluded)
        assess(known | {p}, excluded)
        assess(known, excluded | {p})

    assess(SATURATED, frozenset())
    return rows


def write_lean_arithmetic(rows, path):
    lines = [
        'import Mathlib.Tactic.NormNum',
        'import Mathlib.Data.Rat.Defs',
        '',
        'namespace Erdos1052.H2Z97SaturatedArithmetic',
        '',
    ]
    for i, (present, absent, factors, upper) in enumerate(rows, 1):
        lines.append(f'-- Present {sorted(present)}. Absent {sorted(absent)}.')
        lines.append(f'theorem bound{i} :')
        expressions = [f'(({x.numerator} : ℚ) / {x.denominator})' for x in factors]
        lines.append('    ' + ' *\n    '.join(expressions) + ' < 2 := by norm_num')
        lines.append('')
    lines.extend(f'#print axioms bound{i}' for i in range(1, len(rows) + 1))
    lines += ['', 'end Erdos1052.H2Z97SaturatedArithmetic', '']
    path.write_text('\n'.join(lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, help='Write Lean checks of the final arithmetic.')
    args = parser.parse_args()

    rows = verify_all_states()
    assert len(rows) == 11
    for present, absent, _, upper in rows:
        scale = 10**15
        rounded_up = (upper.numerator * scale + upper.denominator - 1) // upper.denominator
        assert upper * scale <= rounded_up < 2 * scale
        print(f'Present {sorted(present)}. Absent {sorted(absent)}.')
        print(f'Upper bound ≤ {rounded_up // scale}.{rounded_up % scale:015d}')
    if args.lean:
        write_lean_arithmetic(rows, args.lean)


if __name__ == '__main__':
    main()
