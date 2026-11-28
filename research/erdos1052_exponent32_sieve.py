"""Replay exclusions for Erdős 1052 when the repeated prime's exponent is 32 mod 64.

The reduction in PR 15903 leaves primes z in [7, 2100) to consider. For each z,
use the prime factors up to the search limit of z^32 + 1, then close under prime
divisors of p + 1 for forced simple odd primes p. A square or two different
sources for an odd prime other than z contradict the balance equation.

The certificate uses parent 0 for z^32 + 1. Unresolved primes are printed and
included in the JSON output. Install SymPy to run the script.
"""

import argparse
from collections import deque
from functools import lru_cache
import json
from pathlib import Path

from sympy import factorint, isprime, sieve


ROOT_LIMIT = 10_000_000


@lru_cache(maxsize=None)
def successor_factors(prime):
    return tuple((int(q), int(e)) for q, e in sorted(factorint(prime + 1).items()))


def find_exclusion(z, root_primes):
    pending = deque()
    for prime in root_primes:
        if pow(z, 32, prime) == prime - 1:
            square = prime * prime
            exponent = 2 if pow(z, 32, square) == square - 1 else 1
            pending.append((prime, exponent, 0))

    source = {}
    chain = []
    while pending:
        prime, exponent, parent = pending.popleft()
        if prime in (2, z):
            continue
        if exponent >= 2 or (prime in source and parent != source[prime]):
            return {"z": z, "chain": chain, "collision": [prime, exponent, parent]}
        if prime in source:
            continue
        source[prime] = parent
        chain.append([prime, exponent, parent])
        pending.extend((q, exp, prime) for q, exp in successor_factors(prime))
    return None


def verify(certificate):
    """Check the certificate using primality tests and exact modular arithmetic."""
    z = certificate["z"]
    assert 7 <= z < 2100 and isprime(z)
    sources = {}
    chain = certificate["chain"]
    for index, (prime, exponent, parent) in enumerate(chain + [certificate["collision"]]):
        assert prime not in (2, z) and isprime(prime) and exponent >= 1
        modulus = prime ** exponent
        if parent == 0:
            assert pow(z, 32, modulus) == modulus - 1
        else:
            assert parent in sources and (parent + 1) % modulus == 0
        if index == len(chain):
            assert exponent >= 2 or (prime in sources and sources[prime] != parent)
        else:
            assert exponent == 1 and prime not in sources
            sources[prime] = parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("erdos1052-e32-exclusions.json"))
    args = parser.parse_args()

    candidates = list(map(int, sieve.primerange(7, 2100)))
    root_primes = [int(p) for p in sieve.primerange(3, ROOT_LIMIT + 1) if p % 64 == 1]
    certificates, remaining = [], []
    for z in candidates:
        certificate = find_exclusion(z, root_primes)
        if certificate is None:
            remaining.append(z)
        else:
            verify(certificate)
            certificates.append(certificate)

    result = {"root_limit": ROOT_LIMIT, "certificates": certificates, "remaining": remaining}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(certificates)} exclusions out of {len(candidates)} primes.")
    print(f"Remaining {len(remaining)} primes: {', '.join(map(str, remaining))}")


if __name__ == "__main__":
    main()
