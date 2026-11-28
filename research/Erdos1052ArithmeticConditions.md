# The arithmetic hypotheses of the non-admissible branch

The hypothesis H3 in the reduction for Erdős 1052 asks for a uniform bound on $a=v_2(n)$ for certain unitary perfect numbers $n$. Every other hypothesis of H3 can hold with $a$ arbitrarily large. The construction below uses Dirichlet's theorem on primes in arithmetic progressions. [Reduction defining H3](https://github.com/lefttosolve2/open-math-agents/pull/15966)

## Construction

Take $t\ge7$, set $a=2^t$, and let $z$ be a prime divisor of $2^a+1$ with $z\equiv2\pmod3$. Such a prime exists since $2^a+1\equiv2\pmod3$. The order of 2 modulo $z$ is $2a$, as it divides $2a$ and does not divide $a$, and $a$ is a power of 2. Hence $z\ge2a+1>19$.

The residue $z-1$ is coprime to $3z$. By Dirichlet's theorem choose a prime $q>z$ with $q\equiv z-1\pmod{3z}$. Then $q\equiv1\pmod3$ and $z\mid q+1$.

Set $n=2^a5^2\cdot19\cdot z^2q$ and $S=\{5,z\}$.

## Verification

- The five factors $2,5,19,z,q$ are distinct primes. In particular $3\nmid n$, the support has odd cardinality, and $S$ is exactly the set of repeated odd primes. It fails the admissibility condition because $5<128$.
- The simple odd primes $19,q$ are $1\bmod3$. The factors $2,5,z$ that are $2\bmod3$ have even exponents $a,2,2$. The prime $z$ also divides $2^a+1$.
- Each repeated odd prime has the required distinct source. For $5$, use $5\mid1+19$. For $z$, use $z\mid1+q$.
- The exponent $a$ is at least 125 and is a multiple of 32. Both conditional Fermat-prime hypotheses, with antecedents $a\equiv8\pmod {16}$ and $a\equiv16\pmod {32}$, therefore hold.

The sum of the unitary divisors divided by $n$ is

$$
(1+2^{-a})(1+5^{-2})(1+19^{-1})(1+z^{-2})(1+q^{-1}).
$$

Each of the five factors is at most $20/19$, and $(20/19)^5<2$. Thus these numbers are never unitary perfect. An upper bound on $a$ in H3 must use a consequence of the unitary-perfect equation.

For example, at $t=7$ the construction works with $z=59649589127497217$ and $q=8470241656104604813$. Direct arithmetic gives a unitary-divisor sum ratio of approximately $1.094736842$.
