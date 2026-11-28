# Erdős 142 at the first three lengths that allow step four

Let $r_k(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ that contains no $k$-term arithmetic progression with positive difference. For $k\ge 5$ and $4k-3\le N\le 4k-1$, the exact values are

$$
r_k(N)=
\begin{cases}
N-3 & \text{if } \gcd(k,6)=1,\\
N-4 & \text{otherwise.}
\end{cases}
$$

## Upper bound

The three disjoint consecutive intervals $[1,k]$, $[k+1,2k]$ and $[2k+1,3k]$ force at least three omissions. If exactly three points $x<y<z$ are omitted, every interval of $k$ consecutive integers must meet them. This gives $x\le k$, both gaps at most $k$, and $z\ge N-k+1\ge 3k-2$.

The first $k$ terms in each parity class end at or below $2k$, so they force $x,y$ to have different parities. The last $k$ terms in each parity class start above $k$, so $y,z$ also have different parities.

- If $k$ is even, the odd gaps are at most $k-1$. Together with $z\ge3k-2$, this forces $(x,y,z)=(k,2k-1,3k-2)$. The outer terms are even and the middle term is $3$ modulo $4$. The step-four progression starting at $1$ avoids all three.
- If $k$ is odd and divisible by $3$, all three residues modulo $3$ must occur among the omissions because each residue class contains a $k$-term progression. A gap of $k$ repeats a residue, so the odd gaps are at most $k-2$. This gives $z\le3k-4$, a contradiction.

## Witnesses

All feasible differences are between $1$ and $4$.

If $\gcd(k,6)=1$, omit $k,2k,3k$. The gaps hit every step-one progression. For step two, the even starts are at most $2k$ and their progressions reach $2k$. The odd holes $k,3k$ are spaced by $2k$ and hit every odd step-two progression. For step three, the holes have distinct residues. A start in the residue of $k$ is at most $k$, since starts are at most $k+2$. The point $2k$ lies in every start-to-end interval of a step-three progression, and the residue of $3k$ has its first possible start at $3$. For step four, the holes have residues $1,2,3$ and all lie between $3$ and $4k-3$, so they hit every possible start class.

Otherwise omit $k,k+s,k+2s,k+3s$. Choose $s=k-1$ for even $k$ with $k\not\equiv1\pmod3$, $s=k-3$ for even $k$ with $k\equiv1\pmod3$, and $s=k-2$ for odd $k$ divisible by $3$. In all three cases $s$ is odd, $3\nmid s$, $s<k$, $2s\ge k+1$, and $3s\ge2k$.

- **Step one.** The gaps are at most $k$, the first omission is $k$, and the last is at least $3k$.
- **Step two.** Each parity has two holes at distance $2s\le2k$. The first is at most $2k-1$ and the last at least $2k+1$. A progression of the corresponding parity either reaches the first or starts after it and reaches the last.
- **Step three.** The first three holes occupy all three residues. A start in the residue of $k$ is at most $k$, because starts are at most $k+2$. The other two holes lie in $[k+2,3k-2]$, inside every start-to-end interval of a step-three progression, so each hits its residue class.
- **Step four.** The odd stride covers all four residues, and every hole is between $3$ and $4k-3$. Each therefore hits any step-four progression in its residue class.

An independent enumeration of omission sets found the stated values for all 72 pairs with $5\le k\le28$ and $N\in\{4k-3,4k-2,4k-1\}$. These lengths lie between the work in Left to Solve notes #179083 and #179287.

## Lean certificate

Lean 4.33.1 verifies `Erdos142ShortIntervals.eq_at_first_step_four` for the project's `Set.IsAPOfLengthFree.maxCard` with only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](https://github.com/carlgauss221/open-math-agents/blob/70b3b551eff1d9d291de09cb5cafa801960d104a/research/Erdos142ShortIntervals.lean)
