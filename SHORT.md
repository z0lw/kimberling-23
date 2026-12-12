# A short solution to Kimberling's Problem 23

[The question](https://faculty.evansville.edu/ck6/integer/unsolved.html) asks which real numbers $r$ have an infinite homogeneous linearly recurrent subsequence in $(\lfloor mr\rfloor)_{m\ge1}$. Write $S$ for this set. The indices increase strictly. Only the values have to satisfy a fixed linear recurrence with constant coefficients.

**Answer.** The following integer $J_n$, computed from the sign, integer part of the magnitude and first $n$ fractional bits alone, never decreases. Then

```math
 \boxed{\quad r\in S \iff J_n\ \text{eventually stops changing}.\quad}
```

Equivalently, write a 1 each time $J_n$ increases and a 0 otherwise. The resulting binary stream must have only finitely many ones. Each step takes polynomial time in the length of the input prefix. The [converse reduction](REDUCTION.md) converts any binary stream to a Liouville number, preserving this decision problem. It also gives a $\Sigma^0_2$-completeness result for programs computing digits in polynomial time.

**The sign can also be omitted.** One may run the test with $c=0$ on $|r|$ for both signs. This gives the same yes/no answer, although the least code may differ. Indeed, rational slopes of either sign work, and at an irrational slope reflection sends each value $u$ to $-u-1$. If $P$ annihilates the values under shift, then $(X-1)P$ annihilates the reflected values. See the [direct real-coefficient theorem](SpecialNumbers/Answer.lean). The signed version below also recovers indices and allows [testing a specified order bound](LAYERS.md).

## Calculate one integer

Put $s=|r|$, $c=\mathbf 1_{r\lt0}$, $z=\lfloor 2^n s\rfloor$, $L=z/2^n$, $U=(z+1)/2^n$. Allow a positive integer $q$ if $L\le1$ or

```math
 \max\left(1,\left\lceil\frac{q-c}{U}\right\rceil\right)
 \le
 \min\left(q,\left\lfloor\frac{q+1-c}{L}\right\rfloor\right).
```

Try the integers $1\le j\le n$ in order. For each one do the following.

1. Read the positions of its set bits in increasing order, numbering the units bit by one. Require an even positive number $2d$ of positions. Call them $w_0,\ldots,w_{2d-1}$.
2. Form $`G=(w_{i+k})_{0\le i,k\lt d}`$. Require $`\det G\ne0`$. Solve $`G a=(w_{i+d})_{0\le i\lt d}`$ over the rationals.
3. Starting with these $2d$ positions, append $n$ entries by $w_{i+d}=\sum_{k\lt d} a_k w_{i+k}$ for $d\le i\lt d+n$. Require **all** $n+2d$ entries to be strictly increasing allowed positive integers.

Return the first $j$ meeting the requirements, or $n+1$ if none does. This is $J_n$. The definition uses no oracle for equality of real numbers, bound on the order, or proposed subsequence.

## Proof

The interval test says that $L\le1$ or some integer $1\le m\le q$ has $q\le mU+c$ and $mL+c\le q+1$. The closed dyadic cells are nested. A trial passing at a later stage therefore passes at every earlier one if tested there. The newly available codes exceed the earlier fallback or equal it. Hence $J_n$ never decreases. It stabilizes if and only if some fixed code passes at every stage. Indeed a stable value must be an actual success once $n$ is large. Conversely a permanent code bounds all $J_n$, even before it enters the search.

For $s\le1$ the code $3$ gives the powers of two and always passes. For $j\ge1$ use the indices $\lceil j/r\rceil$ if $r\gt0$, $\lfloor j/s\rfloor$ if $r\lt0$, and $j$ at zero. These increase strictly and give respectively $j,-j,0$, all recurrent.

Let $s\gt1$. A symbol $q$ is allowed at every stage precisely when

```math
 q\le ms+c\le q+1\qquad\text{for some integer }1\le m\le q. \tag{1}
```

Indeed $L\gt1$ eventually, and one of the finitely many multipliers works at arbitrarily high precisions. Take the limit. The reverse follows from $L\le s\le U$.

Suppose first that $r\in S$. The magnitudes $q_i$ of the given values are recurrent, since the sign is constant. The map $m\mapsto|\lfloor mr\rfloor|$ increases strictly from zero, so $q_i$ are strictly increasing positive integers, each at least its multiplier and satisfying (1). Take their least recurrence order $d$ over the reals. The leading matrix $G=(q_{i+k})_{i,k\lt d}$ is invertible. Otherwise some nonzero linear combination of the first $d$ shifts vanishes in its first $d$ places. It satisfies the same recurrence, hence vanishes everywhere. Solving for its last nonzero coefficient contradicts minimality, since $q_0\gt0$. Thus

```math
 j=\sum_{i=0}^{2d-1}2^{q_i-1}
```

recovers the unique coefficients and all the $q_i$. It passes forever.

Conversely, a permanent code generates a single strictly increasing recurrent integer sequence, since its system is fixed and every finite part is checked. Each term satisfies (1). If $r$ is irrational both inequalities are strict, and the floors at these multipliers are $q$ for $r\gt0$ and $-q$ for $r\lt0$. Increasing magnitudes force increasing multipliers. If $r=p/h$ is rational with $h\gt0$, indices $h,2h,\ldots$ already give the recurrent sequence $p,2p,\ldots$. This also deals with any extra closed endpoints. $\square$

**Coefficients.** Real and monic integer recurrences give the same answer. For an integer sequence satisfying a real recurrence of order $d$, the subgroups generated by successive length-$`d`$ windows in $\mathbb Z^d$ stabilize. Some window is therefore an integer combination of earlier windows. Both sides extend by the original recurrence, giving that integer relation at every shift. See [Lemma 4](PROOF.md) for conventions.

**Cost.** For $n\ge1$ put $h=1+\lfloor\log_2 n\rfloor$. Each seed has $2d\le h$ positions of size at most $h$. Minors of the augmented matrix are bounded by $d!h^d$. Exact elimination with reduced fractions takes polynomial time by the minor bounds, as in [Proposition 2](PROOF.md). Cramer's rule gives a common denominator and numerators of $O(d\log(h+1))$ bits. Each step increases the maximum bit length by at most $O(d\log(h+1))$ before any rejection. Thus testing at most $n$ codes uses polynomially many bit operations, with the integer part included in the input size. This bound describes the algorithm using elimination. The Lean definition is a specification using determinants.

## What the limit tells us

The limit is the **least permanent code**, because it is permanent and every permanent code bounds it. When $s\gt1$ it also determines actual positive indices, without a separate rationality test. With $q_i$ decoded from that code take

```math
 f_i=\left\lfloor\frac{q_i+1/2-c}{s}+\frac12\right\rfloor,\qquad m_k=f_{2k}.
```

By (1) the fraction before adding $1/2$ differs from the multiplier by at most $1/(2s)\lt1/2$. This recovers it uniquely. Two adjacent cells may share one endpoint, but $q_{2k+2}\ge q_{2k}+2$ guarantees $m_{k+1}\gt m_k$.

Put $z_i=\operatorname{sgn}(r)q_i$. Then $e_i=f_i r-z_i\in[0,1]$ and the actual floor is $z_i+\lfloor e_i\rfloor$. If any $e_t=1$, set $`Z=f_t r=z_t+1\in\mathbb Z\setminus\{0\}`$. Whenever $z_j-z_i=kZ$, the difference $e_j-e_i=(f_j-f_i-kf_t)r$ has magnitude at most one, so vanishes. The correction is therefore a function of $z_i\bmod |Z|$. An integer recurrence on $z_i$ gives finitely many residue states with deterministic successor, hence an eventually periodic correction. If no $e_t=1$ the correction is zero. In either case the sum is recurrent, as is its even subsequence. For instance, shifts of the sum lie in the sum of two finite-dimensional shift spaces, and taking every second term only uses even shifts followed by a linear restriction.

For $r=2$ the least permanent code $3$ gives $1,2,4,8,\ldots$. Its first two closed cells both pick the multiplier 1. The formula selects indices $1,2,8,32,\ldots$ and the actual values are $2,4,16,64,\ldots$.

## Why no finite plateau can suffice outside the central interval

For any $|r|\gt1$ and any $n$, one can keep the sign and all digits read so far and complete the digits to two Liouville slopes, one in $S$ and one outside it. Indeed, the open interval with the same sign and magnitudes strictly between $|r|$ and $U$ is nonempty, even for a dyadic input. Apply [Theorem 6](REDUCTION.md) on a smaller closed cell to a constant zero stream and a constant one stream. All computed $J_i$ through $i=n$ agree. By [Theorem 11](SIGNS.md), the same prefix can also be completed to every permissible pair of finite least orders at opposite signs. These statements are [formalized in Lean](SpecialNumbers/Continuation.lean).

[Lean theorem](SpecialNumbers/Selection.lean) · [Index recovery](SpecialNumbers/Recovery.lean) · [Exact program](scripts/codes.py) · [Two exact limits](GOLDEN.md) · [A second criterion](PROOF.md) · [Sources](SOURCES.md)
