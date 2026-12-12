# A digit criterion for recurrent subsequences of floor sequences

*Clark Kimberling's Problem 23, “Special Numbers” • Prize Problem Ledger 034*

Write $S$ for the set of real numbers $r$ for which $(\lfloor mr\rfloor)_{m\ge1}$ contains an infinite subsequence satisfying a homogeneous linear recurrence with constant coefficients. The indices must increase strictly. The recurrence is imposed only on the values. For $|r|\gt1$ these values are automatically distinct.

We give a **boundedness criterion on the binary digits of $r$**. Each input prefix gives a single integer. No order, recurrence coefficients or proposed subsequence are part of the input. The test works with negative slopes and at rational endpoints. We use real coefficients initially and prove equivalence with a monic integer recurrence.

The [least-code solution](SHORT.md) is a shorter way to answer the original question. The matrix test here also controls growth. The [structural results](STRUCTURE.md) give an exponentially sparse version, the size of the exceptional set, and an algebraic classification when the indices must also be recurrent.

## 1. The criterion

Let $c=1$ if $r\lt0$ and $c=0$ otherwise. The input at precision $n\ge0$ is $c$ and the integer $z_n=\lfloor 2^n|r|\rfloor$. For $0\le j\le n$ put $z_j=\lfloor z_n/2^{n-j}\rfloor$. Put $L_j=z_j/2^j$ and $U_j=(z_j+1)/2^j$.

**Allowed integers.** A positive integer $q$ is allowed at precision $n$ if some $`m\in\{1,\ldots,q\}`$ satisfies, for every $0\le j\le n$,

```math
 L_j\le1 \quad\text{or}\quad
 \big(q\le mU_j+c \quad\text{and}\quad mL_j+c\le q+1\big).                 \tag{1}
```

The dyadic intervals are nested, so checking just $j=n$ suffices. This is an integer calculation. When $z_n\gt2^n$ the lower and upper bounds on $m$ are

```math
 \max\left(1,\left\lceil\frac{(q-c)2^n}{z_n+1}\right\rceil\right),
 \qquad
 \min\left(q,\left\lfloor\frac{(q+1-c)2^n}{z_n}\right\rfloor\right).
```

**Finite test.** Given nonnegative integers $B,d$, try all blocks of $n+d$ allowed integers $q_0,\ldots,q_{n+d-1}$ with

```math
 1\le q_i\le B^{i+1},\qquad q_i<q_{i+1}\le Bq_i
```

whenever the indicated entries exist. For each such block form the integer matrix

```math
 H=(q_{i+j})_{0\le i<n,\ 0\le j\le d}.
```

The pair $(B,d)$ passes at $n$ when at least one block has $\det(H^{\mathsf T}H)=0$. The power bound simply records $q_0\le B$ and the subsequent ratio bound. When $n=0$ the Gram matrix is zero. When $n\gt0$ the case $d=0$ cannot pass.

**Score.** Take $C_n$ to be the minimum of $n$ and all $\max(B,d)$ for passing pairs with $B,d\lt n$. Thus $C_0=0$, and the fallback $n$ makes the computation finite even for an empty collection of passing pairs.

**Theorem 1.** The scores are nondecreasing and

```math
 \boxed{\quad r\in S\quad\Longleftrightarrow\quad \sup_{n\ge0} C_n < \infty. \quad}   \tag{2}
```

Equivalently, the scores eventually stop changing. A finite plateau by itself certifies no such conclusion. Everything in the computation of $C_n$ uses bounded loops on integers. Theorem 1, including the integer-coefficient version, is [formalized in Lean](SpecialNumbers/Coefficients.lean).

## 2. Proof

**Lemma 1 (finite levels).** The scores are nondecreasing. They are bounded if and only if a single pair $(B,d)$ passes at every level.

*Proof.* A nonzero vector in the kernel of $H^{\mathsf T}H$ lies in the kernel of $H$, by the sum of squares identity. On deleting final rows of $H$ the same vector still works. Truncating the block accordingly preserves all inequalities, including (1) at earlier precisions. A passing pair therefore passes at all smaller levels. If the cost of that pair is at least the earlier level, the fallback is already cheap enough. This proves monotonicity.

If $C_n\le k$ for all $n$, then at every $n\gt k$ some pair in $`\{0,\ldots,k\}^2`$ passes. A fixed pair occurs at arbitrarily large levels and hence at every level. The reverse implication follows directly from the definition. $\square$

**Lemma 2 (a common sequence and a common relation).** A pair passes at every level if and only if there is an infinite positive integer sequence $q$ obeying the stated bounds, each term allowed at every precision, with some nonzero $a\in\mathbb R^{d+1}$ satisfying

```math
 \sum_{j=0}^d a_j q_{i+j}=0\qquad(i\ge0).                             \tag{3}
```

*Proof.* For the forward implication put the passing blocks at level $n$ and join each to its prefix at the preceding level. Every level is finite and nonempty. Add a common root. Repeatedly choose a child with descendants at unbounded levels, which exists by finite branching. The resulting path gives a single sequence $q$. Each term occurs at arbitrarily high precision, and the masks are nested.

On this path let $V_n$ be the nullspace of the first $n$ rows of the width-$`(d+1)`$ strip. The $V_n$ decrease, are nonzero, and have finite dimension. After the last strict dimension drop they coincide. A nonzero vector there gives (3). Solving for the last nonzero coefficient yields a homogeneous recurrence of order at most $d$. The order cannot be zero since all entries are positive. This step allows the last few coordinates of a finite null vector to vanish. Conversely, the prefixes of any sequence satisfying the lemma pass using the same vector at every level. $\square$

**Lemma 3 (the limiting alphabet).** For $s=|r|\gt1$, a positive integer $q$ survives all the masks precisely when

```math
 q\le ms+c\le q+1\qquad\text{for some }1\le m\le q.                 \tag{4}
```

For $s\le1$ every positive integer survives.

*Proof.* If $s\gt1$, eventually $L_j\gt1$. Among the finitely many possible multipliers a single $m$ works to arbitrarily high precision. Letting $L_j,U_j$ converge to $s$ gives (4). Conversely $L_j\le s\le U_j$ proves (1). For $s\le1$ use the first alternative. $\square$

**Completion of Theorem 1.** If $0\lt r\le1$, the indices $\lceil j/r\rceil$, $j\ge1$, give the values $j$. If $-1\le r\lt0$, the indices $\lfloor j/|r|\rfloor$ give $-j$. In both cases the indices increase strictly. For $r=0$ take the zero sequence. For all these slopes the allowed block $q_i=i+1$ satisfies an order-two recurrence and has ratios at most two, so both sides of (2) hold.

Suppose $s\gt1$. The map $m\mapsto |\lfloor mr\rfloor|$ on nonnegative integers is strictly increasing, since consecutive arguments differ by more than one in absolute value. Its value at $m$ is at least $m$. If $r\in S$, take the magnitudes $q_i$ of the recurrent subsequence. They satisfy (4) and remain recurrent, because all values have the same sign. Write the recurrence as

```math
 q_{i+d}=\sum_{j<d} b_j q_{i+j}.
```

By monotonicity $q_{i+d}\le (\sum_{j\lt d}|b_j|)q_{i+d-1}$. Choose one integer $B$ large enough for this bound, the finitely many earlier ratios and the first term. Lemmas 1 and 2 give bounded scores.

Conversely, bounded scores give an infinite sequence from Lemmas 1 and 2, and Lemma 3 gives (4) term by term. If any positive multiple $mr$ is an integer $p$, then the indices $m,2m,3m,\ldots$ give $p,2p,3p,\ldots$, already a recurrent subsequence. Otherwise neither endpoint of (4) can be attained. For $r\gt0$ the floor is then $q$ and for $r\lt0$ it is $-q$. Strict increase of the magnitudes forces the chosen multipliers to increase. This completes both implications. $\square$

## 3. The coefficient field

**Lemma 4.** An integer sequence satisfying a real constant-coefficient recurrence satisfies a monic integer recurrence, possibly of a different order in this argument. [The order can in fact be preserved](LAYERS.md).

*Proof.* Let the given recurrence have order $d$ and put $v_i=(u_i,\ldots,u_{i+d-1})\in\mathbb Z^d$. The subgroups generated by $v_0,\ldots,v_{n-1}$ form an ascending chain that stabilizes, since $\mathbb Z^d$ is Noetherian. Thus $v_n=\sum_{i\lt n}c_i v_i$ for some integers $c_i$. Both the sequence shifted by $n$ and the combination of earlier shifts satisfy the original recurrence. Their first $d$ values agree, so all values agree. This gives the asserted recurrence. The identically zero sequence satisfies $u_{i+1}=u_i$. $\square$

Complex coefficients give the same class by taking real parts. If a convention requires a nonzero coefficient on the oldest term, discard a finite prefix and drop the initial zero coefficients. An eventually zero sequence can use its zero tail. In particular, allowing a recurrence to start after finitely many terms also gives the same set $S$.

## 4. Computing the finite test efficiently for a fixed bound

**Proposition 2.** For fixed $k$, the predicate $C_n\le k$ is decidable in time polynomial in $n$ and the bit length of $z_n$. The dependence on $k$ can be very large.

*Proof.* The case $n\le k$ is immediate. Otherwise increase $B$ to $k$ and try only $1\le d\le k$. A singular strip gives a rational null vector by elimination. If its last nonzero entry has index $t\lt d$, retain only the first $n+t$ entries of the word and reduce the width to $t+1$. They obey a monic rational recurrence of order $t$ for $n$ steps.

Take the least possible positive order $t$ among these witnesses. Extend the finite word indefinitely using that recurrence, without imposing any further digit tests. Its leading $t\times t$ Hankel matrix must be invertible. Otherwise a nonzero relation of smaller order holds for the first $t$ rows. The discrepancy sequence of that relation is a linear combination of shifts of the extension, so it too satisfies the order-$`t`$ recurrence. Its first $`t`$ zeros force it to vanish identically, contradicting minimality after truncation.

It suffices to enumerate admissible seeds of length $2t$, solve each invertible leading system for its rational coefficients, and continue exactly to $n+t$ terms. Reject on a noninteger, a failed bound, or a disallowed term. The seed count and the coefficient heights depend only on $k$. Each accepted entry has $O_k(n+1)$ bits. The loop has $O(n)$ steps per seed and uses the integer interval test following (1). Conversely any accepted extension gives a singular strip. The same argument works if each step also requires $q_{i+1}\ge2q_i$. $\square$

The Lean proof gives [a short invertible seed](SpecialNumbers/Minimal.lean) and proves that [the finite seed test computes the same capped score](SpecialNumbers/Seeds.lean), using [Cramer's rule](SpecialNumbers/Cramer.lean). Running-time estimates here and in the other notes are ordinary mathematical arguments.

### A uniform polynomial-time statistic

There is also a single statistic with a polynomial bound even when the input does not come with a budget. Set

```math
 K(n)=\max\{0\le k\le n : k^{k(2k+1)}\le(n+1)^2\},\qquad
 D_n=\min\{C_n,K(n)+1\},
```

where $0^0=1$. Both $K(n)$ and $D_n$ are nondecreasing, and $K(n)$ tends to infinity. Thus

```math
 r\in S\quad\Longleftrightarrow\quad D_n\text{ is eventually constant}.
```

Indeed, an unbounded nondecreasing score eventually exceeds any bound, as does its cap. This version is [machine checked with a strictly positive order and only one prefix as input](SpecialNumbers/Prefix.lean).

To see the time bound, test only budgets $k\le K(n)$ with $k\lt n$. For order $t\le k$ there are at most $k^{1+2+\cdots+2t}=k^{t(2t+1)}\le(n+1)^2$ possible seeds, even before the digit and ratio restrictions. One can enumerate the full boxes and discard invalid seeds. The same bound up to the factor $2t+1$ holds for all nodes visited by the prefix-restricted enumeration. The input is the sign, $n$ fractional positions and the integer part, including any leading zeros needed to specify the precision.

Each valid seed has entries of at most $O(t\log(k+1))$ bits. Gaussian elimination over reduced fractions has polynomial bit complexity here. In detail, at each pivot stage the unprocessed entries are ratios of minors of the original augmented matrix by the Schur complement formula. The solved rows are obtained by Cramer's rule on the pivot columns, including the effects of row interchanges. A minor of size $j$ is bounded in absolute value by $j! k^{2tj}$. The common denominator of the resulting coefficients can be taken to divide the absolute leading determinant. An accepted term before the end of the check has $O((n+t)\log(k+1))$ bits, so computing and rejecting an invalid next term also takes polynomial time. This proves the uniform bound and applies unchanged to the doubling variant. The code uses exact integer arithmetic and reduced fractions.

In particular, one can read the answer as a property of **one binary stream** computed from the digits alone. Output a one at step $n\ge1$ precisely when $D_n\gt D_{n-1}$. The characterization is that this stream has only finitely many ones. [Theorem 5](STRUCTURE.md) shows why a final finite stopping test on arbitrary inputs would be too much to expect.

[Fast implementation](scripts/criterion.py) · [Direct determinant implementation](scripts/reference.py) · [Structural consequences](STRUCTURE.md) · [Sources](SOURCES.md)
