# What even a fast digit algorithm cannot decide

[Theorem 1](PROOF.md) recognizes the set $S$ by eventual constancy of an integer statistic. The following converse shows that this logical form is sharp. It strengthens the continuous reductions in [Theorem 5](STRUCTURE.md) by controlling running time, all output digits, and the Diophantine type of every output.

**Theorem 6.** Fix a sign and a closed dyadic cell of magnitudes $I_0=[z/2^l,(z+1)/2^l]$ with $z\gt2^l$. Fix **any** integer $b\gt(z+1)/2^l$. There is an explicit map from infinite binary streams $w$ to slopes $r$ of that sign with $|r|\in I_0$, such that

* every output is a Liouville number,
* if $w$ has only finitely many ones, the floor sequence has a geometric subsequence of ratio **exactly** $b$,
* if $w$ has infinitely many ones, there is no homogeneous linearly recurrent subsequence of any order.

The first $N$ input bits suffice to compute the first $l+N$ fractional bits of the magnitude in time polynomial in $N$ for fixed $I_0$ and $b$. The [implementation](scripts/reduction.py) uses integer and rational arithmetic. The effective version is proved below. A different [Lean proof](SpecialNumbers/Completeness.lean) verifies the full continuous reduction, including the fixed ratio and Liouville conditions. Its [Cantor set argument](SpecialNumbers/Liouville.lean) uses density of the open approximation tests on a set having dense rational points and no isolated points.

## 1. A choice inside any current cell

Fix the sign. Let $I$ be any closed dyadic subcell at depth $n$. In the **signed** reciprocal coordinate $t=1/r$ it corresponds to $[u,v]$, strictly inside either $(-1,0)$ or $(0,1)$. Put $c_0=\min(|u|,|v|)$. We have $c_0\gt1/b$. Take the least integer $\ell\ge2$ such that

```math
 \frac{b^{\ell-1}}{b^\ell-1}<c_0,\qquad B=b^\ell .
```

Such an integer exists since the quotient decreases to $1/b$. Choose the least integer $P\ge0$ with $2^P(v-u)\ge4$. Define

```math
 d=2^P,\quad a=\lceil d u\rceil+2,\quad X=\sum_{j=1}^{\infty} B^{-j!},\quad
 t_*=\frac{a-X}{d},\qquad r_*=\frac{1}{t_*}.
```

Call $r_*$ the anchor of $I$. We have $u\lt(a-1)/d\lt a/d\lt v$, and $0\lt X\lt1$, so the anchor is in the strict interior. Write $b^k X=V_k+Y_k$ with integer $V_k$ from the positions $\ell j!\le k$. The remaining ones are at least $\ell$ positions apart. Consequently

```math
 0<Y_k\le b^{-1}\sum_{m\ge0}b^{-\ell m}=\frac{b^{\ell-1}}{b^\ell-1}<|t_*|,
 \qquad (a b^k - V_k)r_* = d b^k + Y_k r_*.
```

The right side is positive. Taking the absolute value of the integer index on the left gives $m_k=|a b^k-V_k|$. For positive $`r_*`$ its floor value is $`d b^k`$ and for negative $`r_*`$ the value is $-d b^k$, since $|Y_k r_*|\lt1$. Strict increase of the magnitudes forces strict increase of $m_k$. The same argument for arbitrary small tails is formalized in [Geometric.lean](SpecialNumbers/Geometric.lean). The spacing is what keeps the ratio at $b$, even between successive base-$`B`$ positions.

The digit positions of $X$ have unbounded gaps and infinitely many ones, so $X$ and $r_*$ are irrational. Truncating after base-$`B`$ position $j!$ gives $X_j$ with error below $2 B^{-(j+1)!}$. The approximant $r_j=d/(a-X_j)$ has denominator at most $d B^{j!}$, because $|(a-X_j)/d|\lt1$. Its error is at most $2 c_0^{-2} d^{-1} B^{-(j+1)!}$. This proves the Liouville assertion for the anchor.

**Exact digit cost.** On the initial cell $c_0$ is uniformly separated from $1/b$, so $\ell$ has a fixed upper bound. Inversion there changes lengths by factors bounded above and below, hence $P=n+O(1)$. The denominator $D_j=a B^{j!}-B^{j!}X_j$ before reduction has absolute value greater than one, since $|a|\ge2$ by the margins in its definition. It is congruent to $-1$ modulo $B$. If $B$ is even, $D_j$ is odd. If $B$ is odd, take $j$ of parity opposite to $a$, so $D_j\equiv a-j\pmod 2$ is again odd. In these cases $D_j$ is coprime to the numerator $d B^{j!}$. Thus $|r_j|$ is off every dyadic grid and its distance to the grid at depth $L$ is at least $2^{-L}/(d B^{j!})$.

Compute the interval given by $X_j$ and $X_j+2 B^{-(j+1)!}$. Both are between zero and one. The corresponding magnitudes have the same first $L$ bits whenever $D_j$ is odd and

```math
 (\log_2 B)\big((j+1)!-j!\big)> L+\log_2(2 c_0^{-2}).
```

For example, take the first $j$ with $j!\gt L+C$ for a sufficiently large fixed $C$ and increase it by one if needed for parity. Before this increase $j!=O((L+1)^2)$ and $j=O(L+1)$. Thus even the final $(j+1)!$ is $O((L+1)^4)$. The program tests successive enclosures and stops as soon as its two endpoint floors agree. This costs polynomial time in $L+n$.

## 2. A finite operation to exclude one recurrence

List every strictly increasing tuple of positive integers of even length $2d\gt0$. Order them first by their last term $h\ge2$, then by $d$, then lexicographically. There are exactly $2^{h-2}$ tuples with last term $h$, since one chooses an odd-sized subset of $`\{1,\ldots,h-1\}`$. Entry $j$, starting with 1, therefore has $h=2+\lfloor\log_2 j\rfloor$. The iterator uses combinations directly.

**Hankel jumps.** For a recurrent positive integer word $q$, take its least order $d$ over the reals. Put

```math
 H(k)=(q_{k+i+j})_{0\le i,j<d},\qquad G=H(0).
```

As in [Proposition 2](PROOF.md), $G$ is invertible. Then for all nonnegative $k,l$,

```math
 H(k+l)=H(k)G^{-1}H(l).
```

Indeed, with $v(i)=(q_i,\ldots,q_{i+d-1})^{\mathsf T}$ the identity $v(k+i)=H(k)G^{-1}v(i)$ holds for $0\le i\lt d$ by the columns of $G$. Both sides satisfy the same recurrence in $i$, so it holds for every $i$. Apply this to each column of $H(l)$. The existence of this order, the identity, and its iteration are [formally verified](SpecialNumbers/Jumps.lean). No lower bound on the exponential growth rate is needed.

Use the **unsigned** reciprocal variable $s=1/|r|$ for this operation. Suppose $I$ gives $s\in[L,U]\subset(0,1)$ and put $\eta=1-U$. Let $c=1$ for negative slopes and $0$ for positive ones. Set $T_0=1+4/(U-L)$.

The tuple determines $G,H(1)$. If $G$ is singular, skip the tuple. Otherwise start with $A=H(1)$ at offset $i=1$. At each step skip the tuple if any entry is nonintegral or nonpositive. If there is an entry $q\ge T_0$, use the first one in row-major order. If there is none and $i\ge T_0$, skip the tuple. Otherwise replace $A$ by $A G^{-1} A$ and double $i$. Skipping just refines $I$ to its left half. A genuine increasing witness at its minimal order cannot be skipped, because the matrices are $H(i)$ and $q_i\ge i+1$. Extra exclusions from spurious tuples are harmless.

When a large entry $q$ is found, put $p=q-c$ and $J=\lceil p L\rceil$. Because $p(U-L)\ge4$, the interval

```math
 T=\left[\frac{J+\eta/4}{p},\frac{J+\eta/2}{p}\right]
```

lies strictly inside $[L,U]$. On $T$ one has $J\lt ps\lt(p+1)s\lt J+1$. Thus the necessary closed window of [Lemma 3](PROOF.md) fails for $q$ everywhere on this interval. Invert $T$ to magnitudes and take the leftmost closed dyadic subcell at the first depth $M\gt n$ for which one fits. Every continuation in that cell excludes this entry.

At depth $n$, $T_0=O(2^n)$ with constants depending on $I_0$. The search takes $O(n+1)$ matrix jumps. Before each jump all entries of $A$ are positive integers below $T_0$. The entries of $G^{-1}$ have common denominator $|\det G|$ and numerators of magnitude at most $(d-1)!h^{d-1}$. Thus even the last matrix has polynomial bit length. In particular the large integer $q$, if produced, is at most $\max(h,d^2(d-1)!h^{d-1}T_0^2)$. This bound applies to invalid seeds too. Rational Gaussian elimination and multiplication take polynomial time by the minor bounds used in Proposition 2. The length after inversion is at least $|T|=\eta/(4p)$, with $\eta$ bounded below. Any interval of length at least twice a mesh size contains a whole mesh cell. Therefore $M\le 2n+O(h\log(h+1)+1)$.

## 3. The stream map

Start with $I_0$ and its anchor.

1. On a zero, extend the current prefix by one bit of the current anchor. Keep the same anchor.
2. On the $j$-th one, process the $j$-th recurrence entry as in Section 2, obtaining a subcell at depth $M$. Append zeros until the depth is $(j+2)M$. Choose the anchor of this new cell.

Each step releases at least one bit. The intersection of the nested cells is a singleton. If ones stop, its slope equals the last anchor.

If ones continue forever, a special limit would have a recurrent subsequence with strictly increasing positive integer magnitudes. For its minimal order $d$, the first $2d$ terms occur as a tuple on the list. The matrix identity forces a term of that very sequence to be excluded, a contradiction. Hence the limit is nonspecial. This argument does not use Theorem 4. In particular it is irrational, as all rationals are special. At the $j$-th one the distance of the magnitude to the lower endpoint of the depth-$`M`$ cell is at most $2^{-(j+2)M}$. Its denominator is at most $2^M$. These approximations have unbounded reduced denominators and unbounded exponents, giving a Liouville number in this case too. Irrationality in both cases ensures that the emitted prefixes are the canonical digits of the limit.

To obtain $N$ new bits, stop as soon as that many have been emitted. We process at most $N$ steps, the iterator advances at most $N$ entries, and no large Cartesian product needs to be stored. Until the last step $n\lt l+N$ and $j\le N$. On the last step even the full padding takes at most $O((N+1)^2)$ bits. Together with the two cost estimates above this proves Theorem 6. $\square$

## 4. Consequences for classification

The map is continuous, with no lookahead, and works inside any prescribed open interval in $|r|\gt1$ by choosing an initial cell there. For any finite input prefix there are continuations with finitely and infinitely many ones. In particular there is no halting test using finitely many requested digits, even with the promise that the slope is Liouville and its digits are computable in polynomial time. For this last assertion the two streams may be taken eventually constant.

This proves simultaneous $F_\sigma$-hardness of $S$ and the fixed-ratio class $G_b$ on any open interval in $1\lt|r|\lt b$, even restricted to Liouville slopes. For $G_b$ the upper bound follows by taking the union over $d\ge1$ of the closed window conditions at $q_i=db^i$. Irrational slopes have no spurious endpoints and rational slopes always admit the ratio $b$. See [the fixed-ratio equivalence](SpecialNumbers/RatioWindows.lean).

There is also a precise index-set formulation. Use programs with a polynomial clock to generate the binary digits, with the precision supplied in unary. On the promise of canonical digits of a Liouville slope in the given cell, membership in either $S$ or $G_b$ is $\Sigma^0_2$-complete. By Theorem 1 the test is an existential integer bound followed by a universal precision test with a decidable matrix. For $G_b$ use an existential starting magnitude and the prefix windows at all levels for all its powers-of-$`b`$ multiples. For hardness, start with any property $`\exists a\,\forall k\,R(e,a,k)`$ with a decidable predicate $R$. At stage $n$ retain the least $a\le n$ for which no computation with $k\le n$ has returned false within $n$ steps, defaulting to $n+1$. The record is nondecreasing. It stabilizes exactly if a true witness exists. Emit one on each change. This uses polynomial time per finite prefix by bounded simulation, even if $R$ has no polynomial time bound. Composing with Theorem 6 gives the required uniform reduction, always within the promise.

[Proof of the digit criterion](PROOF.md) · [Structure](STRUCTURE.md) · [Source code](scripts/reduction.py) · [Matrix jumps](scripts/jumps.py) · [Tests](tests/test_reduction.py)
