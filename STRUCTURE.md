# Which slopes occur?

This note builds on [Theorem 1 and Proposition 2](PROOF.md). Theorems 3 and 5 have both the ordinary proofs below and machine-checked proofs in Lean. The methods differ. Theorem 4 and the explicit computation in Section 4 use ordinary arguments. None of these results is needed for the [short solution](SHORT.md).

Write $S$ for the set in Problem 23. A positive answer for a particular $r$ means that the values along some infinite subsequence satisfy a homogeneous linear recurrence with constant coefficients. The next result explains why requiring the indices to be recurrent would give a different problem.

## 1. When both the indices and values are recurrent

**Theorem 3.** A real number $r$ is algebraic if and only if there are increasing positive integers $m_j$ such that both $m_j$ and $\lfloor m_jr\rfloor$ are linearly recurrent. The two sequences can then be chosen to satisfy a common monic integer recurrence of order at most $[\mathbb Q(r):\mathbb Q]+1$. In particular, every real algebraic number lies in $S$.

*Proof of necessity.* Put $u_j=\lfloor m_jr\rfloor$ and let $F,G$ be the ordinary generating functions of $m_j,u_j$ respectively, starting at $j=0$. By Lemma 4 both are in $\mathbb Q(z)$, as follows directly by multiplying each series by its reversed characteristic polynomial. The series $rF-G$ has coefficients in $[0,1)$, so it is analytic in the open unit disk.

If $F$ has a pole $\rho$ in this disk, the coefficient of its highest polar term is nonzero and algebraic. At the same order the Laurent coefficient of $G$ is $r$ times that coefficient. The coefficient of $G$ is algebraic too, since $\rho$ is algebraic and the functions are rational over $\mathbb Q$. Hence $r$ is algebraic. Cancellation is valid throughout the disk by uniqueness of analytic continuation, or by clearing denominators in the power series identity.

If $F$ has no such pole, neither does $G$. For $0\lt t\lt1$,

```math
 F(t)\ge (1-t)^{-2},\qquad 0\le rF(t)-G(t)\le (1-t)^{-1},
```

since $m_j\ge j+1$. Consequently $G(t)/F(t)\to r$ as $t\to1^-$. A finite limit at 1 of a rational function over $\mathbb Q$ is rational.

*Proof of sufficiency.* Rational slopes use indices that are multiples of the denominator. For irrational algebraic $r$, choose $D\in\mathbb Z_{\gt0}$ making $\theta=Dr$ an algebraic integer, for example the absolute leading coefficient of an integer polynomial of least degree for $r$. Put $K=\mathbb Q(\theta)$, with the given real embedding numbered 1 and the other embeddings numbered $2,\ldots,e$. Write $x_i$ for the image of $x$ under embedding $i$.

We first exhibit $\beta\in\mathbb Z[\theta]$ with $\beta_1\gt1$ and $|\beta_i|\lt1$ for $i\gt1$. The polynomial

```math
 P(X)=\prod_{i=2}^e\frac{X-\theta_i}{\theta_1-\theta_i}
```

has real coefficients and takes the values $1,0,\ldots,0$ at the conjugates. There are arbitrarily large positive integers $M$ for which every coefficient of $MP$ is as close to an integer as desired. Indeed, put the vectors of fractional parts of all positive integer multiples of the coefficient vector into finitely many boxes of side at most $\varepsilon$. One box contains infinitely many vectors counted with multiplicity. Subtract two with indices arbitrarily far apart. Choose $\varepsilon$ so that $\varepsilon\sum_{j\lt e}|\theta_i|^j\lt1/2$ for every $i$. Rounding $MP$ coefficientwise to $Q\in\mathbb Z[X]$ now gives $\beta=Q(\theta)$ as required.

Let $\operatorname{Tr}$ denote the field trace to $\mathbb Q$. Form the integer sequences

```math
 m_j=D\operatorname{Tr}(\beta^j)+1,\qquad
 u_j=\operatorname{Tr}(\theta\beta^j)+\lfloor r\rfloor .
```

For clarity, multiplication by any member of $\mathbb Z[\theta]$ on the power basis is an integer matrix. After extension of scalars, evaluation at the distinct conjugates diagonalizes these multiplication maps. This proves integrality of the traces and shows that both sequences satisfy the monic integer recurrence with polynomial $(X-1)\prod_{i=1}^e(X-\beta_i)$. We have $m_j=D\beta_1^j+1+o(1)$, so the indices eventually increase strictly and are positive. Also

```math
 m_j r-u_j=\{r\}+\sum_{i=2}^e(Dr-\theta_i)\beta_i^j\longrightarrow\{r\}\in(0,1).
```

After discarding a finite prefix these are precisely the required floor values. The added constants place the limiting error strictly inside the floor cell, so no control of its sign of approach is necessary. $\square$

**Formal proof.** The Lean development proves [necessity](SpecialNumbers/Rigidity.lean) by polynomial filters and bounded differences and [sufficiency with the degree bound](SpecialNumbers/Algebraic.lean) by units and traces. See [the equivalence](SpecialNumbers/Synchronized.lean) and [the sharp common-order formula](ORDERS.md).

**Example.** For $r=\sqrt[3]{2}$ use $\beta=1+r+r^2=1/(r-1)$. Let $T_0,T_1,T_2=3,3,15$ and $T_{j+3}=3T_{j+2}+3T_{j+1}+T_j$. These are the traces of $\beta^j$, since $\beta^3-3\beta^2-3\beta-1=0$. For $j\ge6$,

```math
 \left\lfloor (T_j+1)\sqrt[3]{2}\right\rfloor=T_j+T_{j-1}+1 .
```

Indeed the other two conjugates have modulus $\beta^{-1/2}\lt3^{-1/2}$. The absolute error in the limit formula is at most $(16/3)3^{-j/2}\le16/81$, using $5/4\lt r\lt4/3$. The first two pairs of indices and values are $(3244,4087)$ and $(12478,15721)$.

## 2. A sparse digit criterion

Let $C_n^{\times}$ denote the score of Theorem 1 with the additional condition $q_{i+1}\ge2q_i$ whenever both entries are present.

**Theorem 4.** The boundedness of $C_n^{\times}$ also characterizes $S$. More quantitatively, fix a positive integer $k$, a sign, and $1\lt a\lt b\lt\infty$. Among the length-$`n`$ dyadic cells of magnitudes in $[a,b]$, at most

```math
 O_{a,b,k}\big(2^{(1-\delta)n}\big)
```

can have $C_n^{\times}\le k$, for an explicit $\delta=\delta(a,b,k)\gt0$. Each fixed-$`k`$ test is polynomial time by Proposition 2.

### Why a doubling witness exists

The new condition implies the old one. For $|r|\le1$ the masks allow $q_i=2^i$. For rational $r$ with $|r|\gt1$, use magnitudes $|p|2^i$ where $r=p/h$, $h\gt0$, and indices $h2^i$.

Suppose $r\in S$ is irrational and $s=|r|\gt1$. Write $u_i$ for the increasing magnitudes of a recurrent subsequence. They satisfy a monic integer recurrence by Lemma 4. We give details of the growth step because an unqualified assumption of a unique dominant root would be unwarranted.

Partial fractions of the rational generating function give, after a finite prefix,

```math
 u_i=\sum_{\lambda}P_\lambda(i)\lambda^i .
```

The nonzero $\lambda$ are distinct algebraic integers. Their reciprocals are the poles after cancellation, so the set of these roots contains every algebraic conjugate of each of its members. Let $\rho=\max |\lambda|$. Positive unbounded growth rules out $\rho\lt1$. If $\rho=1$, all these roots are roots of unity. Indeed the monic polynomials whose roots are the $m$-th powers of the conjugates of any one root have integer coefficients by symmetry, uniformly bounded in $m$. They form a finite set, so two powers of the given nonzero root agree.

In that case each residue class modulo a common period eventually gives a nonconstant polynomial in its running index. The polynomial has rational coefficients by interpolation at integers. Put $t=1/s$ and $c=1$ for $r\lt0$, $c=0$ otherwise. By [Weyl's theorem](SOURCES.md), $(u_i-c)t$ on this progression is equidistributed modulo one, since its leading coefficient is irrational. But (4) requires $[(u_i-c)t,(u_i+1-c)t]$ to contain an integer. The open interval of fractional parts $(0,1-t)$ is forbidden, a contradiction.

Thus $\rho\gt1$. Let $h$ be the largest degree at modulus $\rho$. For large $i$ there are constants $A,D\gt0$ with

```math
 A i^h\rho^i\le u_i\le D i^h\rho^i .
```

For the lower bound take the $v$ roots of modulus $\rho$ and degree $h$. The vector of $v$ consecutive values starting at $i$, divided by $i^h\rho^i$, equals their fixed invertible Vandermonde matrix times the vector of leading coefficients multiplied by $(\lambda/\rho)^i$, up to $o(1)$. Its norm is bounded below. Monotonicity then gives a lower bound on the *last* of the $v$ values. Shifting back by $v-1$ gives the displayed estimate after adjusting $A$. The upper bound follows directly from the expansion.

Choose $L$ with $A\rho^L\ge2D$. A sufficiently late subsequence of step $L$ doubles at every step. Substituting $i=i_0+Lj$ in the expansion shows it is still recurrent. Its ratios are bounded above by the argument of Theorem 1. Its prefixes give the required uniform bound for $C_n^{\times}$.

### Counting the surviving prefixes

Take $k\ge2$, since smaller budgets cannot work for large $n$. Enlarge $[a,b]$ slightly to $[a_0,b_0]\subset(1,\infty)$ and put

```math
 \eta=1-1/a_0,\qquad D=4b_0^2+k+2 .
```

Choose a positive integer $\ell$ with $2^\ell\ge16kD/\eta$. The exponent saving will be $\delta=1-\log_2(2^\ell-1)/\ell$.

Fix $n\gt k$ large enough that $L_n\gt1$ throughout the enlarged interval. Proposition 2 leaves at most $\sum_{d=1}^k k^{d(2d+1)}$ candidate seeds. Each determines the entire block to test, independently of the digits. Fix one block that satisfies the growth bounds. In a dyadic parent interval $I\subset[a_0,b_0]$ of length $l\le1$ with $l\ge2^{\ell-n}$, choose the first term $q$ at least $D/l$. This term exists because $q_{n-1}\ge2^{n-1}$. Also $q_0\le k\lt D/l$, so $q\le kD/l$.

Write $p=q-c$ and consider the reciprocal interval $T=1/I$ in the variable $t=1/s$. Its length is at least $l/b_0^2$, so $pT$ has length at least $(D-1)/b_0^2\gt4$. Inside $T$ take a subinterval on which

```math
 j+\eta/4\le pt\le j+\eta/2
```

for a fixed integer $j$. The interval $[pt,(p+1)t]$ stays at distance at least $\eta/4$ from all integers, since $t\le1-\eta$. But (1) at level $n$ requires its distance from an integer to be at most $mt2^{-n}\le q2^{-n}\le\eta/16$. The selected subinterval therefore excludes the entire block.

In the $s$ coordinate this excluded interval has length at least $\eta/(4p)\ge\eta l/(4kD)$, so it contains a whole dyadic descendant $\ell$ levels down. At most $2^\ell-1$ descendants can survive each such step. Begin with a fixed finite cover of $[a,b]$ by dyadic cells inside $[a_0,b_0]$, and iterate to depth $n$, allowing a final incomplete group of levels. The resulting bound per seed is $O_{a,b,k}(2^{(1-\delta)n})$. The number of seeds is independent of $n$, proving Theorem 4. $\square$

## 3. Size and topological complexity

**Theorem 5.** In every open interval contained in $|r|\gt1$, the special numbers form a dense, meagre, Lebesgue-null set of Hausdorff dimension one. Even the slopes admitting a geometric subsequence have full dimension there. The class $S$ is $F_\sigma$-complete under continuous reductions from Cantor space on any such interval.

*Proof.* Theorem 4 covers each fixed doubling budget by exponentially sparse dyadic cells on every compact subinterval. In particular it has measure zero, as does the countable union. The countable covering needed here can be made of closed sets. For fixed $B,d$, require at every level a block as in Theorem 1 but with (4) in place of the digit mask, allowing also $|r|\le1$. Each finite level is a finite union of closed sets, since each multiplier is bounded by its symbol and the two signs are separated outside $[-1,1]$. Intersect over levels, then take the union over $B,d$. Lemmas 1-3 show that the union is exactly $S$. Thus $S$ is $F_\sigma$, and its closed pieces have empty interior outside $[-1,1]$ by nullity there. The rational slopes give density.

For the dimension lower bound, pass to a compact reciprocal interval $J\subset(0,1)$ of positive length inside the given range, with $\min J=A\gt0$. The transformation $t\mapsto\pm1/t$ is bi-Lipschitz there. For any sufficiently large base $b$, fix a finite base-$`b`$ prefix whose closed cylinder lies inside $J$. Put $M=\lfloor Ab/2\rfloor$. For positive slopes let all subsequent digits range freely over $b-M,\ldots,b-1$. At an irrational point of this set, for every sufficiently large $j$,

```math
 1-t < \{b^j t\} <1 .
```

Then $m_j=\lceil b^jt\rceil$ gives $\lfloor m_j/t\rfloor=b^j$. For negative slopes use digits $0,\ldots,M-1$ instead. Now $`0\lt\{b^jt\}\lt t`$ and $m_j=\lfloor b^jt\rfloor$ gives $\lfloor -m_j/t\rfloor=-b^j$. These indices are positive and strictly increasing after a finite prefix.

Each digit set has dimension $\log M/\log b$. Indeed, after $h$ free digits there are $M^h$ cylinders of length a fixed constant times $b^{-h}$. Equal mass on the branches gives each mass $M^{-h}$. An interval of that length meets at most three such cylinders, giving the matching lower bound by summing the mass estimates over any cover. Deleting the countable rational points does not change this positive dimension. Let $b$ tend to infinity.

Finally, let $E_j$ be increasing closed pieces covering $S$ outside $[-1,1]$, obtained by taking finite unions of the preceding closed sets and working relative to the given interval. Choose a compact interval inside it with rational center. At depth $j$, choose two compact subintervals with nonempty interiors and rational centers, each of length at most half the parent length. The zero child retains the parent center. The one child avoids $E_j$, possible by nowhere density. Nested intersections define a continuous map from binary streams. An eventually zero stream maps to a rational center. A stream with infinitely many ones maps outside every $E_j$.

For completeness, the set of eventually zero streams is $F_\sigma$-complete. For any increasing closed cover $F_j$ of a given $F_\sigma$ subset of Cantor space, record at step $n$ the least $j\le n$ for which the length-$`n`$ cylinder meets $F_j$, or $n+1$ if none exists. The recorded integers are nondecreasing. They stabilize exactly on the given set. Output a one whenever the record changes. This continuous reduction followed by the interval construction proves the assertion. $\square$

**Formal proof.** See [closed sets](SpecialNumbers/Closed.lean), [nullity and category](SpecialNumbers/Size.lean), [local Hausdorff dimension](SpecialNumbers/Dimension.lean) and [continuous reductions](SpecialNumbers/Completeness.lean). Lean proves nullity by making gaps in the sets for each individual increasing word. It does not use the doubling argument.

## 4. A computable nonspecial Liouville number

Here is one explicit construction showing how a slope can fail every order. [The accompanying program](scripts/nonmember.py) uses rational arithmetic. Start with $I=[1/2,3/4]$ in the reciprocal variable $t$. Enumerate all positive orders $d$, initial positive integer $d$-tuples and integer coefficient $d$-tuples in increasing order of their maximum height (including $d$ and absolute coefficient values), then by order and lexicographically. Omit initial tuples failing to double.

For each entry generate its sequence until a doubling step fails or a term $q\ge4/|I|$ is reached, testing the doubling condition on the step that reaches the threshold too. A failure discards the entry. Otherwise write $I=[u,v]$, let $h=\lceil qu\rceil$, and at the $j$-th successful cut, starting at $j=1$, replace $I$ by the closed interval of center and radius

```math
 \frac{8h+1}{8q},\qquad (8q)^{-(j+2)}.
```

Indeed $[h,h+1]\subset qI$ and the new interval satisfies $h\lt qt\lt(q+1)t\lt h+1$ throughout. Thus this $q$ cannot occur at slope $1/t$. Every entry is processed in finite time. Infinitely many succeed, for example the sequences $a2^i$ for all positive integers $a$. The shrinking intervals determine a computable real $t$. If $1/t$ were special, the doubling argument and Lemma 4 would supply an integer recurrence among the enumerated entries whose term was excluded. Hence $1/t$ is nonspecial.

The limit is irrational because rational numbers are special. The reciprocal approximants $8q/(8h+1)$ have error at most $4(8q)^{-(j+2)}$ by the derivative bound on $[1/2,3/4]$. Their reduced denominators are at most $8q$ and unbounded. This proves the Liouville assertion. The first digits of the slope are

```math
 1.96923250277519470378702937231735535188923914151475\ldots .
```

[Main proof](PROOF.md) · [Sources](SOURCES.md) · [Reproduction](README.md)
