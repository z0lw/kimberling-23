# The least orders at opposite signs

The property in Problem 23 is symmetric in the sign of $r$. Its **least order** need not be. We determine exactly what can happen. The proof uses the [interval construction of Theorem 10](LAYERS.md) and is [verified in Lean](SpecialNumbers/SignPairs.lean).

**Theorem 11.** For every real $r$, we have $r\in S$ if and only if $-r\in S$. In the region $|r|\gt1$ write $\nu(r)$ for the least order of the floor values and use $\infty$ if no order works. For positive integers $k,l$, put
```math
 E_{k,l}=\{r:|r|>1,\ \nu(r)=k,\ \nu(-r)=l\}.
```

* If $|k-l|\gt1$, then $E_{k,l}$ is empty.
* If $|k-l|\le1$, then $E_{k,l}$ has Hausdorff dimension one in **every** nonempty open interval contained in $|r|\gt1$.

The only other pair is $(\infty,\infty)$, attained almost everywhere in this region. In particular, all three finite possibilities $(k,k-1),(k,k),(k,k+1)$ occur locally for every $k\ge2$. This concerns the least order over **all** subsequences, regardless of whether they use the same indices.

## 1. Necessity

For a rational slope both signs admit order one, by taking a positive denominator times $2^i$ as indices. For an irrational slope we have the identity
```math
 \lfloor-mr\rfloor=-\lfloor mr\rfloor-1 \qquad(m\ge1).
```
If $P$ annihilates the original values under shift, then $(X-1)P$ annihilates the reflected values on the very same indices. This proves [symmetry and both order bounds](SpecialNumbers/Reflection.lean). The almost-everywhere statement follows from [Theorem 5](STRUCTURE.md).

## 2. A word of the same order must hit or escape

Set $Q_n=\sum_{h=1}^k A^{hn}$ with $A\ge2$ integral. The escape lemma of Theorem 10 applies to words of order **less** than $k$. For the sign problem we need the next result at equality.

**Lemma.** Let $v_i$ be a strictly increasing word of positive integers satisfying a recurrence of order at most $k$. For any $C,N\ge0$ integral, some $i\ge N$ has either $v_i=Q_n$ for some $n\ge0$ or $|v_i-Q_n|\gt C$ for all $n\ge0$.

*Proof.* Suppose otherwise and put $L=2C+1$. Write
```math
 w_i=v_{N+iL}=Q_{n_i}+e_i,\qquad 0<|e_i|\le C.
```
As in Section 4 of [Theorem 10](LAYERS.md), the $n_i$ increase strictly and $n_{i+j}-n_i$ is bounded for each fixed $j$. More explicitly, if $v_{s+1}\le2^b v_s$ then the bound $bjL+k+2C$ works.

Take $D=(2C+1)k+1$. For each start $i$ record the $D$ pairs
```math
 (n_{i+j}-n_i,e_{i+j})\qquad (0\le j<D).
```
There are only finitely many records, so $k+1$ distinct starts have the same one. Within this common record, $k+1$ distinct positions $j_0,\ldots,j_k$ have the very same error $e\ne0$. Write their level offsets as $u_0,\ldots,u_k$ and put $x_j=A^{u_j}$. These $k+1$ numbers are distinct.

The $k+1$ shifts of the original word by $j_0 L,\ldots,j_k L$ are linearly dependent, since their first $k$ terms determine them. At the selected starts their relation takes the form
```math
 0=e\sum_{j=0}^k a_j+\sum_{h=1}^k X^h\sum_{j=0}^k a_j x_j^h,
 \qquad X=A^{n_i},
```
with $(a_0,\ldots,a_k)\ne0$. This polynomial vanishes at $k+1$ distinct arguments. All coefficients therefore vanish. Since $e\ne0$, this time we have **all** the equations $\sum_j a_j x_j^h=0$ for $0\le h\le k$. The Vandermonde matrix is nonsingular, a contradiction. $\square$

The [formal argument](SpecialNumbers/Shadow.lean) uses the two pigeonhole steps in that order. No periodicity of the errors or of the offsets is assumed.

## 3. The two different orders

Use the coordinate $x=-1/r$. A magnitude $v$ is present at $r$ precisely when $`\{vx\}\lt|x|`$, and at $-r$ when $`\{-vx\}\lt|x|`$, by [the arc criterion](SpecialNumbers/Arcs.lean). Write $\sigma=\operatorname{sgn}(x)$ on a small interval of fixed sign. A convenient implication, including endpoints, is
```math
 \{-vx\}<|x|\quad\Longrightarrow\quad
 \{(v+\sigma)x\}=|x|-\{-vx\}\le |x|.
 \tag{9}
```
Indeed the middle expression after subtraction is strictly positive and below one.

Choose the parameters $T,\delta,a=\delta^5,w=T-3a,B=A^k$ of [Theorem 10](LAYERS.md), with $a+w\lt|x|\lt T$ and $B\gt10/\delta^3$. Keep the full tail of constraints
```math
 m+a\le Q_n x\le m+a+w
```
for integers $m$ depending on the cell. This gives order at most $k$ at $r$.

List all candidate words of order at most $k$ for $-r$. To exclude one word after any specified level, use the lemma with $C$ and $N$ as large as necessary. If the selected $v_i$ is far from all $Q_n$, so is $v_i+\sigma$ up to a loss of one. Section 3 of Theorem 10 forces $`\{(v_i+\sigma)x\}\gt T`$ by restricting at most two arbitrarily late levels. Equation (9) excludes the candidate.

If $v_i=Q_n$, select a whole child near the left endpoint of each level-$`n`$ cell. Its phase $`\{Q_n x\}`$ is positive and at most $a+2Q_n/Q_{n+1}\le a+4/B\lt1-T$. Therefore $`\{-v_i x\}\gt T`$. Taking $N$ large forces $n$ large too.

The restrictions can be spaced exactly as in Theorem 10. All resulting slopes have $\nu(r)\le k$ and $\nu(-r)\gt k$. Section 1 forces the pair $(k,k+1)$. The same dimension bound as in Theorem 10 gives dimension one. Reflecting the whole construction gives $(k+1,k)$ in every desired interval.

[Formal exclusion at the opposite sign](SpecialNumbers/Opposite.lean) · [Dimension theorem for the gap](SpecialNumbers/SignGap.lean)

## 4. Equal orders above one

We construct the pair $(k+1,k+1)$ for each $k\ge1$. Use the same reference powers as in Section 2 but this time use cells at frequencies
```math
 S_n=Q_n+2.
```
For $n\ge1$, $B^n\le S_n\le 2B^n$. This follows by summing a geometric series with ratio $A^n\ge2$, with equality in the upper bound at ratio two. All the grid estimates of Theorem 10, Section 3, use only these growth bounds.

Choose an irrational reciprocal coordinate $x_0$ in the required open set. Choose $\delta$ small and put $T=|x_0|+\delta^5$. Shrink the initial interval about $x_0$ so that $a+w\lt|x|\lt T$ and, for each $h=1,2,3$, there is a fixed integer $z_h$ with
```math
 z_h+2a+\delta^3<-hx< z_h+1-2a-\delta^3
 \tag{10}
```
throughout. This is possible since none of the three numbers $-h x_0$ is integral.

The $S_n$ tail gives order at most $k+1$ for both signs. For the original sign this is a constant added to $k$ exponentials. For the reflected sign use the same argument on the same indices, by Section 1 for irrationals. Rational slopes already have order one.

For every word $v$ of order at most $k$, impose one exclusion for each of the three translates $v_i+c$ with $c=-1,0,1$, allowing the index $i$ to depend on $c$. Each time the aim is $`\{(v_i+c)x\}\gt T`$. This excludes both signs by (9) and the direct test.

Apply the lemma to $v$ and the **untranslated** powers $Q_n$. A far term gives distance at least $C-3$ from every $S_n$ after translation, sufficient as before. For an exact hit $v_i=Q_n$, write $p=v_i+c=S_n-h$ with $`h=2-c\in\{1,2,3\}`$. In a level-$`n`$ cell $[l,u]$ with $S_n l=m+a$ and $S_n u=m+T-2a$, (10) implies
```math
 p l<m+z_h+1-\delta^3,\qquad
 p u>m+z_h+T+\delta^3.
```
Thus $p[l,u]$ meets the interior of the forbidden interval with margin $\delta^3$ on each side. A whole child can be chosen there, since the phase loss is at most $2p/S_{n+1}\le4/B\lt\delta^3$. The exclusions are again available arbitrarily late. The spaced construction gives the required dimension.

[Formal translated exclusions](SpecialNumbers/Translated.lean) · [Simultaneous lower bounds](SpecialNumbers/TwinTree.lean)

## 5. Equal orders one

In fact the **same integer ratio** can work for both signs on a set of dimension one, with the ratio allowed to vary over the set. Take a fixed $D=\lceil8/w\rceil$ and $B$ arbitrarily large. A level-$`n`$ cell now has $m+a\le B^n x\le m+a+w$. On this cell the phase $D B^n x$ sweeps length $D w\ge8$. It contains a whole interval $[z-w,z]$ for an integer $z$. Retain every next-level cell inside its preimage. Each parent has at least $Bw/D-2$ children. The limit has $`\{B^n x\}\lt|x|`$ and $`\{-D B^n x\}\le w\lt|x|`$ for every level in the tail. These give two geometric subsequences with ratio $B$. The equal-mass bound from Theorem 10 gives dimension tending to one as $B$ grows. This covers the last case. $\square$

[Formal proof for both geometric subsequences](SpecialNumbers/DoubleRatio.lean) · [All sign pairs](SpecialNumbers/SignPairs.lean) · [Main answer](SHORT.md)
