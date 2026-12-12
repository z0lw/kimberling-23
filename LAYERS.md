# Every least order occurs, in every interval

The property in [Kimberling's problem](SHORT.md) allows any positive order. One might ask whether it would suffice to test geometric progressions, or all recurrences up to some larger fixed order. In fact **each new order is necessary, on a set of full Hausdorff dimension**. The same construction determines the descriptive complexity of each exact order. The main assertions have [machine-checked proofs](SpecialNumbers/ExactDimension.lean), including the [simultaneous reduction](SpecialNumbers/ExactComplexity.lean) in Section 6. The [rational-arithmetic model](scripts/layers.py) illustrates the interval choices.

For $|r|\gt1$ put $\nu(r)=\infty$ if $r$ is nonspecial. Otherwise let $\nu(r)$ be the least positive order of a recurrent subsequence of the floor values. No recurrence on the indices is required. Write

```math
 S_{\le k}=\{r:1<|r|,\ \nu(r)\le k\},\qquad
 L_k=\{r:1<|r|,\ \nu(r)=k\}.
```

**Theorem 10.** In every nonempty open interval $U$ in $|r|\gt1$ and for every positive integer $k$,

1. $L_k\cap U$ is dense, meagre and Lebesgue null in $U$, with Hausdorff dimension one.
2. $S_{\le k}\cap U$ is $F_\sigma$-complete. For $k\ge2$, $L_k\cap U$ is complete for differences of two $F_\sigma$ sets. Completeness here uses continuous reductions from Cantor space.

In particular, even outside the countably many algebraic slopes, the minimum possible order is unbounded on every such interval. The proof works on both sides of zero.

## 1. Fixed-order tests

For a nonzero integer sequence of least real order $d$, the leading $d\times d$ Hankel system is invertible by the proof in [SHORT.md](SHORT.md). Its coefficients are therefore rational. The monic polynomial of this shortest recurrence divides every annihilating polynomial, by division with remainder. There is a monic integer annihilator by [Lemma 4](PROOF.md), so Gauss's lemma makes the shortest monic polynomial integral too. In particular the least real and monic integer orders agree. Complex coefficients reduce to real coefficients by taking real parts.

In the test for $J_n$ simply discard codes with more than $2k$ set bits. Stabilization now characterizes $S_{\le k}$ on the outer region. The only endpoint exception in the proof concerned rational slopes, which have order one by using powers of two times a denominator as indices. The [integer lattice proof](SpecialNumbers/Lattice.lean) of the coefficient statement in fact gives a single integer law for **all** integer solutions of a fixed real law. Their module embeds in the first $d$ coordinates of $\mathbb Z^d$, so Cayley–Hamilton on the shift gives a monic law of order at most $d$. See [the order bound](SpecialNumbers/Order.lean), [the filtered test and its completeness](SpecialNumbers/Bounded.lean), and the option `--max-order` in [the program](scripts/codes.py).

Each $S_{\le k}$ is relatively $F_\sigma$. Take the countable collection of increasing positive integer words satisfying a recurrence of order at most $k$. For each, impose the closed windows of [Lemma 3](PROOF.md) on every symbol. The union is exact by the same endpoint observation. The reduction of [Theorem 6](REDUCTION.md) gives order one on its positive instances and no recurrence otherwise. Together with [Theorem 5](STRUCTURE.md), this proves the asserted completeness for the upper bounds, including $L_1=S_{\le1}$. Theorem 5 gives full dimension already for $L_1$ and proves the measure and category upper bounds for all the layers.

## 2. The interval construction

Fix $k\ge2$. We use signed reciprocal coordinates $t=1/r$. For an integer $v\gt0$ the signed floor value $\operatorname{sgn}(r)v$ occurs exactly when

```math
 \{-vt\}<|t|. \tag{6}
```

Indeed an index $m$ giving this value has $\operatorname{sgn}(r)m-vt\in[0,|t|)$ by dividing the fractional error by $|r|$. Conversely $`z=vt+\{-vt\}`$ is integral and $`rz=v+r\{-vt\}\gt0`$. The index $|z|$ works. Occurring magnitudes in strictly increasing order always have strictly increasing indices. Both directions, with the strict endpoint at either sign, are verified in [Arcs.lean](SpecialNumbers/Arcs.lean).

Choose a rational $0\lt T\lt1$ in the image of $U$ under $r\mapsto |1/r|$. Take a rational $\delta\gt0$ so small that

```math
 100\delta<\min(T,1-T),\qquad a=\delta^5,\qquad w=T-3a.
```

Work in a nondegenerate closed interval of signed reciprocals inside $1/U$ with $a+w\lt|t|\lt T$. Here $1/U$ denotes the set of reciprocals of points in $U$. The inequalities allow such a choice by openness. The arc $A=[0,T]$ modulo one contains every value permitted by (6). The smaller arc $[a,a+w]$ is strictly admissible throughout our interval. We have $w\gt99\delta$ and $1-w\gt100\delta$.

Choose an arbitrarily large integer $A_0\ge2$ and put $B=A_0^k\gt10/\delta^3$. Take the reference word

```math
 Q_n=\sum_{h=1}^{k} A_0^{hn}\quad(n\ge1).
```

Its terms are positive increasing integers satisfying the recurrence with polynomial $\prod_{h=1}^k(X-A_0^h)$, of order $k$. The leading term dominates the geometric sum, so $B^n\le Q_n\le2B^n$ and $B/2\le Q_{n+1}/Q_n\le2B$ at every positive level. Call an interval a level-$`n`$ cell if for some integer $m$ it is given by

```math
 m+a\le -Q_n t\le m+a+w. \tag{7}
```

Start at a sufficiently late level $n_0$ with one such cell contained in the chosen interval. The children of a cell are all the next-level cells wholly inside it. Every path converges to a unique point. By (6), the signed $Q_n$ along the tail occur at the resulting slope, so $\nu(r)\le k$.

Each cell has length $w/Q_n$ and at least $wB/2-2$ children, by counting points on a grid of spacing $1/Q_{n+1}$. Two simple facts about these grids will be used repeatedly.

* Given any point of a cell there is a whole child at distance at most $2/Q_{n+1}$ from it, meaning every point of that child satisfies this bound. At an edge, go to the first complete child. In the interior the gap between successive children is $(1-w)/Q_{n+1}$.
* If a real interval has length greater than $H+2\eta$ and $H+2\eta\lt1$, some point projects modulo one to distance greater than $\eta$ from any specified closed arc of length $H$. Otherwise the interval lies in one lift of the enlarged arc.

Distances of phases below are on $\mathbb R/\mathbb Z$. For the phase $-v t$ the first fact costs at most $2v/Q_{n+1}$ when we replace a point of a level-$`n`$ cell by one complete child.

## 3. Removing a symbol at a cost of at most two levels

For a large positive integer $v$, let $j$ be the largest index with $v\ge\delta Q_j$. Write $\lambda=v/Q_j$. Then $\lambda\ge\delta$ and $v/Q_{j+1}\lt\delta$. We show how to force $`\{-v t\}\notin A`$ by restricting the branching at just one or two levels. A restriction at a level means choosing a single child for each retained parent. The choice can depend on the parent. Ordinary branching remains available at all intermediate levels.

**Large scale factor, $\lambda\ge 1+\delta^2$.** In each level-$`j`$ cell the phase sweeps an interval of length $\lambda w$. For $\lambda\ge2$ this is greater than $T+4\delta$, and $T+4\delta\lt1$. Choose a point at distance greater than $2\delta$ from $A$ and then a child at level $j+1$. Its entire phase interval misses $A$. If $1+\delta^2\le\lambda\lt2$, use instead

```math
 (1+\delta^2)w>T+2\delta^3,\qquad 2v/Q_{j+1}\le8/B<\delta^3.
```

The same choice works with margin $\delta^3$.

**Small scale factor, $\delta\le\lambda\le1-\delta^2$.** Start at each level-$`(j-1)`$ parent. Its phase interval has length at least $\delta wB/2\gt10$. The complete level-$`j`$ children in order have phase images of length $\lambda w$, spaced by $\lambda$ from start to start. The two end portions omitted from the parent each have length at most $2\lambda$. Thus the span of the child images contains a full interval

```math
 [m+T+\delta^3,m+1-\delta^3]
```

for some integer $m$. Gaps between consecutive images have length

```math
 \lambda(1-w)\le(1-\delta^2)(1-w)<1-T-2\delta^3.
```

The displayed interval cannot be contained in a gap, so some level-$`j`$ child has a point in it. Select that child and a child of its own. The last refinement costs at most $2v/Q_{j+1}\lt\delta^3$, hence the exclusion is strict.

**Near equality, $|\lambda-1|\lt\delta^2$.** Put $E=v-Q_j$. A translate $\alpha+[a,a+w]$ on the circle lies in $A$ exactly when $\alpha$ is in the short arc

```math
 W=[-a,T-a-w]=[-a,2a].
```

Suppose $|E|$ is large enough that the following level $l$ exists. Let $l$ be the largest index with $|E|\ge\delta Q_l$. Then $l\lt j$. From each level-$`l`$ cell we can choose one child on which

```math
 \operatorname{dist}(-Et,W)>4\delta^2. \tag{8}
```

In fact, if $|E|/Q_l\ge2$, the length swept by $-Et$ is at least $2w\gt3a+2(4\delta^2+2\delta)$, and the refinement costs less than $2\delta$. Otherwise it is at least $\delta w\gt3a+2(4\delta^2+\delta^3)$, with refinement cost less than $\delta^3$. Both enlarged arc lengths are below one. This proves (8).

Now take any descendant at level $j$, possibly the selected child itself, and fix a point $t_0$ in it. The translate $-Et_0+[a,a+w]$ cannot lie in the $4\delta^2$ enlargement of $A$, since that would put $-Et_0$ within $4\delta^2$ of $W$. Here $T+8\delta^2\lt1$, so containment is checked on one lift. Choose $t$ in the cell realizing a phase $-Q_jt-Et_0$ at distance greater than $4\delta^2$ from $A$. Replacing $Et_0$ by $Et$ costs at most $|E|w/Q_j\lt\delta^2$, and selecting a level-$`(j+1)`$ child costs less than $\delta^3$. This forces the exclusion, with no requirement on levels between $l+1$ and $j$.

**Another way to handle near equality.** The [formal proof](SpecialNumbers/Narrow.lean) uses $x=-t$ and a symmetric excluded arc for the offset. With $e=\delta^3$, force
```math
 m+2a+e<Ex<m+1-2a-e
```
for a fixed integer $m$ throughout the selected earlier child. The same two sweep estimates suffice with arc length $4a+2e$ in place of $3a+8\delta^2$ before allowing for the refinement. For a later cell $[p,q]$ with $Q_j p=z+a$ and $Q_j q=z+T-2a$, one then has
```math
 vp<z+m+1-e,\qquad vq>z+m+T+e.
```
Thus $v[p,q]$ intersects the interior of the gap $[z+m+T+e,z+m+1-e]$. One more refinement costs less than $e$, as required.

In summary, any sequence of symbols with $\min_n |v-Q_n|\to\infty$ permits such exclusions at arbitrarily late levels. Indeed $j$ tends to infinity, as does $l$ whenever it is needed.

## 4. A uniform bound on how long lower orders can stay close

The following finite estimate explains the choice of a sum of powers. It is independent of the coefficients, the starting point and the base $A_0$. For fixed $k$ it is polynomial in the allowed distance and in the bit bound for the ratios.

**Escape lemma.** Take a strictly increasing positive integer word $v_i$ satisfying a real recurrence of order $d\lt k$. Choose $b\ge0$ integral with $v_{i+1}\le 2^b v_i$ for every $i$, possible by [Theorem 1](PROOF.md). For each nonnegative integer $C$ put

```math
 L=2C+1,\qquad H=bkL+k+2C,\qquad P=((H+1)(2C+1))^k.
```

For every $N\ge0$, there is an $i$ with
```math
 N\le i\le N+(Pk+k)L,\qquad |v_i-Q_n|>C\quad\text{for every }n\ge0.
```
Here $Q_0=k$ can be included. The lemma, including the quantitative bound, is [verified in Lean](SpecialNumbers/Escape.lean).

*Proof.* If not, set $w_i=v_{N+iL}$ and choose $n_i$ so that
```math
 w_i=Q_{n_i}+e_i,\qquad |e_i|\le C\qquad(0\le i\le Pk+k).
```
Since $w_{i+1}-w_i\ge L\gt2C$, the $n_i$ increase strictly. For $0\le i\le Pk$ and $0\le j\lt k$, we claim $n_{i+j}-n_i\le H$. In fact, writing $Z=B^{n_i}\ge1$ and using $Q_n\le kB^n$ even at $n=0$,

```math
 2^{n_{i+j}-n_i}Z\le B^{n_{i+j}}\le w_{i+j}+C
 \le 2^{bkL}(kZ+C)+C\le 2^{bkL}(k+2C)Z\le 2^H Z.
```

The $k$ shifts $v_{\bullet+jL}$ with $0\le j\lt k$ are linearly dependent, since all obey the same recurrence of order $d$ and are determined by their first $d$ values. Thus there are real $a_j$, not all zero, with
```math
 \sum_{j=0}^{k-1}a_j w_{i+j}=0\qquad(i\ge0).
```

For each of the $Pk+1$ possible starting points $i=0,\ldots,Pk$, record the list of $k$ pairs $(n_{i+j}-n_i,e_{i+j})$. At most $P$ lists are possible. At least $k+1$ distinct starting points have an identical list, say $`(u_j,E_j)_{j\lt k}`$. Put $`x_j=A_0^{u_j}`$. The $`x_j`$ are positive and distinct. At each of the selected starting points the relation is the same polynomial equation in $`X=A_0^{n_i}`$,
```math
 0=\sum_{j<k}a_j E_j+\sum_{h=1}^k X^h\sum_{j<k}a_j x_j^h.
```
There are $k+1$ different values of $X$, so all coefficients vanish. In particular for $h=1,\ldots,k$ the equations $\sum_j(a_j x_j)x_j^{h-1}=0$ give a nonsingular Vandermonde system. Hence every $a_j x_j=0$, a contradiction. $\square$

Letting $C$ and the starting position grow shows that every word of order below $k$ contains a subsequence whose distances from the reference word tend to infinity. Section 3 can therefore exclude that word starting arbitrarily late. The [formal exclusion lemma](SpecialNumbers/Restriction.lean) takes the starting level as an arbitrary input. A near match in ratio, even one converging to 1 exponentially fast, does not interfere with the argument.

## 5. Dimension of the exact layer

Enumerate the countably many lower-order candidates, using their integer coefficients and initial conditions. At step $s\ge1$, deal with the next candidate using Section 4. Choose the first restricted level beyond all previously specified levels and at least $s^2$. Only one or two levels are restricted at this step. At all other levels keep exactly $M=\lfloor wB/3\rfloor$ children of each retained parent, which is possible by the count in Section 2. At a restricted level keep the prescribed child. These choices are compatible because the exclusions work for every retained parent and survive arbitrary further restrictions.

Every resulting point has $\nu(r)=k$. The upper bound comes from the full tail of $Q_n$. For the lower bound the magnitudes of any lower-order recurrent subsequence would be one of the listed words, and one of its required symbols was excluded on the entire remaining tree.

Assign equal conditional mass to the retained children. There are only $O(\sqrt n)$ restricted levels up to depth $`n`$. A level-$`n`$ cell has mass $M^{-n+O(\sqrt n)}$ for fixed starting level. An interval of length $1/Q_{n+1}\lt u\le1/Q_n$ meets at most three such cells, by their spacing. Since $Q_n\sim B^n$, for every $\alpha\lt\log M/\log B$ its mass is at most $C_\alpha u^\alpha$. Summing over covers proves the dimension lower bound $\log M/\log B$. Inversion is bi-Lipschitz on the chosen compact interval. As $B\to\infty$ this gives dimension one. The same argument inside any smaller open interval gives density.

**Formal dimension argument.** The [schedule](SpecialNumbers/Schedule.lean) uses a fixed separation in place of the square growth condition. For $0\lt\alpha\lt\beta\lt1$ take $B$ so large that $M\ge B^\beta$, then take $H$ so large that $\beta H\ge\alpha(H+2)$. Require a gap of at least $H+2$ between the last constrained transition for one candidate and the first for the next. Each block of $H+2$ transitions now has at least $H$ free choices. Encode one letter of an alphabet of size $M^H$ per block. If the letters at position $n$ differ, the slopes are separated by at least a fixed positive constant times $B^{-(H+2)n}$, using the gaps between cells. The [separation bound](SpecialNumbers/ExactTree.lean) and [dimension estimate](SpecialNumbers/Coding.lean) give dimension at least $\alpha$. Let $\alpha$ tend to one.

## 6. Exact logical complexity

Here a continuous reduction of $E$ to $F$ is a continuous map whose inverse image of $F$ is exactly $E$. For $k\ge2$, $L_k=S_{\le k}\setminus S_{\le k-1}$ gives the upper bound in Theorem 10. We prove sharpness with a map on two binary streams $x,y$ such that

```math
 \nu(r)=
 \begin{cases}
 \infty & x\text{ has infinitely many ones},\\[2pt]
 k & x\text{ has finitely many ones and }y\text{ infinitely many},\\[2pt]
 1 & x,y\text{ both have finitely many ones}.
 \end{cases}
```

Keep the same $T,\delta,w$ and a sufficiently large $B$. In the construction of Section 2 we can also make an **order-one choice** from any sufficiently late cell. Fix $D=\lceil 8/w\rceil$. On a level-$`n`$ cell the phase $-D B^n t$ sweeps length $D B^n w/Q_n$, tending to $D w\ge8$. It therefore contains a point with phase $a+w/2$ modulo one. A whole level-$`(n+1)`$ child works with phase in $[a,a+w]$ since the refinement costs at most $4D/B\lt w/2$. Enlarge $B$ if needed. Following these choices forever gives the signed values $\operatorname{sgn}(r)D B^n$ on a tail, of order one.

List all recurrent strictly increasing positive integer words, and separately the lower-order list of Section 5. The current state is a cell and a position in each list. Start with a sufficiently late cell. At each pair of input bits act as follows.

* If the $x$ bit is one, exclude the next word on the unrestricted list and advance that list. For this, take one of its symbols $v$ so large that the current interval of $-vt$ has length greater than two. Inside the cell there is a nonempty open subinterval with $`\{-vt\}\gt T`$. Take a complete cell at any sufficiently late deeper level inside that subinterval. This step may skip constraints (7) between the two levels. For a zero leave the cell unchanged for this first step.
* Next, independently, if the $y$ bit is one, exclude the next lower-order candidate by Sections 3–4 and advance its list. Descend through **every** intervening level, making any permitted choices, and end strictly deeper than the current cell.
* If the $y$ bit is zero, take the order-one choice from the cell reached by the first step.

Fix the choices at each finite history. The output is continuous since cells are nested and the depth increases at least once per pair. Infinitely many first-list exclusions leave no recurrence. After the last such exclusion the tail of (7) is enforced without interruption, and infinitely many second-list exclusions give order exactly $k$. If both lists stop advancing the geometric tail works. For two given $F_\sigma$ sets, reduce each separately to finitely many ones by the construction in Theorem 5 and use these two streams. The preimage of $L_k$ is their difference, as claimed. More precisely, if the two sets are $F,G$, the preimages of $S$, $S_{\le k}$, $L_k$ and the ratio-$`B`$ class under the [same map](SpecialNumbers/ExactComplexity.lean) are $F$, $F$, $F\setminus G$ and $F\cap G$ respectively. $\square$

**Effectivity of individual examples.** The countable list of genuine lower-order candidates need not be decided. Enumerate all integer coefficient and positive initial tuples of the prescribed orders. For each entry, generate terms until positivity or strict increase fails, or until Section 3 supplies an exclusion beyond the current level. One of these events must occur by Section 4. With rational choices throughout this gives computable examples. The implementation also supports direct cell choices without enumerating every sibling.

**Examples.** In [the program](scripts/layers.py) the coordinate is $x=-t$. It uses $T=2/3$, $\delta=1/1000$, $A_0=2^{17}$, with $B=A_0^k$. The initial interval has $T-3a/2\le |x|\le T-a/2$ and the sign opposite to the slope. The first sufficiently fine central cell and central unrestricted children fix the choices. In addition to advancing a word term by term, the program probes powers of its companion matrix at offsets $1,2,4,\ldots$, under a size cap. Such a probe is an actual term, so its exclusion is valid. Termination follows from the sequential search alone.

The commands below give the indicated prefixes of limits of least orders three and two. These rational truncations do not themselves have the stated least orders.

```sh
python3 -m scripts.layers --order 3 --places 50
python3 -m scripts.layers --order 2 --negative --places 50
```

```text
 1.50000000000000225000000000000314817044021369035727…
-1.50000000000000225000072271494655615145986765203200…
```

[Opposite signs](SIGNS.md) · [Torus criterion](SPECTRAL.md) · [Main test](SHORT.md) · [Proof of Theorem 1](PROOF.md) · [Structural results](STRUCTURE.md) · [Tests](tests/test_layers.py)
