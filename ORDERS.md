# Orders, coefficients and prescribed ratios

The [answer to Problem 23](SHORT.md) imposes a recurrence on the **values**. This note separates three more restrictive questions. How small a common order is possible when the indices must obey the same recurrence? When is recurrence of the indices automatic? How large is the set admitting a particular geometric ratio?

## 1. The least common order

Suppose $r$ is real algebraic of degree $e$. Let $D(r)$ be the least positive order of a monic integer recurrence satisfied both by strictly increasing positive indices $m_n$ and by the values $u_n=\lfloor m_n r\rfloor$, with the same coefficients. Existence and $D(r)\le e+1$ follow from [Theorem 3](STRUCTURE.md) and are [verified formally](SpecialNumbers/Algebraic.lean). The exact optimum below has an ordinary proof.

**Theorem 7.** With the given embedding of $\mathbb Q(r)$ counted as real,

```math
 D(r)=\begin{cases}
 1 & r\in\mathbb Q,\\[2pt]
 e & r\notin\mathbb Q\text{ and }\mathbb Q(r)\text{ has at least two real embeddings},\\[2pt]
 e+1 & r\notin\mathbb Q\text{ and }\mathbb Q(r)\text{ has just one real embedding}.
 \end{cases}
```

This is a statement about a **common** recurrence. In particular the conclusion for an irreducible cubic with just one real root concerns a stronger requirement than Kimberling's.

*Lower bound.* Rational slopes use $m_n=h2^n$ for a positive denominator $h$. Now let $r$ be irrational and take a common recurrence of order $d$. Its reversed polynomial $P$ has constant term 1 and degree at most $d$. The ordinary generating functions $F,G$ of $m_n,u_n$ have denominators dividing $P$ over $\mathbb Q$. As in Theorem 3, $F$ must have a pole $\rho$ with $|\rho|\lt1$, since otherwise $G(t)/F(t)\to r$ at $1^-$ would be rational. The corresponding Laurent coefficients belong to $\mathbb Q(\rho)$ by division of polynomials after translating the variable by $\rho$. Since $rF-G$ is analytic in the disk, their ratio at the highest polar order gives $r\in\mathbb Q(\rho)$. Hence

```math
 e \mid [\mathbb Q(\rho):\mathbb Q],\qquad
 e\le [\mathbb Q(\rho):\mathbb Q]\le\deg P\le d.
```

If $d=e$, then $\mathbb Q(\rho)=\mathbb Q(r)$ as subfields of $\mathbb C$. In particular $\rho$ is real, and $P$ is a scalar multiple of its irreducible polynomial. If the field has only one real embedding, then $\rho$ is the only real root of $P$. Its cancellation leaves the rational function $rF-G$ without a real pole. But every coefficient of this function is **strictly positive**. This is impossible.

For the last assertion, a nonpolynomial rational power series with nonnegative coefficients must have a positive real pole. Let $R$ be its finite, positive convergence radius. Suppose there is no pole at $R$ and choose $0\lt t\lt R$. Every pole $\zeta$ has $|\zeta-t|\gt R-t$, by $|\zeta|\ge R$ and strictness on the circle in the absence of the pole $R$. There are only finitely many poles. Thus the Taylor series about $t$ converges at some real $y\gt R$. Its terms are nonnegative there. Expanding the derivatives using the original series and interchanging nonnegative sums by the binomial formula gives convergence of the original series at $y$, a contradiction.

*Upper bound when there is a second real embedding.* Use $K=\mathbb Q(r)$ and $\theta=Dr$ as in Theorem 3, with $D$ a positive integer and $\theta$ integral. Label the first two embeddings by 1 and 2, both real, with $\theta_1=Dr$. We claim there is a $\beta\in\mathbb Z[\theta]$ with

```math
 \beta_1>1,\qquad 0<\beta_2<1,\qquad |\beta_i|<\beta_2 \quad (i\ge3).
```

Here is a direct box argument. For an integer $T\ge2$ let $N=C T^{2e-3}$ with $C$ a sufficiently large fixed positive integer. Evaluate all $(N+1)^e$ polynomials of degree below $e$ with integer coefficients between 0 and $N$ at $\theta$. The values are distinct. Record one coordinate for each real embedding and two for each pair of complex embeddings, taking real and imaginary parts once per pair. All coordinates have absolute value at most $A N$ for a fixed $A\ge1$.

Ignore the first coordinate and subdivide the second into intervals of length $T^{-1}$, the other $e-2$ into intervals of length $T^{-2}$. The number of boxes is at most $C_0 N^{e-1}T^{2e-3}$ with $C_0$ independent of $C,T$. Choose $C\gt C_0$. Two points in the same box give a nonzero difference $\alpha$ with

```math
 |\alpha_1|\le 2 A N,\qquad |\alpha_2|\le T^{-1},\qquad
 |\alpha_i|\le\sqrt2\,T^{-2}\quad(i\ge3).
```

Its absolute norm is a positive integer. Consequently $|\alpha_1|\gt1$ and $|\alpha_2|\ge c/T$ with $c=(2AC(\sqrt2)^{e-2})^{-1}\gt0$ for large $T$. Taking $\beta=\alpha^2$ proves the claim, including when $e=2$.

Choose $\gamma\in\mathbb Z[\theta]$ with $\gamma_1\gt0$ and $(\theta_1-\theta_2)\gamma_2\gt0$. Use 1 if $\theta_1\gt\theta_2$. Otherwise take $\gamma=a-b\theta$ for integers $a,b$ with $b\gt0$ and $\theta_1\lt a/b\lt\theta_2$. The trace sequences

```math
 m_n=D\operatorname{Tr}(\gamma\beta^n),\qquad
 u_n=\operatorname{Tr}(\theta\gamma\beta^n)
```

are integral and satisfy the common order-$`e`$ recurrence with polynomial $\prod_i(X-\beta_i)$. The indices grow like $D\gamma_1\beta_1^n$, with successive ratios tending to $\beta_1\gt1$. The discrepancy

```math
 r m_n-u_n=\sum_{i=2}^e(\theta_1-\theta_i)\gamma_i\beta_i^n
   \sim (\theta_1-\theta_2)\gamma_2\beta_2^n
```

is eventually strictly between zero and one. Passing to a tail proves $D(r)\le e$. In the remaining case Theorem 3 supplies order $e+1$, completing the proof. $\square$

For example $D((1+\sqrt5)/2)=2$, whereas $D(\sqrt[3]2)=4$. The latter bound is attained by the trace example in [Section 1 of the structural note](STRUCTURE.md).

## 2. A coefficient threshold

For a monic integer recurrence $u_{n+d}=\sum_{j\lt d}c_j u_{n+j}$ define

```math
 P=\sum_j\max(c_j,0),\quad N=\sum_j\max(-c_j,0),\quad W=\max(P,1+N).
```

**Theorem 8.** If $|r|\ge W$, then any indices giving such floor values satisfy that very recurrence. In particular a subsequence of this kind forces $r$ to be algebraic. For every fixed integer $b\ge2$, a subsequence of ratio $b$ exists at $|r|\ge b$ if and only if $r$ is rational. In every nonempty open interval in $1\lt|r|\lt b$, the slopes admitting this ratio have positive Hausdorff dimension and include Liouville numbers.

*Proof.* Set $e_i=m_i r-u_i\in[0,1)$. Then

```math
 r\Big(m_{n+d}-\sum_{j<d}c_jm_{n+j}\Big)= e_{n+d}-\sum_{j<d}c_j e_{n+j}.
```

The right side is less than $1+N$. It is greater than $-P$ if $P\gt0$ and nonnegative otherwise. Its magnitude is therefore strictly below $W$. The integer in parentheses must vanish. Apply Theorem 3 for the algebraicity conclusion.

For ratio $b$, $W=b$. Thus $m_{n+1}=bm_n$ and $e_{n+1}=be_n$. An orbit staying in $[0,1)$ has $e_0=0$, forcing rationality. Conversely a positive denominator times $b^n$ gives the indices at every rational slope.

The irrational obstruction for $|r|\gt b$ also follows from the interval bound of [Bugeaud and Dubickas](SOURCES.md).

For the inner range take a small interval of signed reciprocal coordinates $t=1/r$ with $|t|\gt c\gt1/b$. Choose integers $a,d$, $d\gt0$, with $[(a-1)/d,a/d]$ inside it. Choose $\ell\ge2$ with $b^{\ell-1}/(b^\ell-1)\lt c$. Let $X$ have arbitrary digits 0 or 1 in base $B=b^\ell$, and put $t=(a-X)/d$. Every base-$`b`$ shift of $X$ has fractional part at most $b^{\ell-1}/(b^\ell-1)$, by summing the geometric series starting one place past the radix point with spacing $\ell$. Thus the construction of [Theorem 6](REDUCTION.md) gives exactly the required ratio. This binary set has dimension $\log 2/\log B\gt0$ by the interval-mass calculation in Theorem 5. The map to the slopes is bi-Lipschitz there, and choosing factorial positions gives the Liouville example. $\square$

[Threshold proof in Lean](SpecialNumbers/Threshold.lean) · [Dimension transition](SpecialNumbers/FixedRatio.lean) · [Liouville construction](SpecialNumbers/Liouville.lean)

## 3. An exact size formula for one prescribed ratio

Here is a finite-matrix formula refining the positive-dimension assertion. It is an application of the connection with survivor sets for multiplication modulo one. For background on such sets and their entropy see [the sources](SOURCES.md). The proof is included to specify both endpoints and the dependence on the unknown starting magnitude.

Let $G_b$ consist of the slopes admitting ratio $b\ge2$. In the region $|r|\gt1$, every order-one solution arises for some such integer $b$. Indeed the ratio of two successive magnitudes is rational and greater than one. In lowest terms its denominator raised to any power would have to divide the initial magnitude, so the denominator is one.

For a fixed slope in this region write $t=1/r$ with its sign. We have the exact criterion

```math
 r\in G_b\quad\Longleftrightarrow\quad
 \exists d\in\mathbb Z_{>0}\quad
 \forall n\ge0,\qquad \{-db^n t\}<|t|. \tag{5}
```

In fact if the actual floor is $\operatorname{sgn}(r)q$ with $q=db^n$, its fractional error divided by $|r|$ is $\operatorname{sgn}(r)m_n-qt\in[0,|t|)$. It equals $`\{-qt\}`$. Conversely write $`v_n=qt+\{-qt\}\in\mathbb Z`$. Then $`r v_n=q+r\{-qt\}\gt0`$ and $m_n=|v_n|$ gives exactly the required floor. The magnitudes increase, so the indices do as well.

Let $U$ be a nonempty open subset of $|r|\gt1$ and $T=\sup_{r\in U}|1/r|$. For $k\ge1$ put $M_k=\lceil T b^k\rceil-2$. Use the $k$ with $M_k\ge0$, which include all sufficiently large $k$. Form a directed graph with vertices the base-$`b`$ words of length $k-1$. Each $k$-digit block of integer value at most $M_k$ contributes an edge from its prefix of length $k-1$ to its suffix of that length. Leading zeros count. Let $A_k$ be the adjacency matrix with multiplicities, and $\rho$ denote spectral radius.

**Proposition 9.** For each integer $b\ge2$,

```math
 \dim_H(G_b\cap U)=\sup_{k:\ M_k\ge0}\frac{\log\rho(A_k)}{\log b}.
```

*Proof.* Let $K_k$ be the set of numbers in $[0,1]$ having an infinite base-$`b`$ fractional expansion with every length-$`k`$ block at most $M_k$. Every tail is bounded by $(M_k+1)/b^k\lt T$. In particular an eventual string of maximal digits is impossible. Choose integers $a,d$, $d\gt0$, so that $[(a-1)/d,a/d]$ is inside the signed reciprocal image of $U$ and has minimum absolute value greater than $(M_k+1)/b^k$. Such an interval exists by openness and the supremum property. For every $X\in K_k$ use $t=(a-X)/d$. Condition (5) holds, so the bi-Lipschitz image $d/(a-K_k)$ lies in $G_b\cap U$.

Conversely take any $r\in G_b\cap U$ with witness $d$ in (5). Then $`X=\{-dt\}`$ has all tails of its terminating-or-nonterminating canonical base-$`b`$ expansion less than $|t|$. Openness gives $|t|\lt T$. For large $k$ we have $b^k(T-|t|)\gt1$, hence every $k$-digit block is at most $M_k$. Thus $X\in K_k$ and $r=d/(a-X)$ for $a=\lceil dt\rceil$. These are countably many maps, Lipschitz on each piece $|a-X|\ge1/j$ for $j\ge1$. Countable stability of dimension gives $\dim_H(G_b\cap U)=\sup_k\dim_H K_k$.

For clarity, the path count gives $\dim_H K_k=\log_b\rho(A_k)$ as follows. There is a loop at the zero word, so $\rho=\rho(A_k)\ge1$. The number of paths of length $n$ is the sum of all entries of $A_k^n$, at most a polynomial in $n$ times $\rho^n$ by Jordan form. Their cylinders give the upper bound.

For the reverse bound, along some sequence $n\to\infty$ the $n$-th powers of all eigenvalues of modulus $\rho$, divided by $\rho^n$, tend simultaneously to one. Apply the finite-box argument from Theorem 3 to their arguments divided by $2\pi$, with box sides tending to zero. The other eigenvalues make a vanishing normalized contribution to the trace. Along this sequence, $\operatorname{tr}(A_k^n)\ge \rho^n/2$ for large $n$. Thus at some vertex at least $\rho^n/(2b^{k-1})$ closed walks of length $n$ are available. Starting at that vertex their appended digit words are distinct, and any infinite concatenation works. If there are $H$ such walks the equal-mass cylinder argument gives dimension at least $(\log_b H)/n$. Let $n$ grow along the sequence to obtain the claimed lower bound. $\square$

**Example.** For $b=2$ and $2/3\lt T\le3/4$ this dimension is $\log_2((1+\sqrt5)/2)$. Two consecutive ones in $X$ would give a tail at least $3/4$, forbidden by (5). Conversely every binary sequence avoiding consecutive ones has all tails at most $0.101010\ldots{}_2=2/3$, so the entire family embeds by the same construction. Its adjacency matrix on the last bit is $`\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)`$.

[Answer](SHORT.md) · [Structure](STRUCTURE.md) · [Effective reduction](REDUCTION.md) · [Reproduction](README.md)
