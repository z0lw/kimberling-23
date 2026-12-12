# A characterization by integer maps of tori

The [short digit criterion](SHORT.md) is constructive at each finite precision. There is also an answer expressed entirely in terms of a fixed family of dynamical systems. It gives a geometric description of each **bounded-order** class as a countable union of closed survival sets. This note is an ordinary proof independent of the digit search.

A potential difficulty is that a general coordinate of an integer matrix orbit can have very complicated sign changes. Here a finite test on algebraic numbers suffices to select the maps. It uses a strict lower bound on the dominant part of an increasing orbit. For the distinction from general questions about ultimate positivity see [Sources](SOURCES.md).

## 1. The family of maps

Enumerate tuples $(A,v,K,p)$ with $A$ a $d\times d$ integer matrix, $v$ an integer column of size $d$, and $d,K,p\ge1$ integers. All the following restrictions are independent of the slope. Write $e_1$ for the first coordinate vector. Form and cancel the rational function
```math
 F(z)=e_1^{\mathsf T}(I-zA)^{-1}v.
```
Reject polynomials. By partial fractions, for all sufficiently large $n$ its coefficients have the form
```math
 w_n=e_1^{\mathsf T}A^n v=\sum_\lambda P_\lambda(n)\lambda^n.
```
Here $\lambda$ ranges over the reciprocals of the remaining poles, and the polynomials $P_\lambda$ are nonzero. Indeed $(1-\lambda z)^{-m}$ contributes the factor $\binom{n+m-1}{m-1}$. The discarded polynomial part affects only finitely many coefficients.

Let $R$ be the largest $|\lambda|$ and $h$ the largest degree at that modulus. Require $R\gt1$ or $R=1$ and $h\gt0$. Define the real exponential sum
```math
 f(n)=\sum_{|\lambda|=R,\ \deg P_\lambda=h}
      [X^h]P_\lambda(X)\,(\lambda/R)^n .
```
Reality follows from conjugate pairing. Expand
```math
 (1-f(n)/K)^p=\sum_\mu b_\mu\mu^n
```
and **combine terms with identical bases** $\mu$, including the constant term at base one. Retain the tuple if
```math
 \sum_\mu |b_\mu|<1. \tag{11}
```
This is a finite test. Polynomial factoring over the algebraic numbers, the arithmetic of algebraic numbers, equality, real absolute values and order comparisons all admit exact algorithms, for example by polynomial root isolation. No termination test over the orbit is used to form the list.

Each retained tuple supplies the toral endomorphism $y\mapsto Ay$ on $\mathbb T^d=(\mathbb R/\mathbb Z)^d$.

## 2. The test on the real number

**Theorem 12.** Let $|r|\gt1$, $x=-1/r$, and $k\ge1$. There is a subsequence of order at most $k$ if and only if **some retained tuple of size $d\le k$** has
```math
 \boxed{\qquad \{e_1^{\mathsf T}A^n(vx)\}\ \le\ |x|
            \quad\text{for every } n\ge0.\qquad} \tag{12}
```
Equivalently, the first coordinate of the orbit of $vx\bmod1$ stays in the closed arc from $0$ to $|x|$ in the positive direction. Removing the dimension bound gives the set in Problem 23 outside $[-1,1]$. One may replace $\le$ by $\lt$ throughout (12) with the same result for the union.

For a fixed tuple each closed-arc condition is closed in $x$ on $(-1,1)$. Locally one can take a finite union over integers $m$ of the inequalities $m\le w_n x\le m+|x|$. This explains the geometric form of the test.

## 3. Proof

**Sufficiency.** Equation (11) gives $|1-f(n)/K|\le(\sum|b_\mu|)^{1/p}\lt1$ uniformly in $n$. Thus $f(n)$ stays between two fixed positive constants. Since
```math
 w_n=n^h R^n(f(n)+o(1)),
```
the same is true of $w_n/(n^hR^n)$ on a tail.

For $R\gt1$, take a fixed stride $L$ such that $R^L$ exceeds the ratio of these upper and lower bounds for the tail. The sequence $w_{N+iL}$ then increases strictly from some $N$ onward. If $R=1$, every remaining $\lambda$ is a root of unity. It is a nonzero algebraic integer because it is an eigenvalue of $A$, and all its conjugates occur after rational cancellation and have modulus at most one. The finite-polynomials argument in [Theorem 4](STRUCTURE.md) proves the assertion. For a common period $L$, $w_{N+iL}$ is eventually polynomial in $i$, of positive degree with positive leading coefficient by the bounds above. It is again strictly increasing on a tail.

In either case take $N$ sufficiently late that all these magnitudes exceed one. The Cayley–Hamilton theorem for $A^L$ gives a monic integer recurrence of order $d$ on this progression. If $x$ is irrational, equality in (12) at an integer $w_n\gt1$ would give $(w_n-\operatorname{sgn}(x))x\in\mathbb Z$, impossible. Thus every selected magnitude occurs with the required sign by [the arc criterion](SpecialNumbers/Arcs.lean). Their indices increase. For rational $x\ne0$, order one is automatic.

**Necessity.** For a rational $r=a/b$ use $A=(2)$, $v=(|a|)$, $K=|a|$, $p=1$. Otherwise take the positive increasing magnitudes of a witnessing sequence. By [order preservation](SpecialNumbers/Order.lean) we can use a monic integer recurrence of order $d\le k$. Its companion matrix on consecutive $d$-term windows and its initial window give $A,v$. The strict version of (12) follows directly from occurrence.

It remains to produce $K,p$. Unboundedness rules out a polynomial generating function, $R\lt1$, and the case $(R,h)=(1,0)$. We claim $f(n)$ is bounded away from zero on a tail. Indeed, let $s$ be the number of leading terms in $f$. The $s$ consecutive values beginning at $w_n$, divided by $n^hR^n$, are given up to $o(1)$ by the fixed Vandermonde matrix $(\lambda^j)_{0\le j\lt s,\lambda}$ on these roots, applied to their leading coefficients rotated by $(\lambda/R)^n$. The input vector has fixed positive norm. Invertibility bounds the output norm below. Since the $w_n$ increase, the last coordinate is bounded below by a positive constant for all large $n$. Moving the start back by $s-1$ gives a positive lower bound for $w_n/(n^hR^n)$ and hence for $f(n)$ eventually.

Choose a positive integer $K$ large enough that $|1-f(n)/K|\le c\lt1$ for all sufficiently large $n$. This is possible by the lower bound and the boundedness of $f$. For any fixed $p$ and any combined frequency $\mu$, we have
```math
 b_\mu=\lim_{N\to\infty}\frac1N\sum_{n=0}^{N-1}
           (1-f(n)/K)^p\overline{\mu}^{\,n}.
```
This follows by summing a finite geometric progression for each other base, since all bases have modulus one. Consequently $|b_\mu|\le c^p$. There are at most $(p+1)^s$ distinct frequencies, by specifying the exponent of each of the $s$ nonconstant or constant summands of $f$ in the expansion. Choose $p$ with $(p+1)^s c^p\lt1$. This proves (11) and completes the characterization. $\square$

**Example with several dominant roots.** The integer word $w_n=4\cdot25^n+2\operatorname{Re}(15+20i)^n$ has initial values $6,130,2150$ and characteristic polynomial $(X-25)(X^2-30X+625)$. For its companion system $K=4,p=1$ gives two coefficients of magnitude $1/4$ in (11). Its terms are even, so the orbit at $x=-1/2$ satisfies (12). The test allows multiple dominant roots and, by using $h$, repeated poles.

[Least orders](LAYERS.md) · [Opposite signs](SIGNS.md) · [Sources](SOURCES.md)
