#set document(
  title: "A digit criterion for recurrent subsequences of floor sequences",
  date: none,
)
#let repo = "https://github.com/z0lw/kimberling-23"
#let ink = rgb("#18262c")
#let accent = rgb("#175366")
#let muted = rgb("#465b65")
#set page(paper: "us-letter", margin: (x: 74pt, top: 68pt, bottom: 68pt))
#set text(font: "Libertinus Serif", size: 12pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.71em, spacing: 0.9em)
#set math.equation(numbering: none)
#show math.equation: set text(font: "New Computer Modern Math", size: 11.6pt)
#show math.equation.where(block: true): set block(above: 0.78em, below: 0.78em)
#show link: set text(fill: accent)
#show heading.where(level: 1): set text(size: 20pt, weight: "regular", fill: ink)
#show heading.where(level: 1): set block(above: 0pt, below: 14pt)
#show heading.where(level: 2): set text(size: 13.1pt, fill: accent)
#show heading.where(level: 2): set block(above: 13pt, below: 6pt)
#let labeltext(x) = text(font: "Libertinus Serif", weight: "bold", size: 9pt, fill: accent, tracking: 0.07em, x)
#let thm(x) = text(fill: accent, weight: "bold", x)
#let endpf = box(stroke: 0.62pt + ink, width: 0.62em, height: 0.62em)
#let sep = line(length: 100%, stroke: 0.65pt + rgb("#91a9b0"))
#let pg(name) = {
  pagebreak()
  heading(level: 1, name)
}
#labeltext[CLARK KIMBERLING  /  SPECIAL NUMBERS  /  PROBLEM 23]
#v(6pt)
#text(size: 26pt, weight: "regular", tracking: -0.012em)[A digit criterion for recurrent\
subsequences of floor sequences]
#v(6pt)
#sep
#v(1pt)

Which real numbers $r$ have the property that $(floor(m r))_(m >= 1)$ contains an infinite subsequence satisfying a homogeneous linear recurrence with constant coefficients? Write $S$ for this set. The indices must increase strictly. Only the values $u_i$ have to satisfy a recurrence $u_(i+d)=sum_(j<d)b_j u_(i+j)$ of fixed order $d>=1$, with real or, equivalently, integer coefficients #link("https://faculty.evansville.edu/ck6/integer/unsolved.html")[\[1\]].

#thm[Answer.] Read the sign and the binary digits of $s=abs(r)$, using the terminating expansion at dyadic rationals. For each precision $n>=0$, compute the integer $J_n$ below. It never decreases, and
#block(width:100%, fill: rgb("#edf4f5"), inset: (x: 8pt, y: 9pt), radius: 2pt)[#align(center)[$ r in S quad <==> quad J_n "is eventually constant". $]]
There is no proposed order, sequence or list of coefficients in the input. One step takes polynomial time in the input length. No finite plateau alone guarantees membership. In fact the reverse reduction in Section 10 explains why the limit condition is needed.

== One calculation at precision $n$
Put $c=1$ if $r<0$ and $c=0$ otherwise. Take $z=floor(2^n s)$, $L=z/2^n$ and $U=(z+1)/2^n$. Call a positive integer $q$ #emph[allowed] if $L<=1$ or
$ max(1,ceil((q-c)/U)) <= min(q,floor((q+1-c)/L)). $

Try $j=1,dots,n$ in that order. For each integer, apply the following three tests.

#block(inset: (left: 4pt))[
#set enum(indent: 0pt, body-indent: 0.6em, spacing: 7pt)
+ Read the positions of the set bits of $j$, in increasing order, numbering the units bit by one. Require an even positive number $2d$ of positions. Call them $w_0,dots,w_(2d-1)$.
+ Form $G=(w_(i+k))_(0<=i,k<d)$. Require $det G !=0$. Solve $G a=(w_(i+d))_(0<=i<d)$ over the rationals.
+ Append $n$ entries by $w_(i+d)=sum_(k<d)a_k w_(i+k)$ for $d<=i<d+n$. Require the entire block of $2d+n$ entries to consist of strictly increasing allowed integers.
]
Return the first successful $j$, or $n+1$ if none succeeds. This is $J_n$.

The sign can even be omitted for membership. Use $c=0$ on $abs(r)$. At irrational slopes reflection sends $u$ to $-u-1$, which is recurrent whenever $u$ is, by multiplying an annihilating polynomial by $X-1$. Rational slopes of either sign work.

== Example
At $r=(1+sqrt(5))/2$, code $5$ gives $1,3,9,27,dots$ and passes at $n=8$. At $n=9$ the term $81$ fails. The code $1 thin 048 thin 709$ gives $1,3,8,21,dots$ and works forever. It becomes available only when $n$ reaches that code. See Section 3 and the #link(repo + "/blob/main/GOLDEN.md")[exact limit calculation].

#pg[Why the least code works]

The allowance test says $L<=1$ or some integer $1<=m<=q$ has $q<=m U+c$ and $m L+c<=q+1$. The closed dyadic cells are nested. A code passing later therefore passes at every earlier stage if tested there. Newly available codes are at least the earlier fallback, so $J_n$ never decreases. It stabilizes exactly when one fixed code passes at every stage. A stable value must eventually be a genuine success, and any permanent code bounds all $J_n$, even before it enters the search. Thus the limit is the least permanent code whenever one exists.

For $s<=1$ the code $3$ gives powers of two and always passes. For $j>=1$ use indices $ceil(j/r)$ at $r>0$, $floor(j/s)$ at $r<0$ and $j$ at $r=0$. They increase strictly and give the recurrent values $j,-j,0$, respectively.

Let $s>1$. Since $L>1$ eventually, a symbol $q$ is allowed forever if and only if
$ q <= m s + c <= q+1 quad "for some integer" quad 1<=m<=q. $
For necessity, one of the finitely many multipliers works at arbitrarily high precision. Take the limit. Sufficiency follows from $L<=s<=U$.

#thm[From a subsequence to a code.] If $r in S$, the magnitudes $q_i$ of its recurrent values are recurrent by the common sign. Since $m mapsto abs(floor(m r))$ increases strictly from zero, they are strictly increasing positive integers at least as large as their multipliers. They satisfy the displayed window.

Take their least real recurrence order $d$. The leading matrix $G=(q_(i+k))_(i,k<d)$ is invertible. Otherwise a nonzero combination of the first $d$ shifts vanishes in its first $d$ places. The combination obeys the same recurrence, so vanishes everywhere. Solving at the last nonzero coefficient contradicts minimality, since $q_0>0$. Thus
$ j=sum_(i=0)^(2d-1)2^(q_i-1) $
recovers the unique coefficients and all terms, hence passes forever.

#thm[From a code to a subsequence.] A permanent code generates a single increasing recurrent integer sequence, since its system is fixed and every finite part is checked. Each term satisfies the window. For irrational $r$ both inequalities are strict and the floors at these multipliers are $q$ for $r>0$ and $-q$ for $r<0$. Increasing magnitudes force increasing indices. For rational $r=p/h$, $h>0$, the indices $h,2h,dots$ give $p,2p,dots$ irrespective of endpoints. #endpf

#thm[Bit cost.] For $n>=1$ write $H=1+floor(log_2 n)$. Seeds have $2d<=H$ entries at most $H$. The augmented minors are bounded by $d! H^d$. As in Section 3, elimination has polynomial bit cost. Using these minors as integer numerators and a common denominator, each step adds at most $O(d log(H+1))$ bits before rejection. There are at most $n$ trials of $n$ steps each.

#pg[1.  A second criterion by finite matrices]

The preceding proof is sufficient for Problem 23. We now give a second test which can find short recurrences at much lower precisions. It uses bounds on the first term and on growth, dispensing with the encoding of bit positions.

#thm[Theorem 1.] From the sign and the integer part of $abs(r)$ and its first $n$ fractional bits, compute the integer $C_n$ below. Then $C_n$ is nondecreasing and
$ r in S quad <==> quad sup_(n >= 0) C_n < infinity quad <==> quad C_n "is eventually constant". $
The input contains no proposed subsequence, order or coefficients. Section 3 gives a polynomial-time version. No finite plateau by itself decides the question.

== The finite matrix test
Set $s=abs(r)$ and $c=1$ if $r<0$, $c=0$ otherwise. Write $z=floor(2^n s)$, $L=z/2^n$ and $U=(z+1)/2^n$. Call a positive integer $q$ #emph[allowed] if $L<=1$ or there exists an integer $1<=m<=q$ with
$ q <= m U + c, quad m L+c <= q+1. #h(14pt) (1) $
When $L>1$ the lower and upper bounds for $m$ are just
$ max(1,ceil(((q-c)2^n)/(z+1))), quad min(q,floor(((q+1-c)2^n)/z)). $

For integers $0<=B,d<n$, consider all blocks of $n+d$ allowed symbols $q_0,dots,q_(n+d-1)$ satisfying
$ q_i <= B^(i+1), quad q_i < q_(i+1) <= B q_i $
whenever the entries exist. The pair $(B,d)$ passes if some block has
$ det(H^top H)=0, quad H=(q_(i+j))_(0<=i<n space","space 0<=j<=d). #h(14pt) (2) $
Take $C_n$ to be the least of $n$ and all $max(B,d)$ for passing pairs. In particular $C_0=0$. Every loop is finite and every comparison can be made on integers.

== Scope of the answer
All real algebraic numbers belong to $S$. They are exactly the slopes for which the indices and values can both be recurrent. Outside $[-1,1]$ the full set $S$ has measure zero, yet it has Hausdorff dimension one in every open interval there. Even among Liouville numbers both answers occur. Sections 4–9 give proofs and examples.

== How to read the two tests
The integer $J_n$ records the first successful seed in a fixed order. Its limit determines actual indices, as shown in Section 10. The score $C_n$ measures the growth and order required by a block. Its smaller values can be easier to inspect, but the block giving the minimum may change completely between two levels. This is why the next proof passes to a single infinite path.

Both tests use only a finite prefix at each step. The classification concerns the entire stream of results. Section 11 describes the possible least orders of a witness, including what can change when $r$ is replaced by $-r$.

#pg[2.  Proof of the criterion]

#thm[One pair.] For the argument, allow any fixed $B,d>=0$ at every level, using the same block and matrix rules. A passing block restricts to one at each smaller level. Indeed, the dyadic cells are nested, so an allowed symbol stays allowed when precision drops. A nonzero kernel vector for $H^top H$ also annihilates $H$, since $a^top H^top H a = norm(H a)^2$. Deleting final rows preserves that vector.

Thus $C_n$ is nondecreasing. If a pair costs at least the earlier level, the fallback already costs no more. If $C_n<=k$ for every $n$, one of the finitely many pairs $0<=B,d<=k$ must pass arbitrarily far out, hence at every level. Conversely such a pair bounds all scores by $max(B,d)$.

#thm[One sequence.] For this pair, form a tree of passing blocks joined by prefix restriction. Attach a common root. Each level is finite and nonempty. At every step a child with descendants arbitrarily far away exists by finite branching. Following such children gives a sequence $q$ whose terms are allowed at every precision.

Along the path, the nullspaces of the successive strips $H$ decrease in $RR^(d+1)$. Each is nonzero. A strict decrease lowers dimension, so they eventually coincide. A common nonzero vector $a$ gives
$ sum_(j=0)^d a_j q_(i+j)=0 quad (i>=0). $
Solve for the last nonzero coefficient. Its index is positive because the symbols are positive. This gives a recurrence, even if some trailing coordinates of $a$ vanish.

#thm[One multiplier per term.] Suppose $s>1$. Eventually $L>1$. A given $q$ survives every level exactly when
$ q <= m s + c <= q+1 quad "for some integer" quad 1<=m<=q. #h(14pt) (3) $
Indeed some multiplier works at arbitrarily high precision, since there are only $q$ choices. Pass to the limit in (1). The converse follows from $L<=s<=U$.

If $r$ is irrational, (3) is strict at both ends. The corresponding floor equals $q$ for positive $r$ and $-q$ for negative $r$. The map $m mapsto abs(floor(m r))$ increases strictly, so the multipliers increase. If $r=p/h$ is rational, $h>0$, the indices $h,2h,dots$ already give a recurrent progression, irrespective of closed endpoints.

#thm[Reverse implication.] For $s>1$, the magnitudes of recurrent values are increasing, satisfy (3), and are recurrent by the common sign. Each magnitude is at least its multiplier because $s>1$. Once the recurrence applies, the next term is at most the preceding term times the sum of the absolute coefficients. Choose $B$ large enough also for the first term and initial ratios. Every prefix then passes at the recurrence order.

#thm[Small slopes.] For $0<r<=1$ take indices $ceil(j/r)$ giving $j$, and for $-1<=r<0$ take $floor(j/s)$ giving $-j$, for $j>=1$. At zero the values vanish. The displayed index sequences increase strictly because $1/s>=1$ when $s>0$. In all these cases every symbol is allowed and $q_i=i+1$ works with $B=d=2$. #endpf

#pg[3.  Finite computation]

== Why the coefficient field makes no difference
Suppose an integer sequence $u$ satisfies a real recurrence of order $d$. Write $v_i=(u_i,dots,u_(i+d-1))$. The groups generated by $v_0,dots,v_(n-1)$ eventually stabilize since $ZZ^d$ is Noetherian. Hence $v_n=sum_(i<n)c_i v_i$ for some integers $c_i$. The shift of $u$ by $n$ and this same combination of earlier shifts agree on their first $d$ terms. Both satisfy the given recurrence, so they agree everywhere. This is a monic integer recurrence. The zero sequence can always use order one.

For complex coefficients take real parts. To require a nonzero coefficient on the oldest term, remove initial zero coefficients and pass to a tail. An eventually zero sequence can use its zero tail.

== Learning a block from its initial entries
#thm[Proposition 2.] For any fixed integer $k>=0$, the test $C_n<=k$ takes polynomial time in $n$ and the bit length of $z$.

If $n<=k$, accept. Otherwise set $B=k$ and try orders at most $k$. A singular strip gives a rational relation by elimination. If the last nonzero coordinate has index $t<d$, keep just the first $n+t$ entries. They obey a monic rational recurrence of order $t$ for $n$ steps.

Take the least possible positive order $t$ and extend the word indefinitely using the relation, ignoring all further digit and size tests. Its leading $t times t$ Hankel matrix is invertible. Otherwise a nonzero relation of smaller order holds on the first $t$ rows. The discrepancy sequence of that relation is a combination of shifts of the extension. It too satisfies the order-$t$ recurrence, so $t$ initial zeros force it to vanish identically. Truncation contradicts minimality.

Enumerate initial blocks of length $2t$ and solve each invertible leading system. Continue to $n+t$ terms, rejecting nonintegers, failed bounds and disallowed symbols. This also suffices, since each successful continuation gives (2). #endpf

== A single polynomial-time score
Set $0^0=1$ and put
$ K(n)=max{0<=k<=n : k^(k(2k+1)) <= (n+1)^2}, quad D_n=min(C_n,K(n)+1). $
The cap is nondecreasing and unbounded, so $D_n$ stabilizes exactly on $S$. Test only budgets $k<= K(n)$ below $n$. At each order $t<=k$ there are at most $k^(t(2t+1)) <= (n+1)^2$ seeds by the power bounds. Exact elimination has polynomial bit cost. Its reduced entries are ratios of minors, bounded in numerator and denominator by $t! k^(2t^2)$. Stored terms use $O((n+t) log(k+1))$ bits. This proves a uniform polynomial bound, including unsuccessful continuations.

== A change of witness
For $r=phi=(1+sqrt(5))/2$, at $n=8$ the block $1,3,9,dots,3^8$ passes. At $n=9$ the term $81$ fails (1). The sequence $1,3,8,21,dots$ of even-indexed Fibonacci numbers works at every level, since $floor(phi F_(2j-1))=F_(2j)$ for $j>=1$ by Binet's formula #link("https://doi.org/10.1023/A:1009776709280")[\[2\]].

#pg[4.  When the indices are recurrent too]

#thm[Theorem 3.] There are strictly increasing positive integer indices $m_j$ such that both $m_j$ and $u_j=floor(m_j r)$ are recurrent if and only if $r$ is real algebraic. They can then satisfy a common monic integer recurrence of order at most $[QQ(r) : QQ]+1$.

== Necessity
The generating functions $F$ of $m_j$ and $G$ of $u_j$, starting at $j=0$, are rational over $QQ$ by Section 3. Multiply each series by its reversed characteristic polynomial to see this. The coefficients of $r F-G$ belong to $[0,1)$, so the difference is analytic in the open unit disk.

If $F$ has a pole $rho$ in that disk, its highest polar coefficient is nonzero and algebraic. At the same order the Laurent coefficient of $G$ equals $r$ times that coefficient. It too is algebraic, proving the claim. The cancellation follows by clearing denominators in the power series identity. If $F$ has no such pole, neither does $G$. Since $m_j>=j+1$, for $0<t<1$ we have
$ F(t) >= (1-t)^(-2), quad 0 <= r F(t)-G(t) <= (1-t)^(-1). $
Thus $G(t)/F(t) -> r$ as $t$ increases to one. This finite limit is rational.

== Sufficiency
Rational slopes use multiples of a denominator. Otherwise choose $D in ZZ_(>0)$ making $theta=D r$ an algebraic integer. The absolute leading coefficient of a primitive minimal polynomial suffices. Number the embeddings of $QQ(theta)$ from $1$ to $e$ with the given real one first, writing $x_i$ for the image of $x$.

Choose $beta in ZZ[theta]$ with $beta_1>1$ and $abs(beta_i)<1$ for $i>1$. Here is a construction. Interpolate the real-coefficient polynomial
$ P(X)=product_(i=2)^e (X-theta_i)/(theta_1-theta_i). $
Arbitrarily large integer multiples of its coefficient vector come within any prescribed distance of the integer lattice. Partition the unit cube into finitely many small boxes and subtract two multiples with fractional parts in the same box and indices far apart. Round such a multiple of $P$ to $Q in ZZ[X]$. The evaluations change by less than $1/2$ at all $theta_i$ if the boxes are sufficiently small. Take $beta=Q(theta)$.

Let $"Tr"$ be the field trace. The integer sequences
$ m_j=D "Tr"(beta^j)+1, quad u_j="Tr"(theta beta^j)+floor(r) $
satisfy the common polynomial $(X-1) product_i (X-beta_i)$ by diagonalizing multiplication on the power basis. The estimate $m_j=D beta_1^j +1+o(1)$ gives eventual strict increase, and
$ m_j r-u_j = {r} + sum_(i=2)^e (D r-theta_i) beta_i^j -> {r} in (0,1). $
Here $lr(\{r\})=r-floor(r)$. Discarding a finite prefix now gives the desired floors. #endpf

#pg[5.  Why bounded error forces algebraicity]

The following alternative to the pole argument also explains the formal proof. It needs no sign assumption on the values and no monotonicity assumption on the indices.

#thm[Bounded-error lemma.] Let $x,y$ be integer sequences satisfying constant-coefficient recurrences. If $x$ is unbounded and $r x-y$ is bounded, then $r$ is algebraic.

Work over the field $A$ of algebraic numbers in $CC$. Let $T$ be shift by one and write $Delta_a=T-a I$. By Section 3 the two sequences have a common nonzero annihilating polynomial $P$ over $A$, for example the product of the two characteristic polynomials.

Suppose $r$ is transcendental. We show by induction on $deg P$ that $x$ must be bounded, allowing arbitrary $A$-valued sequences $x,y$ in the induction. The constant case is immediate. Write $P=(X-a)Q$. The sequences $Delta_a x,Delta_a y$ are annihilated by $Q$, and their residual is still bounded. Thus $Delta_a x$ is bounded. Put $e=r x-y$.

#thm[Contracting root.] If $abs(a)<1$, the inequality
$ abs(x_(n+1)) <= abs(a) abs(x_n) + M, quad M = sup_n abs((Delta_a x)_n), $
bounds every term by $max(abs(x_0),M/(1-abs(a)))$.

#thm[Expanding root.] If $abs(a)>1$, the sequence $Q(T)e$ is both bounded and geometric of ratio $a$. It vanishes. As $r$ is transcendental, $r Q(T)x=Q(T)y$ implies that both sides vanish termwise. Use induction with $Q$.

#thm[Unit-modulus root.] Let $abs(a)=1$. If $Q$ is constant, $x$ is geometric and bounded. Otherwise factor $Q=(X-b)V$. If $b!=a$, the same induction shows $Delta_b x$ is bounded. Subtract the two bounded differences to obtain a nonzero constant times $x$.

When $b=a$, the bounded sequence $h=V(T)e$ satisfies $Delta_a^2 h=0$. Write $w=Delta_a h$. Then $w_n=a^n w_0$, and summation gives
$ h_(n+1)=a^(n+1) h_0+(n+1)a^n w_0. $
The second term is bounded only if $w_0=0$. Thus $Q(T)e=0$. As in the expanding case, induction with $Q$ finishes the proof. #endpf

== Example in degree three
For $r=root(3,2)$ take $beta=1+r+r^2=1/(r-1)$. The traces $T_j="Tr"(beta^j)$ start with $3,3,15$ and satisfy $T_(j+3)=3T_(j+2)+3T_(j+1)+T_j$. For $j>=6$,
$ floor((T_j+1)r)=T_j+T_(j-1)+1. $
Indeed $r beta^j=beta^j+beta^(j-1)$. The two other conjugates of $beta$ have modulus $beta^(-1/2)<3^(-1/2)$. The error from the limit in Section 4 is at most $(16/3) 3^(-j/2)<=16/81$, using $5/4<r<4/3$. The first index is $3244$, with value $4087$.

#pg[6.  A criterion with doubling symbols]

Write $C_n^times$ for the score with the extra restriction $q_(i+1)>=2q_i$. We keep the upper bound $q_(i+1)<=B q_i$. All the finite computations of Section 3, including the cap, apply with this added condition.

#thm[Theorem 4.] Boundedness of $C_n^times$ characterizes $S$. For every fixed budget $k$, sign and interval $[a,b] subset (1,infinity)$, only
$ O_(a,b,k) (2^((1-delta)n)) $
of the length-$2^(-n)$ dyadic cells meeting $[a,b]$ can have $C_n^times<=k$, where $delta=delta(a,b,k)>0$. Section 7 gives an explicit choice.

== Extracting a doubling subsequence
A doubling witness suffices by Theorem 1. For $s<=1$ the blocks $q_i=2^i$ are allowed. For $r=p/h$ with $h>0$ and $s>1$, take indices $h 2^i$ and magnitudes $abs(p) 2^i$.

Now take irrational $r in S$ with $s>1$. The increasing magnitudes $u_i$ of a recurrent subsequence satisfy a monic integer recurrence by Section 3. Partial fractions of their rational generating function give, after a finite prefix,
$ u_i=sum_lambda P_lambda (i) lambda^i. $
The distinct nonzero $lambda$ are algebraic integers. Their reciprocals are the poles after cancellation. The denominator over $QQ$ thus includes all conjugates of each pole. Write $rho=max abs(lambda)$. Unboundedness excludes $rho<1$.

If $rho=1$, every root is a root of unity. The monic polynomials formed from the powers of exponent $m$ of the conjugates of any root have integer coefficients by symmetry, uniformly bounded in $m$. Only finitely many such polynomials occur. Two powers of the nonzero root therefore agree.

On a progression of step a common period, $u_i$ is eventually a nonconstant polynomial in the running index, with rational coefficients by interpolation. Put $t=1/s$. By Weyl's theorem \[4\], $(u_i-c)t$ on this progression is equidistributed modulo one, since its leading coefficient is irrational. Yet (3) requires the interval $[(u_i-c)t,(u_i+1-c)t]$ to meet $ZZ$, forbidding fractional parts in $(0,1-t)$. Thus $rho>1$.

Let $h$ be the largest degree at modulus $rho$. For suitable positive $A,D$ and all large $i$,
$ A i^h rho^i <= u_i <= D i^h rho^i. $
For the lower bound use the $v$ leading roots. The vector of $v$ successive terms starting at $i$, divided by $i^h rho^i$, is their invertible Vandermonde matrix times the vector of leading coefficients rotated by $(lambda/rho)^i$, up to $o(1)$. Its norm is bounded below. Monotonicity bounds the last term from below, and shifting back proves the estimate. The upper bound is immediate. Choose $L$ with $A rho^L>=2D$. A late tail of step $L$ doubles and is still recurrent by the expansion. Its ratios are bounded as in Section 2. #endpf

#pg[7.  Counting the surviving prefixes]

Take $k>=2$, as smaller budgets fail at large levels. Enlarge the interval a little to $[a_0,b_0] subset (1,infinity)$. Choose an integer $ell>0$ and set
$ eta=1-1/a_0, quad D=4b_0^2+k+2, quad 2^ell >= (16 k D)/eta. $

Fix a sufficiently large $n>k$ so that $L>1$ on the cells of interest. By the least-order argument of Section 3, at most $sum_(d=1)^k k^(d(2d+1))$ seeds need be considered. Each determines its whole continuation independently of the digits. Fix one continued block satisfying the integrality and growth conditions.

== Excluding a whole dyadic descendant
Let $I subset [a_0,b_0]$ be a dyadic parent of length $l$ with $2^(ell-n)<= l <= 1$. Take the first term $q$ at least $D/l$. It exists because $q_(n-1)>=2^(n-1)$. The first term is at most $k<D/l$, so $q<=k D/l$.

Write $p=q-c$ and $T=1/I$ in the reciprocal coordinate $t=1/s$. We have $abs(T)>= l/b_0^2$, so $p T$ has length at least $(D-1)/b_0^2>4$. Choose an interval inside $T$ on which, for one integer $j$,
$ j+eta/4 <= p t <= j+eta/2. $
Since $t<=1-eta$, the distance of $[p t,(p+1)t]$ from $ZZ$ is at least $eta/4$. But if (1) holds for the level-$n$ cell containing $s$, that distance is at most
$ m t 2^(-n) <= q 2^(-n) <= eta/16. $
Indeed $p <= m U$ and $m L <= p+1$ imply $p t <= m + m t 2^(-n)$ and $(p+1)t >= m - m t 2^(-n)$. Enlarging the interval by that amount on both sides includes $m$. Thus the entire selected interval excludes the block.

Back in the $s$ coordinate its length is at least $eta/(4p)>=eta l/(4 k D)$, enough for a full dyadic descendant $ell$ levels down. Each such step leaves at most $2^ell-1$ descendants. Start with a fixed finite dyadic cover of $[a,b]$ inside the enlarged interval and iterate, allowing a final incomplete group of levels. The number of seeds does not depend on $n$. This proves Theorem 4 with
$ delta=1-(log_2 (2^ell-1))/ell >0. $

== Why fixed budgets matter
For each fixed $k$, the total length left at level $n$ is $O(2^(-delta n))$. Taking the countable union over $k$ and compact intervals exhausts the special slopes with $abs(r)>1$. They have Lebesgue measure zero. There is no single saving $delta>0$ for the union, as the dimension calculation on the next page shows. #endpf

#pg[8.  Size and topological complexity]

#thm[Theorem 5.] The set $S$ is a countable union of closed sets. Within any open interval contained in $abs(r)>1$, it is dense, meagre, null, of Hausdorff dimension one, and $F_sigma$-complete under continuous reductions from Cantor space.

== Countably many closed pieces
Use the countable collection of strictly increasing positive integer sequences given by integer recurrences and initial data. For each, take the slopes with $s<=1$ or with (3) holding at every term. The set is closed. For fixed $q$ the multiplier ranges over a finite set, the inequalities are closed on each half-line, and $[-1,1]$ is included. By Sections 2 and 3 the union is exactly $S$. Section 7 gives nullity outside $[-1,1]$, so each piece has empty interior there. The rationals give density. In particular the total Lebesgue measure of $S$ is exactly two.

== Full dimension already for geometric subsequences
Fix a closed interval $J subset (0,1)$ of positive length in the reciprocal coordinate $t=1/s$, and set $A=min J$. The map $t mapsto plus.minus 1/t$ for either fixed sign is bi-Lipschitz there. For a large integer base $b$, choose a finite prefix whose closed base-$b$ cylinder lies inside $J$. Put $M=floor(A b/2)$.

For positive slopes allow only the digits $b-M,dots,b-1$ thereafter. At each irrational point produced, $1-t < {b^j t} < 1$ for all large $j$. Consequently $m_j=ceil(b^j t)$ gives $floor(m_j/t)=b^j$. For negative slopes use digits $0,dots,M-1$. Then $0<{b^j t}<t$ and $m_j=floor(b^j t)$ gives $floor(-m_j/t)=-b^j$. The indices eventually increase strictly.

After $h$ free digits there are $M^h$ intervals of length a constant times $b^(-h)$. This gives dimension at most $log M/log b$. For the reverse inequality put equal mass on the branches. An interval of the stated length meets at most three cylinders of mass $M^(-h)$. Comparing arbitrary lengths with adjacent scales and summing over any cover gives the lower bound. Removing countably many rationals does not change positive dimension. Letting $b$ grow proves the assertion.

== A sharp complexity statement
In the given interval let $E_j$ be increasing finite unions of the closed pieces exhausting $S$. Start from a compact subinterval with rational center. At step $j$, use two compact children of positive length, at most half the parent's, with rational centers. The zero child keeps the parent center. The one child avoids $E_j$ by nowhere density. The limit map is continuous. Eventually zero streams land at rational centers. Infinitely many ones avoid every $E_j$.

Every $F_sigma$ subset of Cantor space reduces to eventually zero streams. Write it as a union of increasing closed sets $F_j$. At step $n$, record the least $j<=n$ whose set meets the length-$n$ cylinder, defaulting to $n+1$. This record increases weakly and stabilizes exactly on the union. Output a one whenever it changes. #endpf

#pg[9.  An explicit slope outside the class]

One can directly compute a nonspecial Liouville number. This separates two kinds of examples that algebraicity alone cannot distinguish.

== Removing every candidate
Start with $I=[1/2,3/4]$ in the reciprocal variable $t$. List the triples consisting of an order $d>=1$, a positive integer initial $d$-tuple, and an integer coefficient $d$-tuple, oldest term first. Order them by maximum height, including $d$ and absolute coefficient values, then by order and lexicographically. Skip initial tuples that fail to double.

For each remaining entry, generate its sequence until doubling fails or a term $q>=4/abs(I)$ is reached. Check doubling also on the step reaching this threshold. A failure discards the entry. Otherwise write $I=[u,v]$ and $h=ceil(q u)$. At successful cut number $j$, beginning with one, replace $I$ by the closed interval of center and radius
$ (8h+1)/(8q), quad (8q)^(-(j+2)). $
Indeed $[h,h+1] subset q I$. The new interval lies inside the old one. On it $q t$ differs from $h+1/8$ by less than $1/16$, and $t<=3/4$. Thus
$ h < q t < (q+1)t < h+1. $
This excludes the symbol $q$ by (3). Processing any entry takes finite time. Infinitely many succeed, for instance all the sequences $a 2^i$ with $a$ a positive integer.

The nested intervals shrink effectively to a unique real $t$. If $1/t$ were special, Section 6 would give a recurrent doubling witness. By Section 3 it would occur in the enumeration, and one of its terms would have been excluded. Therefore $1/t$ is nonspecial and irrational. The first digits, certified by rational bounds, are
$ 1.96923250277519470378702937231735535188923914151475 dots $

== Why this number is Liouville
The approximants $8q/(8h+1)$ to $1/t$ have error at most $4(8q)^(-(j+2))$ by the derivative bound for inversion. Their reduced denominators are at most $8q$ and unbounded, so the approximation exponents are unbounded.

For comparison, take $t'=1-sum_(j>=0)4^(-(j+1)!)$. This is the positive example from \[3\]. Its base-four digits are threes with a two at factorial positions. Hence $t'>1/2$ and $lr(\{4^k t'\})>=1/2>1-t'$ for each $k>=0$. The indices $ceil(4^k t')$ give powers of four at slope $1/t'$. Nonperiodicity gives irrationality. Truncation after position $(j+1)!$ gives denominator at most $4^((j+1)!)$ and error at most $2 dot 4^(-(j+2)!)$, again giving Liouville approximation after inversion.

#pg[10.  Recovering indices and reading the limit]

== A witness even at a rational endpoint
A permanent code need not produce actual floor magnitudes at every term. When $s>1$, decode its word $q_i$ and set
$ f_i=floor((q_i+1/2-c)/s+1/2), quad m_k=f_(2k). $
By (3) the quantity before rounding differs from its multiplier by at most $1/(2s)<1/2$, so $f_i$ is that unique positive multiplier. Adjacent windows can share an endpoint. The gap $q_(2k+2)>=q_(2k)+2$ ensures $m_(k+1)>m_k$.

Put $z_i="sgn"(r) q_i$ and $e_i=f_i r-z_i in [0,1]$. The floor is $z_i+floor(e_i)$. If $e_t=1$ for some $t$, write $Z=f_t r=z_t+1 in ZZ$ with $Z!=0$. Whenever $z_j-z_i=h Z$ for an integer $h$, we have
$ e_j-e_i=(f_j-f_i-h f_t)r. $
Its magnitude is at most one. Since $s>1$ it vanishes, so $floor(e_i)$ is a function of the residue of $z_i$ modulo $abs(Z)$. A monic integer recurrence on $z_i$ gives finitely many residue windows with deterministic successor. The correction is therefore eventually periodic. If no $e_t=1$, it vanishes throughout.

The sum is recurrent and so is its even subsequence. Indeed both summands have finite-dimensional shift spans. The shifts of the even subsequence are restrictions of even shifts, so their span is finite-dimensional too. This gives the actual indices $m_k$ without having to decide rationality. For example, at $r=2$ the least permanent code $3$ yields the word $1,2,4,8,dots$. Both initial cells pick multiplier one. The formula gives indices $1,2,8,32,dots$ and floors $2,4,16,64,dots$.

== How sharp is the stabilization criterion?
Write a one whenever $J_n$ increases and a zero at other steps. Membership in $S$ is equivalent to this stream having only finitely many ones. The converse holds with considerable control over the slope.

#thm[Theorem 6.] Fix either sign and a closed dyadic cell of magnitudes in $(1,b)$ for an integer $b>=2$. There is a map from binary streams to Liouville slopes of that sign with magnitude in the cell. Finitely many ones give a geometric subsequence of ratio $b$. Infinitely many ones exclude every order. The first $N$ bits determine $N$ new digits beyond the given cell, in time polynomial in $N$.

The #link(repo + "/blob/main/REDUCTION.md")[proof and algorithm] choose a Liouville center with the desired ratio, then use each one to remove the next possible recurrence in a subinterval. They also show why no total algorithm can decide membership for all programs promised to compute digits in polynomial time.

At any finite precision with $abs(r)>1$, the open interval of magnitudes $(abs(r),U)$ is nonempty. Take a smaller dyadic cell inside it, keep the original sign and use constant zero and constant one streams. The two resulting Liouville numbers have opposite answers despite agreeing at every precision observed so far.

#pg[11.  What the order can tell us]

The following results are proved in the linked companion notes. The order of the values alone and the order of a common recurrence on indices and values give different classifications.

== Common order and prescribed coefficients
#thm[Theorem 7.] For real algebraic $r$ of degree $e$, the least positive order of a single law on both indices and values equals one for rationals. For irrationals it is $e$ if $QQ(r)$ has a second real embedding and $e+1$ otherwise. In particular $root(3,2)$ requires order four in this question.

#thm[Theorem 8.] For integer coefficients $c_j$ in the convention on the first page, put $W=max(sum_j max(c_j,0),1+sum_j max(-c_j,0))$. If $abs(r)>=W$, any witnessing indices satisfy the same law as the values. Indeed, with errors $e_i=m_i r-u_i in [0,1)$,
$ r(m_(i+d)-sum_j c_j m_(i+j))=e_(i+d)-sum_j c_j e_(i+j) $
has magnitude strictly below $W$. Its integer factor on the left must vanish.

In particular, at $abs(r)>=b$ a geometric subsequence with integer ratio $b>=2$ exists exactly for rational slopes. In $1<abs(r)<b$ this class has positive dimension on every open interval. See #link(repo + "/blob/main/ORDERS.md")[Orders and coefficients], including a formula for the exact local dimension in Proposition 9.

== No finite list of orders suffices
On $abs(r)>1$ let $nu(r)$ be the least order of a subsequence of the floor values alone, using $infinity$ if there is none.

#thm[Theorem 10.] In every open interval in this region the set $nu(r)=k$ has Hausdorff dimension one for each positive integer $k$. The set $nu(r)<=k$ is $F_sigma$-complete there. For $k>=2$ the exact layer is complete for differences of two $F_sigma$ sets. See the #link(repo + "/blob/main/LAYERS.md")[construction by sums of powers].

#thm[Theorem 11.] Membership is invariant under negation. For positive integers $k,l$ the pair $(nu(r),nu(-r))=(k,l)$ occurs precisely when $abs(k-l)<=1$. Each possible pair occurs on a set of dimension one in every such interval. The upper bound on the gap follows from $floor(-m r)=-floor(m r)-1$ for irrational slopes. The #link(repo + "/blob/main/SIGNS.md")[matching constructions] exclude all lower orders simultaneously.

#thm[Theorem 12.] The class $nu(r)<=k$ also has an #link(repo + "/blob/main/SPECTRAL.md")[orbit description]. A finite algebraic test selects integer matrices $A$ of size at most $k$ and vectors $v$. For $x=-1/r$ the condition is that some selected orbit $A^n(v x)$ modulo one stays in the closed first-coordinate arc from $0$ to $abs(x)$ for every $n>=0$.

#pg[12.  Verification and sources]

== A second proof of nullity
The formal proof bypasses the growth estimate and Weyl's theorem. Fix one increasing word from Section 8, let $s=abs(r)>1$ be in its closed piece, and set $epsilon=(s-1)/4$. For a symbol $q$ choose a multiplier $m$ as in (3). Beyond $s$ consider the closed interval of magnitudes $y$ defined by
$ q+1+epsilon <= m y+c <= q+1+3epsilon. $
Keep the sign of $r$. Multipliers at least $m$ overshoot the window. Every smaller multiplier undershoots it, since $y>s=1+4epsilon$. This interval has radius $epsilon/m$ and its center is at distance at most $(1+2epsilon)/m$ from the original point.

The multipliers tend to infinity as $q$ grows. These shrinking balls have empty intersection with the piece, but a fixed dilation about their centers covers the given point. At almost every point in the piece the proportions on all such balls must tend to one by the off-center Lebesgue density theorem, applied simultaneously to all integer dilation factors. Hence the outer part is null. The two endpoints have measure zero.

== What is machine checked
The #link(repo)[Lean development and reproducible programs] include a direct statement of the problem in #link(repo + "/blob/main/SpecialNumbers/Answer.lean")[Answer.lean] and #link(repo + "/blob/main/SpecialNumbers/Selection.lean")[Selection.lean]. Lean verifies both least-code criteria, index recovery, Theorem 1 and the capped version, equality of the two finite tests in Section 3, Theorems 3 and 5 including the degree bound, dimension and completeness, the continuous form of Theorem 6, and Theorems 8, 10 and 11. The trace construction uses a unit contracting away from the chosen real place. The formal converse follows Section 5.

The time bounds, Theorem 4, explicit diagonal example, effective form of Theorem 6, Theorems 7 and 12 and Proposition 9 use ordinary proofs. For the #link(repo + "/blob/main/VERIFY.md")[verification guide] and #link(repo + "/blob/main/SOURCES.md")[extended references] see the repository. Run #raw("bash scripts/verify.sh --all") there with the pinned Lean toolchain and Python 3.

== References
#block[
#set text(size: 10.75pt)
#set par(leading: 0.57em, spacing: 0.76em)
\[1\] C. Kimberling. #link("https://faculty.evansville.edu/ck6/integer/unsolved.html")[Unsolved Problems and Rewards], problem 23, “Special Numbers.” Problem statement and offer checked on 12 December 2026 (UTC).

\[2\] K. B. Stolarsky. #link("https://doi.org/10.1023/A:1009776709280")[Fourth Order Linearly Recurrent Wythoff Pairs]. #emph[The Ramanujan Journal] *2* (1998), 441–448, especially equation (1.1).

\[3\] Arithmetica4 contributors. #link("https://github.com/nil-commits/Arithmetica4/blob/f1bc0c6b6734e0b470fd164f4b4c5abad058429e/RHDirect/PPL034_Main.lean")[PPL 034, Kimberling Open Problem 23]. Lean source, November 2026. Sections 3–5 give partial cases, geometric examples and tests for a specified recurrence.

\[4\] H. Weyl. #link("https://doi.org/10.1007/BF01475864")[Über die Gleichverteilung von Zahlen mod. Eins]. #emph[Mathematische Annalen] *77* (1916), 313–352. See also T. Tao, #link("https://terrytao.wordpress.com/2010/03/28/254b-notes-1-equidistribution-of-polynomial-sequences-in-torii/")[254B, Notes 1], Corollary 6 (2010).

#text(fill: muted)[*Provenance.* OpenAI Codex developed the arguments, formalization, programs and text. This is a public mathematical note. It has no journal or prize adjudication.]
]
