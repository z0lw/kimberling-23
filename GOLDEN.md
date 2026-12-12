# Two limits evaluated exactly

For the [least-code test](SHORT.md), a long record of equal values need not imply permanence. Here are two examples where we can prove the exact stabilization point. Write $\varphi=(1+\sqrt5)/2$, and let $F_0=0,F_1=1,F_{n+2}=F_{n+1}+F_n$.

| Slope | Least permanent code $j$ | Seed | First $n$ after which $J_n$ stays constant |
|:--|--:|:--|--:|
| $\varphi$ | 1,048,709 | $1,3,8,21$ | 1,048,708 |
| $-\varphi$ | 4,211,288 | $4,5,7,10,15,23$ | 4,211,287 |

In fact $J_n=\min(n+1,j)$ for every $n\ge64$ in the respective row. Both rows combine an infinite argument for the indicated seed with a finite, exhaustive exclusion of smaller codes. There is no need to run the search at a million-bit precision.

## Why the two seeds work forever

The identity
```math
 \varphi F_n-F_{n+1}=-(1-\varphi)^n
```
follows by induction from $\varphi^2=\varphi+1$. In particular
```math
 \lfloor \varphi F_{2i+1}\rfloor=F_{2i+2},\qquad
 \lfloor-\varphi(F_{i+2}+1)\rfloor=-(F_{i+3}+2).
```
The first discrepancy lies strictly between zero and one. For the second it is $2-\varphi+(1-\varphi)^{i+2}$, positive and at most $2(2-\varphi)\lt1$. The two magnitude sequences satisfy respectively
```math
 q_{i+2}=-q_i+3q_{i+1},\qquad q_{i+3}=-q_i+2q_{i+2}.
```
For the second relation one can multiply the Fibonacci polynomial by $X-1$. The leading Hankel determinants are $-1$ and $2$, respectively. Thus the codes of the displayed seeds recover the entire sequences and pass at all precisions. The positive example itself is classical, see [Sources](SOURCES.md).

The Lean theorems [`Golden.plus_forever` and `Golden.minus_forever`](SpecialNumbers/Golden.lean) prove the infinite assertions, including the exact code numbers. The latter example also has an order-two witness
```math
 \lfloor-\varphi F_{2i+2}\rfloor=-F_{2i+3}
```
by the same identity. The theorem `Golden.minus_two` verifies the order bound. Thus **minimizing the code does not minimize the order**. The width-three code generates a word that cannot satisfy a second-order relation, since its leading $3\times3$ Hankel matrix is nonsingular. The existence of an order-two witness by itself says nothing about possible order-one witnesses.

## Why nothing smaller can work

At $n=64$ the magnitude prefix is $z=29847458893032750101$, certified by
```math
 0\le 2z-2^{64},\qquad
 (2z-2^{64})^2\le 5\cdot 2^{128}<(2z+2-2^{64})^2.
```
Take as upper bound $j$ the code in the relevant row. Every code through $j$ uses positions at most the bit length of $j$. All its positions must be allowed at this precision. The surviving positions in these ranges are

* for $\varphi$, $1,3,4,6,8,9,11,12,14,16,17,19,21$,
* for $-\varphi$, $2,4,5,7,9,10,12,13,15,17,18,20,22,23$.

Take every nonempty subset of even size whose code is at most $j$. There are 2,057 and 4,247 candidates, respectively. Test the full 64-term continuation for each surviving seed, rejecting at the first failure if desired. Exactly the code $j$ survives in each case.

The finite assertion uses [a reproducible exact computation](scripts/golden.py). One enumeration uses combinations of the retained positions and the other iterates over all submasks. The two tests use exact rational elimination and integer Cramer determinants by Laplace expansion, with separate implementations of the interval comparisons. This part is checked by Python. The infinite part above is independently proved in Lean.

By nesting, no smaller code can pass at any later precision. Consequently $J_n$ from $n=64$ onward is the fallback $n+1$ until $j$ becomes available, and is $j$ thereafter. At $n=j-1$ the fallback already equals $j$. Before that stage $J_n\le n+1\lt j$.

## Reproduce

From the repository root, with Python 3.10 or later, run

```sh
python3 -m scripts.golden
python3 -m scripts.codes --phi --bits 64 --code 1048709
python3 -m scripts.codes --phi --negative --bits 64 --code 4211288
```

The last two commands inspect the stated candidates even though they exceed the stage-64 search cutoff. For proof checking see the [reproduction instructions](README.md).
