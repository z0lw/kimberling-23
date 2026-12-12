# Which floor sequences contain a recurrent subsequence?

[Short proof](SHORT.md) · [PDF](output/pdf/SpecialNumbers.pdf) · [Lean statement](SpecialNumbers/Answer.lean) · [Verification](VERIFY.md) · [Sources](SOURCES.md) · [日本語](README.ja.md)

[Clark Kimberling's Problem 23, Special Numbers](https://faculty.evansville.edu/ck6/integer/unsolved.html) asks for all real slopes $r$ for which $(\lfloor mr\rfloor)_{m\ge1}$ contains an infinite homogeneous linearly recurrent subsequence. Only its **values** must satisfy a constant-coefficient recurrence. The positive indices must strictly increase.

## Answer

From the integer part and the first $n$ binary fractional digits of $|r|$, compute the nondecreasing integer $J_n$ below. Then

```math
\boxed{\quad r\text{ is special}\quad\Longleftrightarrow\quad J_n\text{ eventually stops changing}.\quad}
```

There is no order, sequence or set of coefficients to supply. Each stage costs polynomial time in the input length. The limit condition matters. Outside $[-1,1]$, **every finite prefix has both kinds of continuation**, even among Liouville numbers with polynomial-time computable digits.

For the version that ignores the sign put $c=0$. For a version that also recovers indices for the given sign, take $c=1$ if $r\lt0$ and $c=0$ otherwise. Write $z=\lfloor2^n|r|\rfloor$, $L=z/2^n$, $U=(z+1)/2^n$. A positive integer $q$ is allowed when $L\le1$ or the interval

```math
\left[\max\left(1,\frac{q-c}{U}\right),\ \min\left(q,\frac{q+1-c}{L}\right)\right]
```

contains an integer.

1. Try $j=1,\ldots,n$. Read its set-bit positions in increasing order, starting the units bit at one. Require an even, nonzero count $2d$. Denote the positions by $w_0,\ldots,w_{2d-1}$.
2. Require $`G=(w_{i+k})_{i,k\lt d}`$ to be invertible. Solve $`Ga=(w_{i+d})_{i\lt d}`$ over the rationals.
3. Append $n$ terms by $w_{i+d}=\sum_{k\lt d}a_k w_{i+k}$ for $d\le i\lt d+n$. Require the entire block to be strictly increasing and to consist of allowed positive integers.

Return the first passing $j$, or $n+1$ if none passes. This is $J_n$. The [proof](SHORT.md) explains why the first $2d$ values at minimal order recover the recurrence, how the closed endpoint tests work and why either sign convention answers the question. The first two pages of the [PDF](output/pdf/SpecialNumbers.pdf) give a self-contained solution.

## An example in which a candidate fails late

At the golden ratio $\varphi$, code 5 produces $1,3,9,27,81,\ldots$. It passes at eight fractional bits. With nine bits the term 81 fails. The least permanent code is 1,048,709. It gives $1,3,8,21,\ldots$ with coefficients $(-1,3)$. [Both signs are evaluated exactly](GOLDEN.md), including the exclusion of all smaller codes.

```sh
python3 -m scripts.codes --phi --bits 10 --trace
python3 -m scripts.codes --phi --bits 32 --code 1048709
python3 -m scripts.criterion --phi --bits 32 --limit 3
```

The second command tests a specified code beyond the search cutoff. The third uses a [different statistic](PROOF.md) that already finds the Fibonacci witness at this precision. All three use exact arithmetic and the Python standard library.

## What the classification implies

| Question | Result | Proof |
|---|---|---|
| Which algebraic slopes work? | All of them. They are exactly the slopes allowing recurrent indices as well as recurrent values. | [Theorem 3](STRUCTURE.md) |
| How big is the set? | It contains $[-1,1]$. Outside this interval it is dense, meagre and null, of Hausdorff dimension one on every open interval. | [Theorems 4–5](STRUCTURE.md) |
| Can one replace the limit by a halting test? | The problem is equivalent to detecting finitely many ones in a binary stream. The reverse construction can stay in any prescribed outer interval. | [Theorem 6](REDUCTION.md) |
| What changes if coefficients or ratios are prescribed? | There is a sharp transition at $\lvert r\rvert=b$ for a fixed integer ratio $b\ge2$, and a formula for the least common order on the indices and values. | [Theorems 7–8 and Proposition 9](ORDERS.md) |
| Does a fixed list of orders suffice? | Every positive integer is needed as a least order on a set of dimension one in every outer interval. | [Theorem 10](LAYERS.md) |
| What happens under reflection? | Membership is unchanged. The least orders can differ by one. All permissible pairs occur locally in full dimension. | [Theorem 11](SIGNS.md) |
| Is there a geometric criterion? | In reciprocal coordinates one can use a countable family of integer maps of tori selected by finite algebraic tests. | [Theorem 12](SPECTRAL.md) |

## Check the proof

With Lean 4.36.0, Bash 4+ and Python 3.10+ available, run either command from the repository root.

```sh
bash scripts/verify.sh --main     # Main answer and the default export checker
bash scripts/verify.sh --all      # Full formalization, six replay commands and finite tests
```

The [reproduction guide](VERIFY.md) includes setup from an empty directory, the correspondence between statements and Lean files, ordinary proofs outside Lean, and the PDF build. The [magnitude-only theorem](SpecialNumbers/Answer.lean) uses arbitrary constant real coefficients. The [signed theorem](SpecialNumbers/Selection.lean) uses monic integer recurrences. Both explicitly require positive order.

## Status

OpenAI Codex developed these arguments, the formalization, programs and text. This is a public mathematical preprint. No external review, journal publication or prize adjudication is claimed. The sponsor lists a $50 donation to the OEIS in the solver's name. See [sources and offer terms](SOURCES.md) for prior partial results, the scope of the search, AI disclosure and publication conditions.
