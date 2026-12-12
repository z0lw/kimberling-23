"""Exact finite tests for the special-number criterion, using only Python's standard library.

A score at one or many finite precisions is not a decision about an arbitrary real.
The classification is boundedness of the entire sequence of scores.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, lcm
from typing import Iterator, Sequence


def read_integer(text: str) -> int:
    """Allow decimal with leading zeros, and prefixed binary or hexadecimal."""
    raw = text.strip().lstrip("+-").lower()
    return int(text, 0 if raw.startswith(("0x", "0b")) else 10)


def read_fraction(text: str) -> Fraction:
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as err:
        raise argparse.ArgumentTypeError("expected an integer or rational with nonzero denominator") from err


@dataclass(frozen=True)
class Prefix:
    """Sign and z = floor(2**n * abs(r)). No binary floating point is used."""

    negative: bool
    n: int
    z: int

    def __post_init__(self) -> None:
        if self.n < 0 or self.z < 0:
            raise ValueError("the precision and magnitude must be nonnegative")

    def describe(self) -> str:
        # Hex remains exact and printable at arbitrary binary precision.
        mag = str(self.z) if self.z.bit_length() <= 512 else hex(self.z)
        return f"n = {self.n}, z = {mag}, sign bit = {int(self.negative)}"

    @classmethod
    def rational(cls, x: Fraction, n: int) -> Prefix:
        if not isinstance(x, (Fraction, int)):
            raise TypeError("supply an integer or Fraction")
        return cls(x < 0, n, (abs(x.numerator) << n) // x.denominator)

    @classmethod
    def golden(cls, n: int, negative: bool = False) -> Prefix:
        # floor(2^n (1+sqrt(5))/2), including n=0.
        return cls(negative, n, ((1 << n) + isqrt(5 << (2 * n))) // 2)

    def truncated(self, bits: int) -> Prefix:
        if not 0 <= bits <= self.n:
            raise ValueError("requested bits fall outside this prefix")
        return Prefix(self.negative, bits, self.z >> (self.n - bits))

    def allows(self, q: int) -> bool:
        """Intersect the admissible multiplier interval with {1, ..., q}."""
        if q < 1:
            return False
        den = 1 << self.n
        if self.z <= den:
            return True
        a = q - int(self.negative)
        # Nested dyadic cells make the last comparison the strongest one.
        lo = max(1, (a * den + self.z) // (self.z + 1))
        hi = min(q, (a + 1) * den // self.z)
        return lo <= hi


def seeds(p: Prefix, budget: int, length: int, *, doubling: bool = False) -> Iterator[tuple[int, ...]]:
    """Generate admissible initial blocks only. The generator never guesses a tail."""
    def visit(w: tuple[int, ...]) -> Iterator[tuple[int, ...]]:
        if len(w) == length:
            yield w
            return
        lo = (2 * w[-1] if doubling else w[-1] + 1) if w else 1
        hi = budget * (w[-1] if w else 1)
        for value in range(lo, hi + 1):
            if p.allows(value):
                yield from visit(w + (value,))
    yield from visit(())


def connection(seed: Sequence[int]) -> tuple[tuple[int, ...], int] | None:
    """Solve the nonsingular Hankel system. Return integer numerators and denominator."""
    d = len(seed) // 2
    if d == 0 or len(seed) != 2 * d:
        raise ValueError("the seed must have even positive length")
    table = [[Fraction(seed[i + j]) for j in range(d + 1)] for i in range(d)]
    for col in range(d):
        pivot = next((i for i in range(col, d) if table[i][col]), None)
        if pivot is None:
            return None  # Any extendible singular seed is covered at lower order.
        table[col], table[pivot] = table[pivot], table[col]
        t = table[col][col]
        table[col] = [x / t for x in table[col]]
        for row in range(d):
            if row == col or not table[row][col]:
                continue
            t = table[row][col]
            table[row] = [a - t * b for a, b in zip(table[row], table[col])]
    coeff = [row[-1] for row in table]
    den = lcm(*(x.denominator for x in coeff))
    return tuple(int(x * den) for x in coeff), den


@dataclass(frozen=True)
class Witness:
    word: tuple[int, ...]
    numerators: tuple[int, ...]
    denominator: int

    @property
    def order(self) -> int:
        return len(self.numerators)


def extend(p: Prefix, budget: int, seed: tuple[int, ...], *, doubling: bool = False) -> Witness | None:
    """Continue an admissible seed. The caller verifies the initial word bounds."""
    result = connection(seed)
    if result is None:
        return None
    nums, den = result
    d = len(nums)
    word = list(seed)
    for i in range(d, p.n):
        nxt, rem = divmod(sum(a * word[i+j] for j, a in enumerate(nums)), den)
        if rem or not word[-1] < nxt <= budget * word[-1]:
            return None
        if doubling and nxt < 2 * word[-1]:
            return None
        if not p.allows(nxt):
            return None
        word.append(nxt)
    return Witness(tuple(word), nums, den)


def witness(p: Prefix, budget: int, *, doubling: bool = False) -> Witness | None:
    """Test all orders <= budget at once. Requires budget < precision."""
    if not 0 <= budget < p.n:
        raise ValueError("use 0 <= budget < n, since n is the fallback score")
    for d in range(1, budget + 1):
        for seed in seeds(p, budget, 2*d, doubling=doubling):
            found = extend(p, budget, seed, doubling=doubling)
            if found is not None:
                return found
    return None


def score(p: Prefix, limit: int | None = None, *, doubling: bool = False) -> tuple[int, Witness | None]:
    """Return (min(score, limit+1), witness), or the exact score if limit is omitted.

    A result less than n without a witness denotes a lower bound, never a proof
    of nonmembership. A value of n without a witness is the exact fallback.
    """
    if limit is not None and limit < 0:
        raise ValueError("the budget limit must be nonnegative")
    end = p.n if limit is None else min(p.n, limit+1)
    for k in range(end):
        found = witness(p, k, doubling=doubling)
        if found is not None:
            return k, found
    return end, None


def cutoff(n: int) -> int:
    """Largest k <= n with at most (n+1)^2 seeds at each order <= k."""
    if n < 0:
        raise ValueError("the precision must be nonnegative")
    k = 1
    while k <= n and k ** (k * (2*k + 1)) <= (n+1)**2:
        k += 1
    return k - 1


def capped_score(p: Prefix, *, doubling: bool = False) -> int:
    """Uniform polynomial-time statistic min(C_n, cutoff(n)+1)."""
    return score(p, cutoff(p.n), doubling=doubling)[0]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=16, help="n, the number of fractional bits")
    budget = parser.add_mutually_exclusive_group()
    budget.add_argument("--limit", type=int, default=2, help="largest budget to try (default 2)")
    budget.add_argument("--capped", action="store_true", help="use the polynomial-time cutoff")
    parser.add_argument("--doubling", action="store_true", help="also require q[i+1] >= 2 q[i]")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--rational", type=read_fraction, help="a signed integer or exact fraction")
    group.add_argument("--prefix", type=read_integer, help="floor(2^n |r|), decimal or prefixed by 0b / 0x")
    group.add_argument("--phi", action="store_true", help="the golden ratio (default)")
    parser.add_argument("--negative", action="store_true", help="negative sign with --phi or --prefix")
    args = parser.parse_args()
    if args.bits < 0 or args.limit < 0:
        parser.error("--bits and --limit must be nonnegative")
    if args.rational is not None:
        if args.negative:
            parser.error("include the sign in --rational directly")
        p = Prefix.rational(args.rational, args.bits)
    elif args.prefix is not None:
        if args.prefix < 0:
            parser.error("use --negative for a negative slope")
        p = Prefix(args.negative, args.bits, args.prefix)
    else:
        p = Prefix.golden(args.bits, args.negative)
    limit = cutoff(p.n) if args.capped else args.limit
    value, result = score(p, limit, doubling=args.doubling)
    op = "=" if args.capped or result is not None or value == p.n else ">="
    label = ("Capped " if args.capped else "") + ("doubling score" if args.doubling else "score")
    print(p.describe())
    print(f"{label.capitalize()} {op} {value}")
    if result:
        print(f"Order {result.order}, coefficients {result.numerators} / {result.denominator}")
        print("First entries", *result.word[:12])
    print("This is a finite check. The theorem concerns boundedness over all n.")


if __name__ == "__main__":
    main()
