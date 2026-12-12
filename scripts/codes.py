"""Least passing code from one signed dyadic prefix. See SHORT.md.

Use python3 -m scripts.codes from the project root. The theorem concerns
eventual stabilization. Passing at a specified precision is a finite fact.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import floor
from typing import Sequence

from .criterion import Prefix, Witness, connection, read_fraction, read_integer


def positions(code: int) -> tuple[int, ...]:
    """One-based positions of the set bits, in increasing order."""
    if code < 0:
        raise ValueError("codes are nonnegative integers")
    bits: list[int] = []
    while code:
        low = code & -code
        bits.append(low.bit_length())
        code -= low
    return tuple(bits)


def encode(seed: Sequence[int]) -> int:
    if not seed or len(seed) % 2 or seed[0] < 1 or any(a >= b for a, b in zip(seed, seed[1:])):
        raise ValueError("expected an even, nonempty, strictly increasing positive seed")
    return sum(1 << (a-1) for a in seed)


def trial(p: Prefix, code: int) -> Witness | None:
    """Check n+2d terms, including the encoded initial word."""
    seed = positions(code)
    if not seed or len(seed) % 2 or not all(p.allows(a) for a in seed):
        return None
    law = connection(seed)
    if law is None:
        return None
    nums, den = law
    word = list(seed)
    for i in range(len(nums), len(nums) + p.n):
        nxt, rem = divmod(sum(a * word[i+j] for j, a in enumerate(nums)), den)
        if rem or nxt <= word[-1] or not p.allows(nxt):
            return None
        word.append(nxt)
    return Witness(tuple(word), nums, den)


def first_code(p: Prefix, max_order: int | None = None) -> int:
    """Return J_n. The distinct fallback n+1 always exceeds the search range."""
    if max_order is not None and max_order < 0:
        raise ValueError("order bound must be nonnegative")
    return next((j for j in range(1, p.n+1)
                 if (max_order is None or j.bit_count() <= 2 * max_order)
                 and trial(p, j) is not None), p.n+1)


def rational_pairs(r: Fraction, word: Sequence[int]) -> list[tuple[int, int]]:
    """Exact recovery for a supplied rational slope with |r|>1.

    Check the closed windows first, then select alternate terms. A prefix
    test alone need not certify the exact windows, even for a rational.
    """
    if not isinstance(r, (Fraction, int)):
        raise TypeError("supply a rational number exactly")
    if abs(r) <= 1:
        raise ValueError("use the central interval formulas for |r| <= 1")
    if not word or word[0] <= 0 or any(x >= y for x, y in zip(word, word[1:])):
        raise ValueError("the word must be positive and strictly increasing")
    out: list[tuple[int, int]] = []
    for i, q in enumerate(word):
        m = floor(Fraction(2*q+1-2*int(r < 0), 2)/abs(r) + Fraction(1, 2))
        z = -q if r < 0 else q
        if m < 1 or not z <= m*r <= z+1:
            raise ValueError(f"the exact closed window fails at index {i}")
        if not i % 2:
            out.append((m, floor(m*r)))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=32, help="fractional precision n")
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--prefix", type=read_integer, help="floor(2^n |r|), decimal or prefixed by 0b / 0x")
    src.add_argument("--rational", type=read_fraction, help="signed exact fraction")
    src.add_argument("--phi", action="store_true", help="use the golden ratio (default)")
    parser.add_argument("--negative", action="store_true", help="negative sign for --phi or --prefix")
    parser.add_argument("--max-order", type=int, help="discard codes of larger order (for |r| > 1)")
    show = parser.add_mutually_exclusive_group()
    show.add_argument("--code", type=int, help="inspect a specified code, even if greater than n")
    show.add_argument("--trace", action="store_true", help="show changes of J_0,...,J_n")
    args = parser.parse_args()
    if args.bits < 0 or (args.code is not None and args.code < 0):
        parser.error("precision and code must be nonnegative")
    if args.max_order is not None:
        if args.max_order < 0:
            parser.error("order bound must be nonnegative")
        if args.code is not None:
            parser.error("--max-order is a search filter and does not apply to --code")
    if args.rational is not None:
        if args.negative:
            parser.error("include the sign in --rational")
        p = Prefix.rational(args.rational, args.bits)
    elif args.prefix is not None:
        if args.prefix < 0:
            parser.error("use a nonnegative prefix and a separate sign")
        p = Prefix(args.negative, args.bits, args.prefix)
    else:
        p = Prefix.golden(args.bits, args.negative)
    print(p.describe())
    if args.max_order is not None:
        print("Maximum order", args.max_order, "(the bounded-order theorem assumes |r| > 1)")
    if args.trace:
        prev = None
        for n in range(p.n+1):
            value = first_code(p.truncated(n), args.max_order)
            if value != prev:
                print(f"J_{n} = {value}" + (" (fallback)" if value > n else ""))
                prev = value
    if args.code is not None:
        j = args.code
        print(f"Specified trial {j}, independent of the search cutoff")
        result = trial(p, j)
        print("Pass" if result else "Fail")
    else:
        j = first_code(p, args.max_order)
        print(f"At the requested precision J_{p.n} = {j}" + (" (fallback)" if j > p.n else ""))
        result = trial(p, j) if j <= p.n else None
    if result:
        print(f"Order {result.order}, coefficients {result.numerators} / {result.denominator}")
        print("First entries", *result.word[:12])
        if args.rational is not None and abs(args.rational) > 1:
            try:
                pairs = rational_pairs(args.rational, result.word)
            except ValueError as exc:
                print("Exact recovery unavailable for this finite trial,", exc)
            else:
                print("First (index, floor) pairs", *pairs[:6])
    print("One prefix cannot certify eventual stabilization.")


if __name__ == "__main__":
    main()
