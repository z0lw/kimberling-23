"""Hankel interpolation and exclusion of arbitrarily slow recurrent words.

The underlying identity is proved in SpecialNumbers/Jumps.lean.
All matrices here use exact rational arithmetic.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, count
from typing import Iterator


Matrix = tuple[tuple[Fraction, ...], ...]


def candidates() -> Iterator[tuple[int, ...]]:
    """All strictly increasing positive even-length tuples, once each."""
    for h in count(2):
        for d in range(1, h//2+1):
            for part in combinations(range(1, h), 2*d-1):
                yield part + (h,)


def square(word: tuple[int, ...], d: int, offset: int) -> Matrix:
    return tuple(tuple(Fraction(word[offset+i+j]) for j in range(d)) for i in range(d))


def inverse(matrix: Matrix) -> Matrix | None:
    """Gauss-Jordan elimination. A singular matrix gives no minimal seed."""
    n = len(matrix)
    rows = [list(row) + [Fraction(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next((k for k in range(j, n) if rows[k][j]), None)
        if k is None:
            return None
        rows[j], rows[k] = rows[k], rows[j]
        pivot = rows[j][j]
        rows[j] = [x / pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                v = row[j]
                rows[i] = [x-v*y for x, y in zip(row, rows[j])]
    return tuple(tuple(row[n:]) for row in rows)


def product(left: Matrix, right: Matrix) -> Matrix:
    cols = tuple(zip(*right))
    return tuple(tuple(sum((x*y for x, y in zip(row, col)), Fraction()) for col in cols)
                 for row in left)


def block_jumps(seed: tuple[int, ...]) -> Iterator[tuple[int, Matrix]]:
    """Yield H(1), H(2), H(4), ... for an invertible leading block."""
    d, odd = divmod(len(seed), 2)
    if d == 0 or odd:
        raise ValueError("the seed must have even positive length")
    inv = inverse(square(seed, d, 0))
    if inv is None:
        return
    block = square(seed, d, 1)
    shift = 1
    while True:
        yield shift, block
        block = product(product(block, inv), block)
        shift *= 2


def large_symbol(seed: tuple[int, ...], threshold: Fraction) -> int | None:
    """Return an actual term for every valid minimal seed. Stop even on bad inputs.

    Nonminimal and spurious seeds need not be classified. Any extra cut made for
    such a seed is harmless. The size bound follows from checking all entries
    before every matrix multiplication.
    """
    for shift, block in block_jumps(seed):
        if any(x.denominator != 1 or x < 1 for row in block for x in row):
            return None
        for row in block:
            for x in row:
                if x >= threshold:
                    return x.numerator
        if shift >= threshold:
            return None  # A strictly increasing word would have reached the target.
    return None
