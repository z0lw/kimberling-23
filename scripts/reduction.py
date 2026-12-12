"""Polynomial-time prefix reduction from FIN to Kimberling's property.

Run with "python3 -m scripts.reduction". The input is a finite prefix of a
binary stream. Only the output prefix is computed. The theorem in REDUCTION.md
concerns the infinite streams, and applies to either sign.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import count
from math import ceil, floor
from typing import Iterator

from .criterion import Prefix
from .jumps import candidates, large_symbol


def magnitudes(cell: Prefix) -> tuple[Fraction, Fraction]:
    """Endpoints of a closed binary cell outside the central interval."""
    scale = 1 << cell.n
    if cell.z <= scale:
        raise ValueError("the entire initial cell must have magnitude > 1")
    return Fraction(cell.z, scale), Fraction(cell.z + 1, scale)


def reciprocal(cell: Prefix) -> tuple[Fraction, Fraction]:
    low, high = magnitudes(cell)
    return 1 / high, 1 / low


def subcell(lo: Fraction, hi: Fraction, start: int, negative: bool) -> Prefix:
    """Leftmost closed dyadic cell at the first admissible precision."""
    if not 1 < lo < hi or start < 0:
        raise ValueError("expected 1 < lo < hi and start >= 0")
    for n in count(start):
        scale = 1 << n
        z = ceil(scale * lo)
        if z + 1 <= scale * hi:
            return Prefix(negative, n, z)
    raise AssertionError("every interval of positive length contains a dyadic cell")


def choose_ratio(cell: Prefix, ratio: int | None = None) -> int:
    """Pick once on the initial cell. Every later anchor uses this ratio."""
    _, hi = magnitudes(cell)
    if ratio is None:
        return floor(hi) + 1
    if not isinstance(ratio, int) or ratio <= hi:
        raise ValueError("the integral ratio must exceed the cell's upper magnitude")
    return ratio


@dataclass(frozen=True)
class Anchor:
    """A signed reciprocal t=(a-X)/2^p, X=sum_{j>=1} b^(-ell*j!)."""

    cell: Prefix
    a: int
    p: int
    b: int
    ell: int

    @classmethod
    def choose(cls, cell: Prefix, ratio: int | None = None) -> Anchor:
        low, high = reciprocal(cell)
        b = choose_ratio(cell, ratio)
        # Leave ell-1 zeros between free base-b positions. This inequality
        # checks all intermediate shifts, including those just before a 1.
        ell = 2
        while Fraction(b**(ell-1), b**ell - 1) >= low:
            ell += 1
        if cell.negative:
            low, high = -high, -low
        p = 0
        while (high-low) * (1 << p) < 4:
            p += 1
        a = ceil(low * (1 << p)) + 2
        return cls(cell, a, p, b, ell)

    def intervals(self) -> Iterator[tuple[Fraction, Fraction]]:
        """Enclose the magnitude by truncation. The two endpoints are rational."""
        x = Fraction()
        fact = 1
        base = self.b**self.ell
        for j in count(1):
            fact *= j
            x += Fraction(1, base**fact)
            error = Fraction(2, base**(fact * (j+1)))
            tlo = (self.a-x-error) / (1 << self.p)
            thi = (self.a-x) / (1 << self.p)
            if self.cell.negative:
                yield -1/tlo, -1/thi
            else:
                yield 1/thi, 1/tlo

    def prefix(self, n: int) -> Prefix:
        if n < 0:
            raise ValueError("negative precision")
        if n <= self.cell.n:
            return self.cell.truncated(n)
        for lo, hi in self.intervals():
            left, right = floor((1 << n) * lo), floor((1 << n) * hi)
            if left == right:
                return Prefix(self.cell.negative, n, left)
        raise AssertionError("an irrational anchor lies off every dyadic grid")


def exclude(cell: Prefix, seed: tuple[int, ...]) -> tuple[Prefix, int | None]:
    """Refine once. A rejected seed needs no excluded symbol."""
    failed = Prefix(cell.negative, cell.n+1, 2*cell.z)
    lo, hi = reciprocal(cell)
    q = large_symbol(seed, 1 + 4/(hi-lo))
    if q is None:
        return failed, None
    p = q - int(cell.negative)
    eta = 1-hi
    j = ceil(p*lo)
    # Here j < p*t <= (p+1)*t < j+1 throughout the new cell.
    left, right = (j+eta/4)/p, (j+eta/2)/p
    out = subcell(1/right, 1/left, cell.n+1, cell.negative)
    if out.truncated(cell.n) != cell or out.allows(q):
        raise ArithmeticError("failed to exclude the proposed recurrence")
    return out, q


def reduce_prefix(bits: str, initial: Prefix = Prefix(False, 1, 3),
                  ratio: int | None = None) -> Prefix:
    """Produce the initial cell plus exactly len(bits) fractional digits.

    A run of zeros follows the current anchor. Each one processes one entry,
    appends a long zero block, and resets the anchor. Output beyond the
    requested precision need not be built. No further input bits are used.
    """
    b = choose_ratio(initial, ratio)
    if any(b not in "01" for b in bits):
        raise ValueError("expected binary input")
    target = initial.n + len(bits)
    cell = initial
    entries = candidates()
    cursor = 0
    events = 0
    while cell.n < target:
        pos = bits.find("1", cursor)
        run = (pos if pos != -1 else len(bits)) - cursor
        if run:
            cell = Anchor.choose(cell, b).prefix(min(target, cell.n+run))
        if cell.n == target:
            break
        if pos == -1:
            raise AssertionError("each input bit must release at least one output bit")
        cursor = pos+1
        events += 1
        new, _ = exclude(cell, next(entries))
        if new.n >= target:
            return new.truncated(target)
        padded = min(target, (events+2)*new.n)
        cell = Prefix(cell.negative, padded, new.z << (padded-new.n))
    return cell


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="finite prefix of the input stream")
    parser.add_argument("--negative", action="store_true")
    parser.add_argument("--depth", type=int, default=1, help="initial cell precision")
    parser.add_argument("--cell", type=int, default=3, help="initial lower endpoint numerator")
    parser.add_argument("--ratio", type=int, help="integer strictly above the cell's upper endpoint")
    args = parser.parse_args()
    try:
        initial = Prefix(args.negative, args.depth, args.cell)
        b = choose_ratio(initial, args.ratio)
        p = reduce_prefix(args.bits, initial, b)
    except ValueError as err:
        parser.error(str(err))
    sign = "-" if p.negative else "+"
    whole, rest = divmod(p.z, 1 << p.n)
    print(f"Certified binary prefix at depth {p.n}")
    print(f"{sign}{whole:b}" + (f".{rest:0{p.n}b}" if p.n else ""))
    print(f"Finitely many ones give ratio {b}. Infinitely many exclude all recurrences.")


if __name__ == "__main__":
    main()
