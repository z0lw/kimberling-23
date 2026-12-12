"""Exact-order examples from LAYERS.md, with rational interval certificates.

In this implementation the coordinate is x = -1/r, so the symbol v occurs
exactly when the fractional part of v*x is less than |x|. The limit theorem
is independent of these sample computations.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as F
from itertools import count, product
from math import ceil, floor
from typing import Iterator

from .nonmember import Data


@dataclass(frozen=True)
class Interval:
    low: F
    high: F

    def __post_init__(self) -> None:
        if not self.low < self.high:
            raise ValueError("a nondegenerate interval is required")

    def contains(self, other: Interval) -> bool:
        return self.low <= other.low and other.high <= self.high

    def scale(self, n: int) -> Interval:
        a, b = n*self.low, n*self.high
        return Interval(min(a, b), max(a, b))

    def negative_inverse(self) -> Interval:
        if self.low <= 0 <= self.high:
            raise ValueError("interval must avoid zero")
        return Interval(-1/self.low, -1/self.high)

    def gap_point(self, arc: Interval, margin: F) -> F:
        """A point away from every integer translate of the specified arc."""
        j = floor(self.low-arc.low+margin)
        a = max(self.low, j+arc.high+margin)
        b = min(self.high, j+1+arc.low-margin)
        if not a < b:
            raise ValueError("no point at the requested distance")
        return (a+b)/2

    def avoids(self, arc: Interval, margin: F = F(0)) -> bool:
        """Whether the entire interval avoids the enlarged closed arc modulo 1."""
        j = floor(self.low-arc.low+margin)
        return j+arc.high+margin < self.low and self.high < j+1+arc.low-margin


@dataclass(frozen=True)
class Cell:
    n: int
    m: int


@dataclass(frozen=True)
class Exclusion:
    symbol: int
    case: str
    path: tuple[Cell, ...]  # Includes the starting cell.
    forced: tuple[int, ...]  # Levels with a single retained child per parent.

    @property
    def end(self) -> Cell:
        return self.path[-1]


@dataclass(frozen=True)
class Layer:
    order: int
    top: F = F(2, 3)
    delta: F = F(1, 1000)
    radix: int = 2**17

    def __post_init__(self) -> None:
        if not isinstance(self.order, int) or self.order < 2:
            raise ValueError("the layer construction requires an integer order at least 2")
        if not isinstance(self.top, F) or not isinstance(self.delta, F):
            raise TypeError("supply the arc parameters as Fractions")
        if not 0 < 100*self.delta < min(self.top, 1-self.top):
            raise ValueError("need 0 < 100 delta < min(T, 1-T)")
        if not isinstance(self.radix, int) or self.radix < 2:
            raise ValueError("use an integer A of at least 2")
        if self.base*self.delta**3 <= 10:
            raise ValueError("the integral base must exceed 10/delta^3")

    @property
    def base(self) -> int:
        """Dominant base B in Q_n = A^n + A^(2n) + ... + A^(kn)."""
        return self.radix**self.order

    @property
    def a(self) -> F:
        return self.delta**5

    @property
    def w(self) -> F:
        return self.top-3*self.a

    @property
    def arc(self) -> Interval:
        return Interval(F(0), self.top)

    @property
    def short(self) -> Interval:
        return Interval(-self.a, 2*self.a)

    def q(self, n: int) -> int:
        if n < 1:
            raise ValueError("the first level is one")
        x = self.radix**n
        return (x**(self.order+1) - x) // (x-1)

    def interval(self, c: Cell) -> Interval:
        q = self.q(c.n)
        return Interval((c.m+self.a)/q, (c.m+self.a+self.w)/q)

    def bounds(self, x: Interval, n: int) -> tuple[int, int]:
        q = self.q(n)
        lo, hi = ceil(q*x.low-self.a), floor(q*x.high-self.a-self.w)
        if lo > hi:
            raise ValueError("no complete cell at this depth")
        return lo, hi

    def root(self, negative: bool = False) -> Cell:
        """Use a strict subinterval of a+w < |x| < T. Here x=-1/r."""
        small, big = self.top-3*self.a/2, self.top-self.a/2
        region = Interval(small, big) if negative else Interval(-big, -small)
        n = 1
        # B^n <= Q_n <= 2 B^n at every positive level.
        while self.q(n)*(big-small) <= 3:
            n += 1
        lo, hi = self.bounds(region, n)
        return Cell(n, (lo+hi)//2)

    def child(self, c: Cell, near: F | None = None) -> Cell:
        """Center child by default, or a complete child close to a chosen point."""
        current = self.interval(c)
        n = c.n+1
        lo, hi = self.bounds(current, n)
        if near is None:
            return Cell(n, (lo+hi)//2)
        if not current.low <= near <= current.high:
            raise ValueError("requested point lies outside the cell")
        j = floor(near*self.q(n)-self.a)
        return Cell(n, min(hi, max(lo, j)))

    def geometric_child(self, c: Cell) -> Cell:
        """Force the next geometric symbol, for the last part of Theorem 10."""
        d = ceil(8/self.w)
        v = d*self.base**c.n
        phase = self.interval(c).scale(v)
        t = (ceil(phase.low)+self.a+self.w/2)/v
        out = self.child(c, t)
        y = self.interval(out).scale(v)
        if not self.a < y.low-floor(y.low) <= y.high-floor(y.low) < self.a+self.w:
            raise ArithmeticError("geometric continuation escaped the target")
        return out

    def level(self, v: int) -> int:
        """Largest j with |v| >= delta Q_j, or zero if there is no such j."""
        t = abs(v)/self.delta
        low, high = 0, 1
        while self.q(high) <= t:
            low, high = high, 2*high
        while low+1 < high:
            m = (low+high)//2
            if self.q(m) <= t:
                low = m
            else:
                high = m
        return low

    def exclude(self, start: Cell, v: int) -> Exclusion | None:
        """Eliminate a symbol when the needed levels are still available.

        A return value of None means to try a later symbol. All siblings
        at unrestricted levels could be retained. We follow the center one.
        """
        j = self.level(v)
        if v < 1 or j < start.n:
            return None
        path, forced = [start], []

        def descend(n: int) -> None:
            while path[-1].n < n:
                path.append(self.child(path[-1]))

        def select(next_cell: Cell) -> None:
            if path[-1].n+1 != next_cell.n:
                raise ArithmeticError("selection skips a level")
            if not self.interval(path[-1]).contains(self.interval(next_cell)):
                raise ArithmeticError("selection leaves its parent")
            path.append(next_cell)
            forced.append(next_cell.n)

        delta, q = self.delta, self.q(j)
        lam = F(v, q)
        if lam >= 1+delta**2:
            case = "large"
        elif lam <= 1-delta**2:
            if j == start.n:
                return None
            case = "small"
            descend(j-1)
            lo, hi = self.bounds(self.interval(path[-1]), j)
            h = ceil(lam*(lo+self.a))
            # Find the first complete child with its right image endpoint
            # strictly inside or beyond the chosen forbidden interval.
            m = max(lo, floor((h+self.top+delta**3)/lam-self.a-self.w)+1)
            if m > hi or lam*(m+self.a) >= h+1-delta**3:
                raise ArithmeticError("no child crosses the forbidden band")
            select(Cell(j, m))
        else:
            e = v-q
            if not e:
                return None
            if self.interval(start).scale(e).avoids(self.short, 4*delta**2):
                # No early restriction is needed when this offset is already safe.
                case = "offset"
            else:
                level = self.level(e)
                if level < start.n:
                    return None
                case = "near"
                descend(level)
                c = path[-1]
                margin = 4*delta**2 + (2*delta if abs(e) >= 2*self.q(level) else delta**3)
                y = self.interval(c).scale(e).gap_point(self.short, margin)
                select(self.child(c, y/e))
                if not self.interval(path[-1]).scale(e).avoids(self.short, 4*delta**2):
                    raise ArithmeticError("offset exclusion failed")
        descend(j)
        c = path[-1]
        margin = 2*delta if lam >= 2 else delta**3
        z = self.interval(c).scale(v).gap_point(self.arc, margin)
        select(self.child(c, z/v))
        if not self.interval(path[-1]).scale(v).avoids(self.arc):
            raise ArithmeticError("final cell still contains the symbol")
        return Exclusion(v, case, tuple(path), tuple(forced))


def lower_candidates(k: int) -> Iterator[Data]:
    """All increasing positive starts and all integer laws of orders below k."""
    for height in count(1):
        for d in range(1, min(height+1, k)):
            for seed in product(range(1, height+1), repeat=d):
                if any(x >= y for x, y in zip(seed, seed[1:])):
                    continue
                for coeff in product(range(-height, height+1), repeat=d):
                    if max(d, *seed, *(abs(a) for a in coeff)) == height:
                        yield Data(seed, coeff)


def probes(data: Data, bits: int) -> Iterator[int]:
    """Fast extra terms at powers of two, with a bit cap on the companion matrix.

    An optional accelerator. The sequential walk in process below guarantees
    termination even on candidates for which these jumps find nothing.
    """
    d = len(data.initial)
    rows = [tuple(int(j == i+1) for j in range(d)) for i in range(d-1)]
    rows.append(data.coefficients)
    for _ in range(bits+1):
        if any(x.bit_length() > bits for row in rows for x in row):
            return
        yield sum(a*b for a, b in zip(rows[0], data.initial))
        cols = tuple(zip(*rows))
        rows = [tuple(sum(a*b for a, b in zip(row, col)) for col in cols) for row in rows]


def process(layer: Layer, start: Cell, data: Data) -> Exclusion | None:
    """Advance one entry. The convergence argument is in LAYERS.md, Section 4."""
    d = len(data.initial)
    if d != len(data.coefficients) or not 1 <= d < layer.order:
        raise ValueError("need one candidate of strictly lower order")
    row = list(data.initial)
    if row[0] < 1 or any(x >= y for x, y in zip(row, row[1:])):
        return None
    for v in row:
        hit = layer.exclude(start, v)
        if hit is not None:
            return hit
    extra = probes(data, 4*layer.q(start.n+1).bit_length())
    while True:
        v = sum(a*x for a, x in zip(data.coefficients, row))
        if v <= row[-1]:
            return None
        hit = layer.exclude(start, v)
        if hit is not None:
            return hit
        jump = next(extra, None)
        if jump is not None:
            if jump < 1:
                return None
            hit = layer.exclude(start, jump)
            if hit is not None:
                return hit
        row = row[1:] + [v]


def examples(layer: Layer, negative: bool = False) -> Iterator[tuple[Data, Exclusion]]:
    """A single computable path. Each successful cut excludes the next word."""
    cell = layer.root(negative)
    for data in lower_candidates(layer.order):
        step = process(layer, cell, data)
        if step is not None:
            yield data, step
            cell = step.end


def decimal_prefix(layer: Layer, places: int, negative: bool = False) -> tuple[str, int]:
    """Common leading decimal digits of an enclosure of the limiting slope."""
    if places < 0:
        raise ValueError("expected a nonnegative number of places")
    scale = 10**places
    for i, (_, step) in enumerate(examples(layer, negative), 1):
        r = layer.interval(step.end).negative_inverse()
        a, b = floor(scale*abs(r.low)), floor(scale*abs(r.high))
        if a == b:
            s = str(Decimal(a)).zfill(places+1)
            if places:
                s = s[:-places] + "." + s[-places:]
            return ("-" if negative else "") + s, i
    raise AssertionError("infinitely many growing candidates can be processed")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=3, help="desired minimum order, at least 2")
    parser.add_argument("--places", type=int, default=100)
    parser.add_argument("--negative", action="store_true")
    args = parser.parse_args()
    try:
        layer = Layer(args.order)
        digits, n = decimal_prefix(layer, args.places, args.negative)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"Order {layer.order}, certified decimal prefix after {n} exclusions")
    print(digits)
    print("The exact order applies to the limit, not the rounded decimal.")


if __name__ == "__main__":
    main()
