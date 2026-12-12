"""A computable positive Liouville slope outside Kimberling's class.

The exclusion proof is in STRUCTURE.md. Each cut uses a different entry of
the enumeration. No finite output of this program asserts nonmembership.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import count, product
from typing import Iterator


@dataclass(frozen=True)
class Data:
    initial: tuple[int, ...]
    coefficients: tuple[int, ...]


def enumerate_data() -> Iterator[Data]:
    """Increasing height, then order, lexicographic initial tuple, coefficients."""
    for height in count(1):
        for d in range(1, height+1):
            for seed in product(range(1, height+1), repeat=d):
                # A non-doubling initial tuple cannot supply any witness.
                if any(y < 2*x for x, y in zip(seed, seed[1:])):
                    continue
                for coeff in product(range(-height, height+1), repeat=d):
                    if max(d, *seed, *(abs(a) for a in coeff)) == height:
                        yield Data(seed, coeff)


def first_large_or_fail(data: Data, threshold: Fraction) -> int | None:
    row = list(data.initial)
    for q in row:
        if q >= threshold:
            return q
    while True:
        q = sum(a*x for a, x in zip(data.coefficients, row))
        if q < 2 * row[-1]:
            return None
        if q >= threshold:
            return q
        row = row[1:] + [q]


@dataclass(frozen=True)
class Cut:
    number: int
    data: Data
    q: int
    h: int
    lo: Fraction
    hi: Fraction


def cuts() -> Iterator[Cut]:
    lo, hi = Fraction(1, 2), Fraction(3, 4)
    j = 0
    for data in enumerate_data():
        q = first_large_or_fail(data, 4 / (hi-lo))
        if q is None:
            continue
        j += 1
        h = -((-q * lo.numerator) // lo.denominator)
        center = Fraction(8*h+1, 8*q)
        radius = Fraction(1, (8*q)**(j+2))
        left, right = center - radius, center + radius
        if not (lo <= left < right <= hi and h < q*left and (q+1)*right < h+1):
            raise ArithmeticError("inconsistent exclusion interval")
        lo, hi = left, right
        yield Cut(j, data, q, h, lo, hi)


def decimal_prefix(places: int) -> tuple[str, int]:
    """Determine exactly the shared prefix of the two bounds for 1/t."""
    if places < 0:
        raise ValueError("places must be nonnegative")
    scale = 10**places
    for cut in cuts():
        a = scale // cut.hi
        b = scale // cut.lo
        if a == b:
            text = str(Decimal(a)).zfill(places + 1)
            return (text[:-places] + "." + text[-places:] if places else text), cut.number
    raise AssertionError("the data enumeration is infinite")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--places", default=60, type=int)
    args = parser.parse_args()
    result, count_used = decimal_prefix(args.places)
    print(f"Certified prefix after {count_used} cuts")
    print(result)
