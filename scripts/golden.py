"""Finite part of a proof of the two limiting codes. See GOLDEN.md.

All earlier codes fail at the single precision 64. Permanence of the two
remaining codes is a separate infinite theorem in SpecialNumbers/Golden.lean.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations

from .codes import encode, positions, trial
from .criterion import Prefix
from .reference import allowed, literal_trial


@dataclass(frozen=True)
class Result:
    negative: bool
    code: int
    symbols: tuple[int, ...]
    examined: int


def certify(negative: bool) -> Result:
    """Compare two exact tests and two different exhaustive enumerations."""
    j = 4211288 if negative else 1048709
    p = Prefix.golden(64, negative)
    c = int(negative)
    # Check z directly by squaring 2z-2^n and 2z+2-2^n.
    scale = 1 << p.n
    x = 2 * p.z - scale
    if not (0 <= x and x*x <= 5*scale*scale < (x+2)**2):
        raise ArithmeticError("incorrect prefix")
    letters = tuple(i for i in range(1, j.bit_length()+1) if allowed(c, p.n, p.z, i))
    candidates = {encode(seed) for d in range(1, len(letters)//2+1)
                  for seed in combinations(letters, 2*d) if encode(seed) <= j}

    # Independently enumerate all nonempty even submasks below the bound.
    mask = sum(1 << i for i in range(j.bit_length()) if p.allows(i+1))
    sub = mask
    reached = set()
    while sub:
        if sub <= j and sub.bit_count() % 2 == 0:
            reached.add(sub)
        sub = (sub - 1) & mask
    if reached != candidates or positions(mask) != letters:
        raise ArithmeticError("candidate enumerations disagree")
    if j not in candidates:
        raise ArithmeticError("target missing from the finite search")
    for code in sorted(candidates):
        fast = trial(p, code) is not None
        direct = literal_trial(c, p.n, p.z, code)
        if not (fast == direct == (code == j)):
            raise ArithmeticError(f"unexpected result for code {code}: {fast}, {direct}")
    return Result(negative, j, letters, len(candidates))


def main() -> None:
    for sign in (False, True):
        result = certify(sign)
        print("−φ" if sign else "φ")
        print("  Initial symbols allowed at n=64:", *result.symbols)
        print("  Admissible bit patterns tested:", result.examined)
        print("  Sole survivor through", result.code, "has seed", positions(result.code))
    print("For permanence at all precisions see SpecialNumbers/Golden.lean.")


if __name__ == "__main__":
    main()
