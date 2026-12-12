"""Compare Lean's executable definitions with the fast and literal Python tests."""

from __future__ import annotations
from itertools import product
from pathlib import Path
import subprocess
from typing import Iterable

from .criterion import Prefix, cutoff, score, capped_score, connection
from .codes import first_code, positions, trial
from .reference import allowed, literal_score, literal_test, literal_code, literal_trial


def compare(label: str, line: str, data: Iterable[tuple[object, int, int]]) -> None:
    actual = [int(x) for x in line.split()[1:]]
    cases = list(data)
    if len(actual) != len(cases):
        raise ValueError(f"{label} expected {len(cases)} integers, found {len(actual)}")
    for i, (case, fast, direct) in enumerate(cases):
        if not actual[i] == fast == direct:
            raise ValueError(f"{label} {case}: Lean {actual[i]}, fast {fast}, direct {direct}")
    print(f"{label} agreed on {len(cases)} inputs", flush=True)


def fibonacci(n: int) -> tuple[int, int]:
    """F_n and F_{n+1} by doubling, independent of the tested recurrence."""
    if not n:
        return 0, 1
    a, b = fibonacci(n // 2)
    c, d = a * (2*b-a), a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def long_cases() -> Iterable[tuple[object, int, int]]:
    for n in (120, 2048, 8192):
        a, b = 1, 3
        for _ in range(n):
            a, b = b, 3*b-a
        fib = fibonacci(2*(n+2))[0]
        yield (n, "size"), n+2, n+2
        yield (n, "bits"), b.bit_length(), fib.bit_length()
        yield (n, "mod 1021"), b % 1021, fib % 1021


def word_cases() -> Iterable[tuple[object, int, int]]:
    for j, values in [
        (3, [2**i for i in range(8)]), (5, [3**i for i in range(8)]),
        (15, list(range(1, 9))), (40, [4, 6, 9, 13, 19, 28, 42, 63]),
        (1048709, [fibonacci(2*(i+1))[0] for i in range(8)]),
    ]:
        seed = positions(j)
        nums, den = connection(seed)
        word = list(seed)
        for i in range(len(nums), 8-len(nums)):
            # Lean's internal continuation is total even for rejected codes.
            word.append(sum(a * word[i+k] for k, a in enumerate(nums)) // den)
        for i, value in enumerate(values):
            yield (j, i), word[i], value


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    output = subprocess.check_output(
        ["lake", "env", "lean", "scripts/FiniteValues.lean"], cwd=root, text=True)
    lines = [s for s in output.splitlines() if s.startswith("CHECK ")]
    if len(lines) != 12:
        raise ValueError(f"expected twelve rows from Lean, got {len(lines)}")
    compare("Scores", lines[0],
            (((c, n, z), score(Prefix(bool(c), n, z))[0], literal_score(c, n, z))
             for c, n in product(range(2), range(4)) for z in range(4 * 2**n + 1)))
    compare("Masks", lines[1],
            (((c, n, z, q), int(Prefix(bool(c), n, z).allows(q)), int(allowed(c, n, z, q)))
             for c, n in product(range(2), range(6))
             for z in range(5 * 2**n + 1) for q in range(24)))
    compare("Cutoffs", lines[2],
            ((n, cutoff(n), max(k for k in range(n+1) if k**(k*(2*k+1)) <= (n+1)**2))
             for n in range(128)))
    compare("Order-one tests", lines[3],
            (((c, z), int(any(Prefix(bool(c), 2, z).allows(a)
                               and Prefix(bool(c), 2, z).allows(b)
                               and Prefix(bool(c), 2, z).allows(d)
                               and a*d == b*b
                               for a in (1, 2) for b in range(a+1, 2*a+1)
                               for d in range(b+1, 2*b+1))),
              int(literal_test(c, 2, z, 2, 1)))
             for c, z in product(range(2), range(15))))

    compare("Interval masks", lines[4],
            (((c, n, z, q), int(Prefix(bool(c), n, z).allows(q)), int(allowed(c, n, z, q)))
             for c, n in product(range(2), range(6))
             for z in range(5 * 2**n + 1) for q in range(24)))
    seeds = [(0,4,25), (1,4,25), (1,5,51), (1,6,103), (0,4,16), (0,4,22)]
    compare("Seed threshold", lines[5],
            (((c, n, z), int(score(Prefix(bool(c), n, z), 2)[0] <= 2),
              int(literal_score(c, n, z, 2) <= 2)) for c, n, z in seeds))
    # For ±phi, failure at n=6 and budget two persists by monotonicity.
    # At magnitude ten q_0 would exceed two. At 1 and -2 use powers of two.
    capped = [(0, 6949403065, 3), (1, 6949403065, 3),
              (0, 2**32, 2), (0, 10*2**32, 3), (1, 2**33, 2)]
    compare("Capped scores", lines[6],
            (((c, 32, z), capped_score(Prefix(bool(c), 32, z)), v) for c, z, v in capped))
    compare("Long recurrence checks", lines[7], long_cases())
    compare("Least codes", lines[8],
            (((c, n, z), first_code(Prefix(bool(c), n, z)), literal_code(c, n, z))
             for c, n in product(range(2), range(13))
             for z in (0, 2**n, 3*2**n//2, 2*2**n, 5*2**n//2, 4*2**n, 10*2**n)))
    cases = [(0, 32, 6949403065, 1048709), (1, 32, 6949403065, 1048709),
             (0, 8, 414, 5), (0, 9, 828, 5), (0, 24, 2**25, 3), (1, 24, 2**25, 3),
             (0, 0, 0, 40), (0, 1, 0, 40), (0, 2, 0, 40), (1, 3, 16, 15),
             (0, 15, 0, 139), (0, 5, 0, 0), (0, 7, 0, 7), (0, 20, 0, 63)]
    compare("Individual code trials", lines[9],
            (((c, n, z, j), int(trial(Prefix(bool(c), n, z), j) is not None),
              int(literal_trial(c, n, z, j))) for c, n, z, j in cases))
    compare("Decoded words", lines[10], word_cases())
    compare("Order-filtered codes", lines[11],
            (((c, k, n, z), first_code(Prefix(bool(c), n, z), k), literal_code(c, n, z, k))
             for c, k in product(range(2), range(4)) for n in (0, 1, 2, 3, 8, 15, 23, 32)
             for z in (2**n, 3*2**n//2, 2*2**n, 5*2**n//2, 4*2**n, 10*2**n)))


if __name__ == "__main__":
    main()
