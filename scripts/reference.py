"""Small direct model of the definitions. Independent of the seed algorithm.

Use small bounds only: the search explicitly enumerates all admissible words.
"""
from __future__ import annotations
from functools import lru_cache
from itertools import permutations
from math import prod
from typing import Iterator, Sequence


@lru_cache(maxsize=8192)
def allowed(c: int, n: int, z: int, q: int) -> bool:
    """Run the multiplier and bit-level loops in the stated order."""
    for m in range(1, q+1):
        for k in range(n+1):
            scale = 2**k
            part = z // 2**(n-k)
            if part <= scale:
                continue
            if not (q * scale <= m * (part+1) + c * scale and
                    m * part + c * scale <= (q+1) * scale):
                break
        else:
            return True
    return False


def words(c: int, n: int, z: int, B: int, d: int, *, doubling: bool = False) -> Iterator[tuple[int, ...]]:
    def visit(prefix: tuple[int, ...]) -> Iterator[tuple[int, ...]]:
        length = len(prefix)
        if length == n+d:
            yield prefix
            return
        end = min(B**(length+1), B * prefix[-1]) if prefix else B
        start = 1 if not prefix else prefix[-1] + 1
        for q in range(start, end+1):
            if doubling and prefix and q < 2 * prefix[-1]:
                continue
            if allowed(c, n, z, q):
                yield from visit(prefix + (q,))
    yield from visit(())


def gram_det(word: Sequence[int], n: int, d: int) -> int:
    """Form H^T H exactly and use the Leibniz definition of determinant."""
    if len(word) != n+d:
        raise ValueError("wrong block length")
    I = range(d+1)
    g = [[sum(word[k+i] * word[k+j] for k in range(n)) for j in I] for i in I]
    result = 0
    for p in permutations(I):
        inversions = sum(p[i] > p[j] for i in I for j in range(i+1, d+1))
        result += (-1)**inversions * prod(g[i][p[i]] for i in I)
    return result


def literal_test(c: int, n: int, z: int, B: int, d: int, *, doubling: bool = False) -> bool:
    return any(gram_det(w, n, d) == 0 for w in words(c, n, z, B, d, doubling=doubling))


def literal_score(c: int, n: int, z: int, limit: int | None = None, *, doubling: bool = False) -> int:
    """Same truncation convention as the fast score."""
    cap = n if limit is None else min(n, limit+1)
    for k in range(cap):
        for B in range(k+1):
            for d in range(k+1):
                if literal_test(c, n, z, B, d, doubling=doubling):
                    return k
    return cap


def determinant(rows: Sequence[Sequence[int]]) -> int:
    """Small square determinant by recursive Laplace expansion."""
    if not rows:
        return 1
    return sum((-1)**j * a * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]))


def literal_trial(c: int, n: int, z: int, code: int) -> bool:
    """A second decoding method, Cramer's rule and exact interval comparisons."""
    if code <= 0:
        return False
    seed = [i for i, v in enumerate(reversed(format(code, "b")), 1) if v == "1"]
    d, odd = divmod(len(seed), 2)
    if not d or odd:
        return False
    g = [seed[i:i+d] for i in range(d)]
    det = determinant(g)
    if not det:
        return False
    coef = [determinant([row[:j]+[seed[d+i]]+row[j+1:] for i, row in enumerate(g)])
            for j in range(d)]
    block = seed[:d]
    for i in range(n+d):
        num = sum(coef[j]*block[i+j] for j in range(d))
        if num % det:
            return False
        block.append(num // det)
    if block[:2*d] != seed or any(a >= b for a, b in zip(block, block[1:])):
        return False
    for q in block:
        if z <= 2**n:
            continue
        # An integer in [a, b] exists iff floor(b) >= a. The inequalities
        # use unreduced integer products and the largest possible multiplier.
        m = min(q, (q+1-c)*2**n // z)
        if m < 1 or m*(z+1) < (q-c)*2**n:
            return False
    return True


def literal_code(c: int, n: int, z: int, max_order: int | None = None) -> int:
    return min([n+1] + [j for j in range(1, n+1)
                        if (max_order is None or format(j, 'b').count('1') // 2 <= max_order)
                        and literal_trial(c, n, z, j)])
