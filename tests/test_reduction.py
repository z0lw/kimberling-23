from fractions import Fraction
from itertools import islice, product
from math import floor
from unittest import TestCase

from scripts.criterion import Prefix
from scripts.reduction import (Anchor, candidates, choose_ratio, exclude, magnitudes,
                               reciprocal, reduce_prefix)


def bit_at_a_time(bits, initial, ratio=None):
    """Literal infinite-map rule, stopping after the required output length."""
    target = initial.n + len(bits)
    cell = initial
    b = choose_ratio(initial, ratio)
    anchor = Anchor.choose(cell, b)
    data = candidates()
    j = 0
    for bit in bits:
        if cell.n >= target:
            break
        if bit == "0":
            cell = anchor.prefix(cell.n+1)
        else:
            j += 1
            cell, _ = exclude(cell, next(data))
            zeros = (j+1)*cell.n
            cell = Prefix(cell.negative, cell.n + zeros, cell.z << zeros)
            anchor = Anchor.choose(cell, b)
    return cell.truncated(target)


class Anchors(TestCase):
    def test_intervals_are_nested_and_away_from_boundaries(self):
        for n, z in [(1, 3), (3, 27), (8, 257), (0, 31), (0, 10**12)]:
            for negative in [False, True]:
                p = Prefix(negative, n, z)
                a = Anchor.choose(p)
                lo, hi = magnitudes(p)
                self.assertLess(Fraction(a.b**(a.ell-1), a.b**a.ell-1), 1/hi)
                for left, right in islice(a.intervals(), 5):
                    self.assertTrue(lo < left < right < hi)
                    lo, hi = left, right
                for depth in [n+1, n+17, n+143, n+521]:
                    out = a.prefix(depth)
                    self.assertEqual(out.truncated(n), p)
                    l, u = magnitudes(out)
                    self.assertLessEqual(l, lo)
                    self.assertLessEqual(hi, u)

    def test_integer_floor_certificate_for_each_sign(self):
        # Compute the integer indices via the finite part of b^k X.
        # Both endpoints of a rational enclosure must give the stated floors.
        for negative in [False, True]:
            for n, z in [(1, 3), (3, 9), (5, 393), (0, 80)]:
                a = Anchor.choose(Prefix(negative, n, z))
                b, d = a.b, 1 << a.p
                lo, hi = next(islice(a.intervals(), 4, 5))
                if negative:
                    lo, hi = -hi, -lo
                last = 0
                for k in range(75):
                    v = sum(b**(k-a.ell*p) for p in (1, 2, 6, 24) if a.ell*p <= k)
                    j = abs(a.a*b**k - v)
                    self.assertGreater(j, last)
                    last = j
                    value = (-1 if negative else 1) * d*b**k
                    self.assertEqual((floor(lo*j), floor(hi*j)), (value, value))


class Reduction(TestCase):
    def test_both_kinds_of_failures(self):
        p = Prefix(False, 2, 7)
        half = Prefix(False, 3, 14)
        self.assertEqual(exclude(p, (1, 2, 4, 8)), (half, None))
        self.assertEqual(exclude(p, (2, 3)), (half, None))

    def test_rejected_terms_are_impossible_throughout_cell(self):
        data = list(islice(candidates(), 180)) + [
            (1, 3, 8, 21), (1, 700), (1, 4, 9, 16, 25, 36)]
        for n, z in [(0, 4), (1, 3), (8, 257), (12, 44001)]:
            for sign in [False, True]:
                p = Prefix(sign, n, z)
                for entry in data:
                    result, q = exclude(p, entry)
                    self.assertGreater(result.n, p.n)
                    self.assertEqual(result.truncated(p.n), p)
                    if q is not None:
                        left, right = reciprocal(result)
                        m = q - int(sign)
                        self.assertLess(floor(m*left), m*left)
                        self.assertLess((m+1)*right, floor(m*left)+1)
                        self.assertFalse(result.allows(q))

    def test_prefix_rule(self):
        for sign in [False, True]:
            p = Prefix(sign, 1, 3)
            for word in product("01", repeat=7):
                s = "".join(word)
                out = reduce_prefix(s, p)
                self.assertEqual(out, bit_at_a_time(s, p))
                self.assertEqual(out.truncated(p.n + 6), reduce_prefix(s[:-1], p))
            for s in ["0"*87, "0"*29 + "10"*101, "1"*435, "100"*404]:
                out = reduce_prefix(s, p)
                self.assertEqual(out, bit_at_a_time(s, p))
                for k in [0, 1, 8, 17, 55, len(s)-1]:
                    self.assertEqual(out.truncated(p.n+k), reduce_prefix(s[:k], p))

    def test_prescribed_ratios(self):
        for b in [2, 3, 4, 5, 6, 7, 9, 11, 50]:
            for negative in [False, True]:
                # The entire cell is below b even when the margin is tiny.
                p = Prefix(negative, 10, (b << 10) - 2)
                a = Anchor.choose(p, b)
                self.assertEqual(a.b, b)
                lower, upper = reciprocal(p)
                self.assertLess(Fraction(b**(a.ell-1), b**a.ell-1), lower)
                self.assertLess(upper, 1)
                left, right = next(islice(a.intervals(), 4, 5))
                if negative:
                    left, right = -right, -left
                for k in range(1+25*a.ell):
                    v = sum(b**(k-pow_) for j in [1, 2, 6, 24]
                            if (pow_ := j*a.ell) <= k)
                    m = abs(a.a*b**k - v)
                    y = (-1 if negative else 1)*(1 << a.p)*b**k
                    self.assertEqual((floor(left*m), floor(right*m)), (y, y))
                for w in ["0"*143, "010"*100, "1"+"0"*400, "01"*500]:
                    self.assertEqual(reduce_prefix(w, p, b), bit_at_a_time(w, p, b))

    def test_reject_invalid_inputs(self):
        for b in (1, 2, -2, 2.5):
            with self.assertRaises(ValueError):
                reduce_prefix("", Prefix(False, 1, 3), b)

        for s, p in [("011x", Prefix(False, 1, 3)), ("1", Prefix(True, 1, 2))]:
            with self.assertRaises(ValueError):
                reduce_prefix(s, p)
