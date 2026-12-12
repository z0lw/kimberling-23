"""Examples corroborate computations. Their general proofs are in the notes."""
from fractions import Fraction
from itertools import islice
from math import isqrt
from unittest import TestCase

from scripts.criterion import Prefix, capped_score, cutoff, score
from scripts.nonmember import Data, cuts, decimal_prefix, first_large_or_fail


class SearchBound(TestCase):
    def test_exact_transitions(self):
        self.assertEqual(cutoff(0), 0)
        for k in range(2, 9):
            bound = k**(k*(2*k+1))
            first = isqrt(bound - 1)
            self.assertEqual(cutoff(first - 1), k-1)
            self.assertEqual(cutoff(first), k)

    def test_empty_search_and_capping(self):
        for neg in (False, True):
            vals = []
            for n in list(range(40)) + [64, 128]:
                p = Prefix.golden(n, neg)
                value = capped_score(p)
                self.assertEqual(value, min(cutoff(n)+1, score(p, 3)[0]))
                vals.append(value)
            self.assertEqual(vals, sorted(vals))
        self.assertEqual(capped_score(Prefix.rational(1000, 30)), 2)
        self.assertEqual(capped_score(Prefix.rational(1000, 31)), 3)


class Algebraic(TestCase):
    def test_cubic_traces_and_rounding(self):
        T = [3, 3, 15]
        for _ in range(160):
            T.append(3*T[-1] + 3*T[-2] + T[-3])
        m = [T[j]+1 for j in range(6, len(T))]
        y = [T[j]+T[j-1]+1 for j in range(6, len(T))]
        self.assertEqual(list(zip(m[:2], y[:2])), [(3244, 4087), (12478, 15721)])
        for i, (index, value) in enumerate(zip(m, y)):
            # Two strict integer inequalities, no approximate value of 2^(1/3).
            self.assertLess(value**3, 2*index**3)
            self.assertLess(2*index**3, (value+1)**3)
            self.assertGreater(index, m[i-1] if i else 0)
            if i >= 4:
                # (X-1)(X^3 - 3X^2 - 3X - 1) = X^4 - 4X^3 + 2X + 1.
                for u in (m, y):
                    self.assertEqual(u[i], 4*u[i-1] - 2*u[i-3] - u[i-4])


class Exclusion(TestCase):
    def test_threshold_step_must_double(self):
        self.assertIsNone(first_large_or_fail(Data((9, 20), (2, 1)), Fraction(37)))
        self.assertEqual(first_large_or_fail(Data((9, 20), (2, 2)), Fraction(37)), 58)
        self.assertEqual(first_large_or_fail(Data((9, 20), (2, 2)), Fraction(15)), 20)

    def test_cut_containment_and_gaps(self):
        u, v = Fraction(1, 2), Fraction(3, 4)
        for j, cut in enumerate(islice(cuts(), 5), 1):
            self.assertEqual(cut.number, j)
            self.assertEqual(first_large_or_fail(cut.data, 4/(v-u)), cut.q)
            self.assertLess(u, cut.lo)
            self.assertLess(cut.h, cut.q * cut.lo)
            self.assertLess((cut.q+1) * cut.hi, cut.h+1)
            self.assertLess(cut.hi, v)
            self.assertEqual((cut.hi-cut.lo)/2, Fraction(1, (8*cut.q)**(j+2)))
            u, v = cut.lo, cut.hi

    def test_decimal_interval(self):
        expected = "1.969232502775194703787029372317355351889239141514750745052840172463391012"
        self.assertEqual(decimal_prefix(72), (expected, 3))
        self.assertEqual(decimal_prefix(0)[0], "1")
        with self.assertRaises(ValueError):
            decimal_prefix(-1)
