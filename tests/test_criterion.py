from fractions import Fraction
from itertools import product
from unittest import TestCase

from scripts.criterion import Prefix, connection, extend, score, witness
from scripts.reference import allowed, gram_det, literal_score, literal_test


class DigitMasks(TestCase):
    def test_all_shallow_cells(self):
        for n in range(6):
            for z in range(5 * 2**n + 1):
                for c in (0, 1):
                    p = Prefix(bool(c), n, z)
                    for q in range(24):
                        self.assertEqual(allowed(c, n, z, q), p.allows(q), (c, n, z, q))

    def test_truncation_and_nesting(self):
        for r in (Fraction(-9, 7), Fraction(3), Fraction(11, 4), Fraction(0), Fraction(-1)):
            p = Prefix.rational(r, 13)
            for k in range(13):
                earlier = p.truncated(k)
                self.assertEqual(earlier, Prefix.rational(r, k))
                for q in range(1, 80):
                    if p.allows(q):
                        self.assertTrue(earlier.allows(q))

    def test_endpoint_is_closed(self):
        a, b = Prefix.rational(3, 20), Prefix.rational(-3, 20)
        self.assertTrue(a.allows(2))   # m*r = 3 is the artificial upper endpoint for q = 2.
        self.assertTrue(b.allows(4))
        self.assertFalse(a.allows(1))
        self.assertFalse(b.allows(2))
        self.assertTrue(a.allows(3))
        self.assertTrue(b.allows(3))

    def test_small_magnitudes(self):
        for x in (0, 1, -1, Fraction(-3, 5), Fraction(1, 7)):
            for n in range(7):
                p = Prefix.rational(x, n)
                self.assertTrue(all(p.allows(q) for q in range(1, 16)))
                self.assertEqual(score(p, 2)[0], min(2, n))


class RankAndExtension(TestCase):
    def test_late_null_vector(self):
        # Last component of the width-3 kernel vanishes. Only the initial
        # segment is geometric. An algorithm assuming monicity at width 3 fails.
        bad_tail = (1, 2, 4, 8, 16, 19)
        self.assertEqual(gram_det(bad_tail, 4, 2), 0)
        self.assertEqual(gram_det(bad_tail[:-1], 4, 1), 0)
        self.assertNotEqual(gram_det(bad_tail, 5, 1), 0)
        self.assertIsNone(connection(bad_tail[:4]))
        self.assertEqual(connection(bad_tail[:2]), ((2,), 1))

    def test_rational_continuation(self):
        self.assertEqual(connection((4, 6)), ((3,), 2))
        self.assertIsNotNone(extend(Prefix.rational(0, 2), 4, (4, 6)))
        self.assertIsNone(extend(Prefix.rational(0, 3), 4, (4, 6)))

    def test_singular_and_nonsingular(self):
        self.assertEqual(gram_det((), 0, 0), 0)
        self.assertEqual(gram_det((5, 7), 2, 0), 74)
        self.assertEqual(gram_det((1, 2, 6), 2, 1), 4)
        self.assertEqual(gram_det((1, 3, 8, 21, 55), 3, 2), 0)
        self.assertEqual(connection((1, 3, 8, 21)), ((-1, 3), 1))

    def test_independent_scores(self):
        for n in range(5):
            for z, c, doubling in product(range(4 * 2**n + 1), (0, 1), (False, True)):
                got = score(Prefix(bool(c), n, z), 2, doubling=doubling)[0]
                self.assertEqual(got, literal_score(c, n, z, 2, doubling=doubling), (c, n, z))

    def test_budget_three(self):
        for n, z, neg in [(4, 25, False), (4, 25, True), (5, 51, False), (5, 132, True)]:
            p = Prefix(neg, n, z)
            got = score(p, 3)[0]
            self.assertEqual(got, literal_score(int(neg), n, z, 3), p)

    def test_golden_ratio(self):
        p = Prefix.golden(64)
        self.assertEqual(p.z, 29847458893032750101)
        self.assertIsNone(witness(p, 2))
        k, w = score(p, 3, doubling=True)
        self.assertEqual(k, 3)
        self.assertIsNotNone(w)
        self.assertEqual(w.word[:6], (1, 3, 8, 21, 55, 144))
        self.assertEqual(gram_det(w.word, p.n, w.order), 0)
        # At 5 bits the negative cell [51/32, 52/32] still covers 8/5.
        # At 6 bits the lower endpoint 103/64 is already strictly larger.
        coarse = Prefix.golden(5, True)
        fine = Prefix.golden(6, True)
        self.assertTrue(coarse.allows(8))
        self.assertFalse(fine.allows(8))
        self.assertEqual(literal_score(1, 5, 51, 2), 2)
        self.assertEqual(score(coarse, 2)[1].word, (2, 4, 8, 16, 32, 64))
        for n in (6, 12, 24, 48):
            k, w = score(Prefix.golden(n, True), 3)
            self.assertEqual(k, 3)
            self.assertIsNotNone(w)
            self.assertEqual(gram_det(w.word, n, w.order), 0)

    def test_switching_order_in_paper(self):
        a, b = Prefix.golden(8), Prefix.golden(9)
        powers = tuple(3**i for i in range(9))
        self.assertEqual((a.z, b.z), (414, 828))
        self.assertEqual(witness(a, 3).word, powers)
        self.assertEqual(gram_det(powers, 8, 1), 0)
        self.assertEqual([q for q in powers if not b.allows(q)], [81, 243])
        self.assertEqual(witness(b, 3).numerators, (-1, 3))

    def test_sign_and_zero_width(self):
        self.assertFalse(literal_test(0, 2, 7, 2, 0))
        self.assertTrue(literal_test(0, 0, 0, 0, 0))
        for neg in (True, False):
            v = [score(Prefix.golden(k, neg), 3)[0] for k in range(15)]
            self.assertEqual(v, sorted(v))

    def test_large_slope_and_limits(self):
        self.assertEqual(score(Prefix.rational(100, 16), 3), (4, None))
        self.assertEqual(score(Prefix.rational(-100, 3), 3), (3, None))
        self.assertEqual(score(Prefix.rational(1, 0), 0), (0, None))
        with self.assertRaises(TypeError):
            Prefix.rational(1.5, 6)
        with self.assertRaises(ValueError):
            witness(Prefix.golden(5), 5)
