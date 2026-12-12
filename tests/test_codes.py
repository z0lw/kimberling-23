from fractions import Fraction
from itertools import product
from unittest import TestCase

from scripts.codes import encode, first_code, positions, rational_pairs, trial
from scripts.criterion import Prefix
from scripts.golden import certify
from scripts.reference import literal_code, literal_trial


class LeastCodes(TestCase):
    def test_bit_positions(self):
        self.assertEqual(positions(0), ())
        self.assertEqual(encode((1, 3, 8, 21)), 1048709)
        for j in range(1, 2048):
            seed = positions(j)
            self.assertEqual(seed, tuple(i+1 for i in range(j.bit_length()) if (j >> i) & 1))
            if j.bit_count() % 2 == 0:
                self.assertEqual(encode(seed), j)
        for seed in [(), (0, 1), (1,), (3, 3), (2, 1)]:
            with self.assertRaises(ValueError):
                encode(seed)
        with self.assertRaises(ValueError):
            positions(-1)

    def test_order_filter(self):
        p = Prefix.golden(32)
        for sign in (False, True):
            for k in range(4):
                prefix = Prefix(sign, p.n, p.z)
                seq = [first_code(prefix.truncated(n), k) for n in range(33)]
                self.assertEqual(seq, sorted(seq))
                self.assertEqual(seq[-1], literal_code(int(sign), p.n, p.z, k))
                if k == 0:
                    self.assertEqual(seq, list(range(1, 34)))
        with self.assertRaises(ValueError):
            first_code(p, -1)

    def test_golden_exclusions(self):
        for negative, j, count in ((False, 1048709, 2057), (True, 4211288, 4247)):
            cert = certify(negative)
            self.assertEqual((cert.code, cert.examined), (j, count))

    def test_independent_cramer_rule(self):
        for n, c in product((0, 1, 3, 6, 12), (0, 1)):
            for z in (0, 2**n, 7*2**n//5, 2**(n+1), 33*2**n//8):
                p = Prefix(bool(c), n, z)
                self.assertEqual(first_code(p), literal_code(c, n, z))
                for j in range(128):
                    self.assertEqual(trial(p, j) is not None, literal_trial(c, n, z, j), (p, j))

    def test_early_plateau(self):
        self.assertEqual(first_code(Prefix.golden(5)), 5)
        self.assertEqual(first_code(Prefix.golden(8)), 5)
        self.assertEqual(first_code(Prefix.golden(9)), 10)
        self.assertEqual(first_code(Prefix.golden(32)), 33)
        law = trial(Prefix.golden(64), 1048709)
        self.assertEqual(law.numerators, (-1, 3))
        self.assertEqual(law.word[:8], (1, 3, 8, 21, 55, 144, 377, 987))
        self.assertIsNone(trial(Prefix.golden(64, True), 1048709))

    def test_singular_or_nonintegral_or_decreasing(self):
        p = Prefix(False, 16, 0)
        self.assertIsNone(trial(p, encode((1, 2, 4, 8))))
        j = encode((4, 6))
        self.assertEqual(trial(p.truncated(1), j).word, (4, 6, 9))
        self.assertIsNone(trial(p.truncated(2), j))
        # For 1,2,3,8 the law is y_{i+2} = 7*y_i - 2*y_{i+1}.
        # The next term 5 is integral and positive, but decreases.
        self.assertIsNone(trial(p, encode((1, 2, 3, 8))))

    def test_nesting_and_fallback(self):
        for den in (1, 3, 7):
            for num in range(-30, 31):
                p = Prefix.rational(Fraction(num, den), 36)
                seq = [first_code(p.truncated(n)) for n in range(37)]
                self.assertEqual(seq, sorted(seq))
                self.assertTrue(all(1 <= x <= n+1 for n, x in enumerate(seq)))
                if abs(num) <= den:
                    self.assertEqual(seq, [1, 2] + [3]*35)


class ExactRecovery(TestCase):
    def test_two_cells_one_multiplier(self):
        w = trial(Prefix.rational(2, 16), 3).word
        self.assertEqual(w[:4], (1, 2, 4, 8))
        # The first two closed cells both require m = 1. Even positions
        # give distinct multipliers and the first actual floor is 2.
        pairs = rational_pairs(2, w)
        self.assertEqual(pairs[:4], [(1, 2), (2, 4), (8, 16), (32, 64)])
        self.assertTrue(all(a[0] < b[0] for a, b in zip(pairs, pairs[1:])))
        self.assertTrue(all(b[1] == 4*a[1] for a, b in zip(pairs[1:], pairs[2:])))

    def test_periodic_correction_and_both_signs(self):
        for r in (Fraction(3, 2), Fraction(-3, 2)):
            seed = (1, 2) if r > 0 else (2, 4)
            w = trial(Prefix.rational(r, 90), encode(seed)).word
            pairs = rational_pairs(r, w)
            self.assertTrue(all(a[0] < b[0] for a, b in zip(pairs, pairs[1:])))
            self.assertTrue(all(v == (q if r > 0 else -q) for (_, v), q in zip(pairs, w[::2])))
        # With negative sign, z = -q and m*r = z+1 at these four cells.
        self.assertEqual(rational_pairs(-2, (3, 5, 7, 9)), [(1, -2), (3, -6)])
        shifted = rational_pairs(Fraction(3, 2), tuple(2**i for i in range(1, 19)))
        self.assertTrue(all(v == 2*4**i + 1 for i, (_, v) in enumerate(shifted)))

    def test_nonpersistent_window(self):
        r = Fraction(5, 2)
        w = trial(Prefix.rational(r, 0), encode((1, 2))).word
        with self.assertRaises(ValueError):
            rational_pairs(r, w)
        with self.assertRaises(ValueError):
            rational_pairs(1, (1, 2))
        with self.assertRaises(TypeError):
            rational_pairs(1.5, (1, 2))
