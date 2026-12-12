from fractions import Fraction
from itertools import islice
from unittest import TestCase

from scripts.jumps import block_jumps, candidates, large_symbol, product, inverse, square


class HankelJumps(TestCase):
    def test_complete_height_layers(self):
        first = list(islice(candidates(), 511))
        self.assertEqual(len(set(first)), 511)
        for j, seed in enumerate(first, 1):
            self.assertEqual(len(seed) % 2, 0)
            self.assertEqual(seed[-1], j.bit_length() + 1)
            self.assertEqual(tuple(sorted(set(seed))), seed)

    def test_rejection_without_searching_forever(self):
        with self.assertRaises(ValueError):
            large_symbol((1, 2, 3), Fraction(4))
        self.assertIsNone(large_symbol((1, 2, 4, 8), Fraction(20)))  # nonminimal
        self.assertIsNone(large_symbol((2, 3), Fraction(20)))  # next term nonintegral
        self.assertIsNone(large_symbol((1, 1), Fraction(200)))  # never reaches threshold
        self.assertIsNone(large_symbol((1, -1), Fraction(200)))

    def test_steps_for_minimal_seeds(self):
        cases = [
            (1, lambda n: 3*2**n),
            (2, lambda n: 1+5*n),
            (3, lambda n: (n+1)**2),
            (4, lambda n: (n+1)**3),
            (3, lambda n: (n+1)*2**n + 3**n),
            (4, lambda n: 5**n + 2*(-2)**n + n + 4),
        ]
        for d, seq in cases:
            vals = tuple(seq(i) for i in range(2*d))
            a = square(vals, d, 0)
            inv = inverse(a)
            self.assertIsNotNone(inv)
            self.assertEqual(product(a, inv), tuple(
                tuple(int(i == j) for i in range(d)) for j in range(d)))
            steps = list(islice(block_jumps(vals), 11))
            self.assertEqual(len(steps), 11)
            for i, (offset, block) in enumerate(steps):
                self.assertEqual(offset, 2**i)
                for k in range(d):
                    for j in range(d):
                        self.assertEqual(block[k][j], seq(offset+k+j))

    def test_very_slow_growth(self):
        # A linear walk to this threshold would be infeasible.
        t = 2**512
        self.assertEqual(large_symbol((1, 2, 3, 4), Fraction(t)), t+1)
        self.assertEqual(large_symbol((1, 4, 9, 16, 25, 36), Fraction(t)), (2**256+1)**2)
        self.assertEqual(large_symbol((4, 12), Fraction(12)), 12)
