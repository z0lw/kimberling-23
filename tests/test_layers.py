"""Check the interval certificates directly against integer floor values."""
from fractions import Fraction as F
from itertools import islice
from math import ceil, floor
from random import Random
from unittest import TestCase

from scripts.layers import Cell, Data, Interval, Layer, decimal_prefix, examples, probes, process


def exact_values(u: Interval, q: int) -> tuple[int, int]:
    """Choose a common index from the cell and evaluate both slope endpoints."""
    r = u.negative_inverse()
    index = abs(floor(q*(u.low+u.high)/2))
    return floor(index*r.low), floor(index*r.high)


class LayerTests(TestCase):
    def check_path(self, layer, result):
        self.assertIsNotNone(result)
        self.assertLessEqual(len(result.forced), 2)
        self.assertGreater(len(result.path), 1)
        self.assertEqual(result.forced[-1], result.end.n)
        for i, c in enumerate(result.path):
            u, q = layer.interval(c), layer.q(c.n)
            if i:
                self.assertEqual(c.n, 1+result.path[i-1].n)
                self.assertTrue(layer.interval(result.path[i-1]).contains(u))
            target = q if u.high < 0 else -q
            self.assertEqual(exact_values(u, q), (target, target))
        # Directly exclude any possible positive multiplier throughout the
        # final interval, in both signs. These inequalities allow even the
        # two artificial closed endpoints of each floor window.
        u, v = layer.interval(result.end), result.symbol
        small = min(abs(u.low), abs(u.high))
        large = max(abs(u.low), abs(u.high))
        shift = int(u.low > 0)
        self.assertGreater(ceil((v-shift)*small), floor((v+1-shift)*large))

    def test_reference_roots_and_lower_orders(self):
        for k in (2, 3, 6, 10):
            layer = Layer(k)
            a, b = layer.radix, layer.base
            poly = [1]
            for i in range(1, k+1):
                mul = a**i
                poly = [x - mul*y for x, y in zip([0]+poly, poly+[0])]
            for n in range(1, 20):
                q = layer.q(n)
                self.assertEqual(q, sum(a**(j*n) for j in range(1, k+1)))
                self.assertLessEqual(b**n, q)
                self.assertLessEqual(q, 2*b**n)
                self.assertEqual(sum(c*layer.q(n+i) for i, c in enumerate(poly)), 0)
            for neg in (False, True):
                c = layer.root(neg)
                n = k*(c.n+2)
                # All but the smallest exponential. This approaches Q in ratio
                # but stays arbitrarily far in the integer alphabet.
                self.check_path(layer, layer.exclude(c, layer.q(n)-a**n))
                self.check_path(layer, layer.exclude(c, b**n))

    def test_required_and_excluded_values(self):
        cases = set()
        for k in (2, 3, 4, 9):
            l = Layer(k)
            for neg in (True, False):
                c = l.root(neg)
                v = l.q(c.n+4)
                self.assertIsNone(l.exclude(c, v))
                for y in (1, -1):
                    for e in (1, l.q(c.n)//3, 30*l.q(c.n+1)):
                        result = l.exclude(c, v+y*e)
                        self.check_path(l, result)
                        cases.add(result.case)
                for q in (v//2, 2*v, 10*v, v//5, v*3//2):
                    result = l.exclude(c, q)
                    self.check_path(l, result)
                    cases.add(result.case)
        self.assertEqual(cases, {"small", "near", "large", "offset"})

    def test_boundaries_and_many_siblings(self):
        rng = Random(2341)
        for t in [F(1, 200), F(1, 3), F(1, 2), F(100, 101), F(999, 1000)]:
            delta = min(t, 1-t)/101
            l = Layer(3, t, delta, floor(10/delta**3)+1)
            for neg in [True, False]:
                root = l.root(neg)
                low, high = l.bounds(l.interval(root), root.n+1)
                self.assertGreaterEqual(high-low+1, floor(l.w*l.base/3))
                for j in [low, rng.randint(low, high), high]:
                    c = Cell(root.n+1, j)
                    v = l.q(c.n+2)
                    # Hit both sides of each threshold, including the change
                    # in j at delta*Q_n and the close-offset regime.
                    for e in [delta, 1-delta**2, 1+delta**2, 2, F(5)]:
                        for q in [floor(v*e)-1, floor(v*e), ceil(v*e), ceil(v*e)+1]:
                            self.check_path(l, l.exclude(c, q))
                    for _ in range(8):
                        d = rng.randint(l.q(c.n), floor(v*delta**2/2))
                        self.check_path(l, l.exclude(c, v+d))
                        self.check_path(l, l.exclude(c, v-d))

    def test_eventual_geometric_choices(self):
        for k in [2, 4, 7]:
            l = Layer(k)
            for neg in [True, False]:
                c = l.root(neg)
                for _ in range(20):
                    v = ceil(8/l.w)*l.base**c.n
                    step = l.geometric_child(c)
                    y = -v if neg else v
                    self.assertTrue(l.interval(c).contains(l.interval(step)))
                    self.assertEqual(exact_values(l.interval(step), v), (y, y))
                    c = step

    def test_slow_growth_and_irregular_candidates(self):
        l = Layer(4)
        c = l.root()
        data = Data((1, 2), (-1, 2))
        self.assertEqual(list(islice(probes(data, 100), 10)), [2**j+1 for j in range(10)])
        for d in [data, Data((1, 4, 9), (1, -3, 3)), Data((1, 2), (1, 1))]:
            self.check_path(l, process(l, c, d))
        for d in [Data((1,), (0,)), Data((1, 3), (-3, 2)), Data((2, 2), (0, 1))]:
            self.assertIsNone(process(l, c, d))
        with self.assertRaises(ValueError):
            process(Layer(2), c, data)

    def test_certified_prefixes(self):
        for k in [2, 3, 4, 5]:
            l = Layer(k)
            for neg in [True, False]:
                first = list(islice(examples(l, neg), 5))
                for _, result in first:
                    self.check_path(l, result)
                prefix, n = decimal_prefix(l, 100, neg)
                region = l.interval(first[n-1][1].end).negative_inverse()
                start = abs(F(prefix))
                for r in (region.low, region.high):
                    self.assertTrue(start <= abs(r) < start+F(1, 10**100))
        self.assertEqual(decimal_prefix(Layer(3), 50)[0],
                         "1.50000000000000225000000000000314817044021369035727")
