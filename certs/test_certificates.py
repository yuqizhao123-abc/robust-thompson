"""Regression tests for the finite table and the arbitrary-instance construction."""
from collections import Counter
from copy import deepcopy
import json
import random
import unittest

if __package__:
    from . import check, generate, solve
else:
    import check
    import generate
    import solve


class TableTests(unittest.TestCase):
    def test_complete_catalog(self):
        rows = json.loads(check.PATH.read_text(encoding="utf-8"))
        self.assertEqual(len(rows), 119)
        self.assertEqual(rows, list(generate.generate()))
        check.check_catalog(rows)

    def test_corruption(self):
        rows = list(generate.generate())
        for key, bad in (("R", [0, 0]), ("F", [0, 1]), ("M", [0, 1]),
                         ("source", [1, 1]), ("target", [2]), ("crossing", [[0, 1, 1]]),
                         ("rcycles", [[1, 0]]), ("cycles", [[1], [1]])):
            tampered = deepcopy(rows)
            tampered[0][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.check_catalog(tampered)
        for bad in (rows[:-1], rows + [rows[0]]):
            with self.assertRaises(ValueError):
                check.check_catalog(bad)
        rows[1]["internal"] = [[0, 0], [1, 2]]
        with self.assertRaises(ValueError):
            check.check_catalog(rows)

    def test_six_point_example(self):
        for x, expected in ((0, [(0, 5, 4, 2), (1, 3)]), (2, [(0, 2, 5), (1, 3, 4)])):
            piece = generate.PAIRS[2].append(generate.PAIRS[1], x)
            inv = check.inverse(piece.R)
            self.assertEqual([inv[z] for z in piece.F], generate.images(6, expected))
            if x == 2:
                sigma = generate.images(6, [(1, 4)])
                R, F = ([sigma[z] for z in p] for p in (piece.R, piece.F))
                self.assertEqual(check.cycle_type(R), [1, 5])
                self.assertEqual(check.cycle_type(F), [1, 5])
                inv = check.inverse(R)
                self.assertEqual([inv[z] for z in F], generate.images(6, expected))


class ProductTests(unittest.TestCase):
    def verify(self, lam, mu):
        g = solve.representative(mu)
        result = solve.solve(lam, g)
        check.check_product(result, lam, g)
        return result

    def test_paper_example(self):
        lam, mu = [211, 207, 1], [30, 22] * 8 + [1] * 3
        plan = solve.decompose(mu[:-3], 0, False)
        self.assertEqual(Counter(plan.free.values()), {6: 8, 4: 40})
        solve.group_source(plan, lam, 3, False)
        self.assertEqual(plan.parts(), {1: 1, 2: 182, 3: 17})
        self.verify(lam, mu)

    def test_moved_support_cutoff(self):
        lam = [1] * 49 + [356]  # n - 4k = 205
        for moved in ([], [2, 2], [2, 4], [2, 6], [4, 4], [2, 136], [135, 3],
                      [139], [5] * 28, [2, 142], [199, 199]):
            with self.subTest(moved=moved):
                self.verify(lam, moved + [1] * (sum(lam) - sum(moved)))
        for r in range(8):
            self.verify([405 + r], [405] + [1] * r)

    def test_absorber(self):
        for s in range(2, 14):
            q = 6 if s in (2, 5) else 2
            mu = [s] * (q * (1 + 400 // (s * q))) + [2, 4]
            with self.subTest(s=s):
                self.assertEqual(solve.decompose(mu, 0, False).absorbed, s)
                self.verify([sum(mu)], mu)
        # Every free block is used in a join. Absorb into the first such join.
        self.verify([405], [2, 4, 399])

    def test_ones_saturated(self):
        for s in range(2, 14):
            q = 6 if s in (2, 5) else 2
            f = (s * q + 3) // 4
            mu = [s] * (q * (1 + 440 // (s * q)))
            self.verify([1] * f + [sum(mu) - f], mu)

    def test_both_repairs(self):
        cases = [
            ([5] * 399 + [7] * 3, [2] * 1008, "L14-2-extra", 1),
            ([4] * 199 + [404], [6] * 200, "L14-6-extra", 33),
        ]
        for lam, mu, key, count in cases:
            plan = solve.decompose(mu, 0, False)
            solve.match(plan, lam)
            self.assertEqual(plan.names.count(key), count)
            self.verify(lam, mu)
        self.verify([211, 209], [2] * 210)  # overshoot by two still lies in the interval

    def test_rejection(self):
        g = list(range(404))
        for bad in ([1, 0] + g[2:], [0] * len(g), g[:-1], [False] + g[1:]):
            with self.assertRaises(ValueError):
                solve.solve([404], bad)
        for bad in ([208], [0, 404], [], [True, 403]):
            with self.assertRaises(ValueError):
                solve.solve(bad, g)
        witness = self.verify([404], [1] * 404)
        with self.assertRaises(ValueError):
            check.check_product(witness, [403, 1], g)
        with self.assertRaises(ValueError):
            check.check_product(witness, [404], [1, 2, 0] + g[3:])
        witness["x"][1], witness["x"][2] = witness["x"][2], witness["x"][1]
        with self.assertRaises(ValueError):
            check.check_product(witness)

    def test_random_relabelings(self):
        rng = random.Random(147)
        for trial in range(1000):
            k = rng.randint(1, 210)
            n = 4 * k + rng.choice((205, 206, 211, 400, 405, 420, 442, 500))
            cuts = [0] + sorted(rng.sample(range(1, n), k - 1)) + [n]
            lam = [b - a for a, b in zip(cuts, cuts[1:])]
            mode = trial % 6
            if mode == 0:
                mu = [1] * n
            elif mode == 1:
                mu = [rng.randrange(2, 12) for _ in range(rng.randint(1, 11))]
            elif mode in (2, 3):
                mu, left = [], n
                while left:
                    d = rng.randint(1, min(left, 13) if mode == 2 else left)
                    mu.append(d)
                    left -= d
            elif mode == 4:
                s = rng.randint(2, 13)
                mu = [s] * (n // s)
            else:
                mu = [2, 4] + [21] * ((n - 6) // 21)
            if (sum(mu) - len(mu)) % 2:
                mu.remove(next(x for x in mu if x % 2 == 0))
            mu.extend([1] * (n - sum(mu)))
            p = list(range(n))
            rng.shuffle(p)
            g = [None] * n
            for a, b in enumerate(solve.representative(mu)):
                g[p[a]] = p[b]
            with self.subTest(trial=trial, n=n):
                answer = solve.solve(lam, g)
                self.assertEqual([answer["x"][z] for z in answer["y"]], g)
                for factor in (answer["x"], answer["y"]):
                    self.assertEqual(sorted(map(len, solve.orbits(factor))), sorted(lam))


if __name__ == "__main__":
    unittest.main()
