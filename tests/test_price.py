"""The stored prices, the criterion (*) against the direct definition, and the root cases of the trees."""
import json
import random
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checkers"))
import run_price
from run_price import exact_weights, star_forests

stored = lambda name: json.loads((ROOT / "expected" / f"{name}.json").read_text())


def prices():
    return {(r["n"], r["d"]): F(r["price"]) for r in stored("prices_small") + stored("prices_large")}


# The direct definition of exactness (all labelings, all losses), independent of the criterion (*).
def labelings(n, d):
    """Non-constant labelings with at most d labels, one per renaming."""
    def grow(x, k):
        if len(x) == n:
            if k > 1:
                yield tuple(x)
            return
        for c in range(min(k + 1, d)):
            yield from grow(x + [c], max(k, c + 1))
    return list(grow([0], 1))


def fails(m, n, x, f):
    """True if some loss of at most f results leaves no agent with a received 1 and more than f zeros."""
    ones, zeros, equal = [0] * n, [0] * n, []
    for (a, b), k in m.items():
        if x[a] == x[b]:
            ones[a] += k
            ones[b] += k
            equal += [(a, b)] * k
        else:
            zeros[a] += k
            zeros[b] += k
    if any(o > f and z > f for o, z in zip(ones, zeros)):
        return False
    for r in range(f + 1):
        for F in combinations(equal, r):
            lost = [0] * n
            for a, b in F:
                lost[a] += 1
                lost[b] += 1
            if not any(o > l and z + l > f for o, z, l in zip(ones, zeros, lost)):
                return True
    return False


def exact(m, n, f, xs):
    return not any(fails(m, n, x, f) for x in xs)


class Price(unittest.TestCase):
    def test_stored_result(self):
        self.assertEqual(run_price.main(), stored("prices_small"))

    def test_scaled_condition_agrees_with_the_direct_definition(self):
        rng, seen = random.Random(1), set()
        for _ in range(1500):
            n = rng.choice((3, 4, 5))
            d, f = rng.randint(2, n - 1), rng.randint(1, 4)
            g = {e: rng.choice((0, 1, f, f + 1, f + 1)) for e in combinations(range(n), 2)}
            scaled = exact_weights(n, d, {f"{a}{b}": F(k, f + 1) for (a, b), k in g.items()})
            self.assertEqual(scaled, exact(g, n, f, labelings(n, d)), (n, d, f, g))
            seen.add(scaled)
        self.assertEqual(seen, {True, False})

    def test_known_minima_respect_the_price(self):
        rows = stored("exhaustive_minima")["exhaustive_minima"]
        price = prices()
        used = [r for r in rows if (r["n"], r["d"]) in price]
        self.assertEqual(len(used), 21)
        for r in used:
            self.assertEqual(r["fewest"], -(-price[r["n"], r["d"]] * (r["f"] + 1) // 1))  # equality in every case

    def test_formulas_for_one_and_two_more_agents_than_labels(self):
        for r in stored("prices_small") + stored("prices_large"):
            n, k = r["n"], r["n"] - r["d"]
            if k <= 2:
                self.assertEqual(F(r["price"]), comb(n, 2) if k == 1 else F(comb(n, 2) + (n + 1) // 2, 2))

    def test_two_labels_formula_for_six_to_nine_agents(self):
        price = prices()
        for n in (6, 7, 8, 9):
            self.assertEqual(price[n, 2], n - F(1, 2))
            for t in range(1, 200):
                self.assertEqual(-(-price[n, 2] * t // 1), t * n - t // 2)

    def test_root_cases(self):
        self.assertEqual([len(list(star_forests(n))) for n in range(2, 9)], [1, 1, 2, 2, 4, 4, 7])
        for f in star_forests(7):
            self.assertEqual({v for e in f for v in e}, set(range(7)))

    def test_heavy_pairs_and_star_forests(self):
        """A cover of the agents by pairs that is minimal under inclusion has no path of three pairs and no triangle."""
        from itertools import combinations
        for n in (3, 4, 5):
            pairs, shapes = list(combinations(range(n), 2)), set()
            covers = [s for k in range(1, n) for s in map(frozenset, combinations(pairs, k)) if {v for e in s for v in e} == set(range(n))]
            for s in covers:
                if any(s - {e} in covers for e in s):
                    continue
                degree = {v: sum(v in e for e in s) for v in range(n)}
                self.assertTrue(all(min(degree[a], degree[b]) == 1 for a, b in s))
                shapes.add(tuple(sorted((degree[v] for v in range(n) if degree[v] > 1), reverse=True)) + (len(s),))
            self.assertEqual(len(shapes), len(list(star_forests(n))))


if __name__ == "__main__":
    unittest.main()
