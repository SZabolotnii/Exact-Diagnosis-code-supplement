"""The construction for five agents (Proposition 5.5)."""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import five_agents

stored = lambda name: json.loads((ROOT / "expected" / f"{name}.json").read_text())


class Five(unittest.TestCase):
    def test_stored_result(self):
        result = five_agents.main()
        self.assertEqual(result["failures"], [])
        self.assertEqual(json.loads(json.dumps(result)), stored("five_agents"))

    def test_formula_against_the_exhaustive_minima(self):
        rows = stored("exhaustive_minima")["exhaustive_minima"]
        used = [r for r in rows if (r["n"], r["d"]) == (5, 2)]
        self.assertGreaterEqual(len(used), 5)
        for r in used:
            self.assertEqual(r["fewest"], -(-14 * (r["f"] + 1) // 3))

    def test_a_worse_base_gives_a_witness(self):
        g = five_agents.graph(five_agents.B)
        for e in five_agents.ORDER:
            rows, bad = five_agents.common({**g, e: g[e] - 1}, five_agents.graph(five_agents.R[1]), 1)
            self.assertIsNotNone(bad)


if __name__ == "__main__":
    unittest.main()
