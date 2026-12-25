"""Damaged certificates are refused by both checkers, also under python3 -O; all 17 originals are accepted."""
import copy
import gzip
import json
import lzma
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checkers"))
import run_price
from run_price import Rejected, star_forests, verify

BIG = ROOT / "certificates/large"
stored = lambda name: json.loads((ROOT / "expected" / f"{name}.json").read_text())


def load(name):
    return json.loads(gzip.decompress((run_price.DATA / f"{name}.json.gz").read_bytes()))


def dump(c):
    return json.dumps(c, separators=(",", ":"))


def inner(t):
    return next(x for x in t if type(x) is list)


def leaf(t):
    while type(t) is list:
        t = t[2][0] if type(t[0]) is str else t[0]
    return t


def damaged():
    """(name, file name, text of the certificate)"""
    c3, c5 = load("n3d2"), load("n5d2")
    # The pair 01 recorded twice, in both directions: a total over records and a matrix of pairs would disagree.
    yield "audit example", "n3d2", dump(c3 | dict(price="2", weights={"01": "-1", "10": "1", "02": "1", "12": "1"}))
    for name, w in (("negative weight", {"01": "-1", "02": "2", "12": "2"}), ("reversed pair", {"10": "1", "02": "1", "12": "1"}),
                    ("both directions", {"01": "1", "10": "1", "02": "1", "12": "1"}), ("loop", {"00": "1", "01": "1", "12": "1"}),
                    ("index out of range", {"01": "1", "02": "1", "13": "1"}), ("extra characters", {"01x": "1", "02": "1", "12": "1"}),
                    ("space in a pair", {" 1": "1", "02": "1", "12": "1"}), ("zero denominator", {"01": "1/0", "02": "1", "12": "1"}),
                    ("negative denominator", {"01": "-1/-1", "02": "1", "12": "1"}), ("not reduced", {"01": "2/2", "02": "1", "12": "1"}),
                    ("decimal", {"01": "1.0", "02": "1", "12": "1"}), ("space in a number", {"01": " 1", "02": "1", "12": "1"}),
                    ("number, not text", {"01": 1, "02": "1", "12": "1"}), ("insufficient", {"01": "1", "02": "2"}),
                    ("other digits", {"01": "\u0661", "02": "1", "12": "1"}), ("wrong total", {"01": "1", "02": "1", "12": "2"}),
                    ("no weights", {})):
        yield name, "n3d2", dump(c3 | dict(weights=w))
    text = dump(c3)
    yield "repeated pair", "n3d2", text.replace('"01":"1"', '"01":"0","01":"1"')
    yield "repeated key", "n3d2", text.replace('"n":3', '"n":4,"n":3')
    yield "data after the end", "n3d2", text + "[]"
    yield "cut text", "n3d2", text[:-1]
    yield "extra key", "n3d2", dump(c3 | dict(note=1))
    yield "n as a fraction", "n3d2", text.replace('"n":3', '"n":3.0')
    yield "n as true", "n3d2", text.replace('"n":3', '"n":true')
    yield "other parameters", "n3d2", dump(c5)
    yield "lower price", "n5d2", dump(c5 | dict(price="4"))
    yield "higher price", "n5d2", dump(c5 | dict(price="5"))

    def tree(name, change):
        t = copy.deepcopy(c5)
        change(t["trees"])
        return name, "n5d2", dump(t)
    first = lambda t: leaf(t[0])
    yield tree("missing root", lambda t: t.pop())
    yield tree("extra root", lambda t: t.append(t[0]))
    yield tree("roots exchanged", lambda t: t.reverse())
    yield tree("missing branch", lambda t: inner(t[1:])[2].pop())
    yield tree("extra branch", lambda t: inner(t[1:])[2].append(first(t)))
    yield tree("no branches", lambda t: inner(t)[2].clear())
    yield tree("empty case", lambda t: t.__setitem__(0, None))
    for name, x in (("constant labeling", "00000"), ("three labels", "01200"), ("short labeling", "0111"), ("not canonical", "10000"),
                    ("labeling as a list", [0, 1, 1, 1, 1])):
        yield tree(name, lambda t: inner(t).__setitem__(0, x))
    for name, h in (("H out of range", "015"), ("H repeated", "0012"), ("H not sorted", "10234"), ("H negative", "-1"), ("another H", "")):
        yield tree(name, lambda t: inner(t).__setitem__(1, h))
    for name, i, v in (("multiplier negative", 1, -1), ("multiplier zero", 1, 0), ("multiplier too large", 1, 10 ** 6), ("multiplier true", 1, True),
                       ("multiplier fractional", 1, 1.0), ("index out of range in a leaf", 0, 99), ("index negative", 0, -1)):
        yield tree(name, lambda t: first(t)["y"][0].__setitem__(i, v))
    yield tree("multiplier missing", lambda t: first(t)["y"].pop())
    yield tree("index repeated", lambda t: first(t).update(y=[[0, 1]] * 5))
    for name, q in (("leaf denominator zero", 0), ("leaf denominator negative", -1), ("leaf denominator larger", 2)):
        yield tree(name, lambda t: first(t).update(q=q))
    yield tree("extra key in a leaf", lambda t: first(t).update(z=1))


class Certificates(unittest.TestCase):
    def test_damaged_certificates_are_rejected(self):
        for name, file, text in damaged():
            with self.subTest(name), self.assertRaises(Rejected):
                verify(file + ".json.gz", gzip.compress(text.encode()))

    def test_files_and_sets(self):
        good = (run_price.DATA / "n3d2.json.gz").read_bytes()
        verify("n3d2.json.gz", good)
        for name, data in (("n4d2.json.gz", good), ("n3d2.json", good), ("n3d2.json.gz", good[:-9]), ("n3d2.json.gz", b""),
                           ("n3d2.json.xz", good)):
            with self.assertRaises(Rejected):
                verify(name, data)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(Rejected):
                run_price.main(tmp)
        self.assertEqual(len(run_price.COMPLETE), 15)
        with self.assertRaises(Rejected):  # an incomplete set
            saved, run_price.COMPLETE = run_price.COMPLETE, run_price.COMPLETE + [(8, 3)]
            try:
                run_price.main()
            finally:
                run_price.COMPLETE = saved

    @unittest.skipIf(sys.flags.optimize, "already optimized")
    def test_the_same_without_assert(self):
        r = subprocess.run([sys.executable, "-B", "-O", "-m", "unittest", "tests.test_certificates.Certificates"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr[-2000:])
        with tempfile.TemporaryDirectory() as tmp:
            _, file, text = next(damaged())
            (Path(tmp) / f"{file}.json.gz").write_bytes(gzip.compress(text.encode()))
            for flags in ([], ["-O"]):
                r = subprocess.run([sys.executable, "-B", *flags, str(ROOT / "checkers/run_price.py"), tmp], capture_output=True, text=True)
                self.assertEqual((r.returncode, r.stdout), (1, ""))
                self.assertIn("REJECTED", r.stderr)


class SecondChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = os.path.join(cls.tmp.name, "check_price")
        subprocess.run(["cc", "-O2", "-o", cls.exe, str(ROOT / "checkers/check_price.c")], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def check(self, text):
        return subprocess.run([self.exe], input=text, capture_output=True)

    def test_originals(self):
        for r in stored("prices_small"):
            out = self.check(gzip.decompress((run_price.DATA / f"n{r['n']}d{r['d']}.json.gz").read_bytes()))
            p = F(r["price"])
            self.assertEqual(out.stdout.decode(), f"{r['n']} {r['d']} {p.numerator}/{p.denominator} {r['leaves']}\n")

    def test_damaged_certificates_are_rejected(self):
        for name, file, text in damaged():
            if name in ("other parameters", "index repeated"):
                continue  # C does not see the file name; a multiplier given in two parts is still a valid proof
            with self.subTest(name):
                out = self.check(text.encode())
                self.assertEqual(out.returncode, 1, name)
                self.assertTrue(out.stdout.startswith(b"rejected"))

    def test_eight_and_nine_agents(self):
        rows = stored("prices_large")
        self.assertEqual([(r["n"], r["price"]) for r in rows], [(8, "15/2"), (9, "17/2")])
        for r in rows:
            out = self.check(lzma.decompress((BIG / f"n{r['n']}d2.json.xz").read_bytes()))
            self.assertEqual(out.stdout.decode(), f"{r['n']} 2 {r['price']} {r['leaves']}\n")


if __name__ == "__main__":
    unittest.main()
