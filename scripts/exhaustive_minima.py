"""Direct search for M(n, 2, f) over multigraphs in 21 cases (Appendix B, "Agreement with direct enumeration").

python3 -B scripts/exhaustive_minima.py      prints JSON, needs a C compiler (exhaust.c); exit code 1 if a case fails

In every case no multigraph with one result fewer than the formula of Theorem 5.1 is exact, and some multigraph with that
many results is. The reductions used by the search are described in exhaust.c.
"""
import json
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKERS = 4


def exhaustive(cases):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "exhaust"
        subprocess.run(["cc", "-O3", "-o", str(exe), str(HERE / "exhaust.c")], check=True, capture_output=True)

        def one(case):
            out = subprocess.run([str(exe), *map(str, case)], check=True, capture_output=True, text=True).stdout.split()
            get = lambda key: int(next(w for w in out if w.startswith(key + "=")).split("=")[1])
            return dict(n=case[0], f=case[1], results=case[2], graphs=get("graphs"), exact=get("exact"))

        with ThreadPoolExecutor(WORKERS) as ex:
            return list(ex.map(one, cases))


def main():
    value = lambda n, f: {4: (f + 1) * 4, 5: (f + 1) * 5 - (f + 1) // 3}.get(n, (f + 1) * n - (f + 1) // 2)
    top = [(4, f) for f in range(1, 7)] + [(5, f) for f in range(1, 7)] + [(6, f) for f in range(1, 7)] + [(7, 1), (7, 2), (8, 1)]
    rows = exhaustive([(n, f, value(n, f) + s) for n, f in top for s in (-1, 0)])
    for below, at in zip(rows[::2], rows[1::2]):  # no assert: the check has to survive python3 -O
        if below["exact"] != 0 or at["exact"] <= 0:
            raise SystemExit(f"FAIL: n = {at['n']}, f = {at['f']}: {below['exact']} exact schemes with {below['results']} results, "
                             f"{at['exact']} with {at['results']}")
    minima = [dict(n=a["n"], d=2, f=a["f"], fewest=b["results"], graphs_one_below=a["graphs"]) for a, b in zip(rows[::2], rows[1::2])]
    return dict(exhaustive_minima=minima)


if __name__ == "__main__":
    print(json.dumps(main(), indent=1))
