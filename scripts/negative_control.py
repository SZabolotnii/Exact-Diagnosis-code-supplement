"""A damaged certificate has to be rejected by both checkers.

python3 -B scripts/negative_control.py      needs a C compiler; exit code 0 if both checkers reject every damaged copy
"""
import gzip
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def first_leaf(node):
    while type(node) is list:
        node = node[2][0]
    return node


def compact(c):
    return json.dumps(c, separators=(",", ":"))


def damaged(original):
    """Three copies of the certificate, each with one defect."""
    c = json.loads(original)
    next(t for t in c["trees"] if type(t) is list)[2].pop()
    yield "a missing case", compact(c)
    c = json.loads(original)
    first_leaf(c["trees"][0])["y"][0][1] += 1000
    yield "a wrong multiplier", compact(c)
    yield "a repeated pair", original.decode().replace('"01":', '"01":"0","01":', 1)


def main():
    original = gzip.decompress((ROOT / "certificates/small/n5d2.json.gz").read_bytes())
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        checker = str(Path(tmp) / "check_price")
        subprocess.run(["cc", "-O2", "-o", checker, str(ROOT / "checkers/check_price.c")], check=True)
        folder = Path(tmp) / "damaged"
        folder.mkdir()
        for name, certificate in damaged(original):
            text = certificate.encode()
            (folder / "n5d2.json.gz").write_bytes(gzip.compress(text, mtime=0))
            python = subprocess.run([sys.executable, "-B", str(ROOT / "checkers/run_price.py"), str(folder)],
                                    capture_output=True, text=True)
            c = subprocess.run([checker], input=text, capture_output=True)
            print(f"n5d2 with {name}:")
            print(f"  run_price.py  exit {python.returncode}  {python.stderr.strip()}")
            print(f"  check_price.c exit {c.returncode}  {c.stdout.decode().strip()}")
            ok &= python.returncode == 1 and "REJECTED" in python.stderr and c.returncode == 1
    print("all damaged certificates rejected" if ok else "FAILURE: a damaged certificate was accepted")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
