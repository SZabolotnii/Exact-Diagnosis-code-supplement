"""Consistency of the closed formulas of the paper on a finite range of parameters. Exact arithmetic.

python3 -B scripts/formulas.py    exit code 1 at the first disagreement; this guards against misprints, the proofs are in the paper
"""
import sys
from fractions import Fraction as F
from math import ceil

BUDGETS = range(1, 60)
C2 = {3: F(3), 4: F(4), 5: F(14, 3), 6: F(11, 2), 7: F(13, 2), 8: F(15, 2), 9: F(17, 2)}


def need(ok, *where):
    if not ok:
        sys.exit(f"DISAGREEMENT {where}")


def choose2(n):
    return n * (n - 1) // 2


def surplus_two(d, f):
    """M(d + 2, d, f)."""
    s, e = divmod(f + 1, 2)
    return (s + e) * choose2(d + 2) + s * ((d + 3) // 2) - e * d


def two_labels(n, t):
    return {3: 3 * t, 4: 4 * t, 5: ceil(F(14 * t, 3))}.get(n, n * t - t // 2)


def main():
    for n, c in C2.items():
        for f in BUDGETS:
            need(two_labels(n, f + 1) == ceil(c * (f + 1)), "two labels", n, f)
    print("two labels: every formula equals ceil(c(n,2) t) for n = 3, ..., 9")

    for f in BUDGETS:
        need(surplus_two(2, f) == 4 * (f + 1) and surplus_two(3, f) == ceil(F(13 * (f + 1), 2)), "n = 4, 5", f)
        for d in range(2, 40):
            gap = surplus_two(d, f) - F(choose2(d + 2) + (d + 3) // 2, 2) * (f + 1)
            need(gap >= 0 and (gap == 0 or f % 2 == 0), "n = d + 2", d, f)
    need(surplus_two(4, 2) == 29 and F(choose2(6) + 3, 2) == 9, "M(6,4,2)")
    print("n = d + 2: agrees with n = 4, 5; no gap for even t; M(6,4,2) = 29 against 3 c(6,4) = 27")

    for d in range(2, 30):
        for k in range(1, 30):
            for f in range(1, 25):
                n, t = d + k, f + 1
                base = t * n + d * d + F(t * d * d, k)
                s = min(k, t)
                up = t * (n - 1) + ceil(F(t, s)) * choose2(d + s - 1)
                low = max(F(t * n, 2), F(d * (d + 1), 2), F(t * choose2(n), k) if k <= d else 0)
                need(base / 6 <= low <= up <= 3 * base, "uniform bounds", n, d, f)
                if k <= d:
                    r, half = ceil(F(t, k)), n // 2
                    lead, err = r * choose2(n), F(2 * (k - 1), n)
                    need(F(choose2(n), half) * (t + (half - k) * r) >= lead * (1 - err), "error below", n, d, f)
                    need(up <= t * (n - 1) + r * choose2(n - 1) <= lead * (1 + err), "error above", n, d, f)
                if k == 1:
                    need(low <= t * choose2(n) <= up, "n = d + 1", d, f)
                if k == 2:
                    need(low <= surplus_two(d, f) <= up, "n = d + 2 inside the bounds", d, f)
    print("uniform bounds and the relative error 2(k-1)/n hold for d, k < 30 and f < 25")


if __name__ == "__main__":
    main()
