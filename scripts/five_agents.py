"""M(5, 2, f) = ceil(14 (f + 1) / 3) for every f. Direct enumeration, integers only, no import from the checkers.

python3 -B scripts/five_agents.py          prints JSON, exit code 1 with a concrete witness if a check fails

Let t = f + 1 = 3 q + r. The multiplicities are q B + R_r. Condition (*) of the paper, for a labeling x and a set H:
the equal pairs that touch H have at least t results together, or some agent outside H has at least t results on its unequal
pairs and its pairs with H. Every quantity in (*) is a sum over a fixed set of pairs S(x, H, a), a = "H" or an agent.

  all q at once: if one and the same a has B(S) >= 3 and R_r(S) >= r, then (q B + R_r)(S) >= 3 q + r = t for every q >= 0.
  lower bound:   the certificate n5d2 proves c(5, 2) >= 14/3 (see checkers/), so M >= ceil(14 t / 3).
  literal check: for f <= 5 every loss of at most f results is tried on the definition itself, without (*).
"""
import json
import sys
from itertools import combinations, product

PAIRS = list(combinations(range(5), 2))
ORDER = [(0, 1), (0, 2), (3, 4), (0, 3), (0, 4), (1, 2), (1, 3)]
B = (3, 3, 3, 2, 1, 1, 1)
R = {0: (0,) * 7, 1: (1, 1, 1, 1, 0, 0, 1), 2: (2, 2, 2, 1, 1, 1, 1)}


def graph(v):
    return {**{p: 0 for p in PAIRS}, **dict(zip(ORDER, v))}


def splits():
    """The 15 ways to split five agents into two non-empty groups; agent 0 has label 0."""
    return [(0,) + x for x in product((0, 1), repeat=4) if any(x)]


def terms(x, H):
    """The pairs counted by every alternative of (*)."""
    out = {"H": [p for p in PAIRS if x[p[0]] == x[p[1]] and (p[0] in H or p[1] in H)]}
    for i in set(range(5)) - H:
        out[str(i)] = [p for p in PAIRS if i in p and (x[p[0]] != x[p[1]] or p[0] in H or p[1] in H)]
    return out


def common(base, extra, r):
    """For every (x, H) an alternative good for both graphs. Returns (witnesses, first failure or None)."""
    rows = []
    for x in splits():
        for bits in range(32):
            H = {i for i in range(5) if bits >> i & 1}
            good = [a for a, s in terms(x, H).items() if sum(base[p] for p in s) >= 3 and sum(extra[p] for p in s) >= r]
            if not good:
                return rows, dict(x="".join(map(str, x)), H=sorted(H), r=r)
            rows.append(good[0])
    return rows, None


def literal(g, f):
    """The definition: after every loss of at most f results some agent has a one and at least f + 1 zeros."""
    for x in splits():
        equal = [p for p in PAIRS if x[p[0]] == x[p[1]] and g[p]]
        unequal = [sum(g[p] for p in PAIRS if i in p and x[p[0]] != x[p[1]]) for i in range(5)]
        for lost in product(*(range(min(g[p], f) + 1) for p in equal)):
            if sum(lost) > f:
                continue
            ones, zeros = [0] * 5, list(unequal)
            for p, k in zip(equal, lost):
                for i in p:
                    ones[i] += g[p] - k
                    zeros[i] += k
            if not any(o and z > f for o, z in zip(ones, zeros)):
                return dict(x="".join(map(str, x)), lost={f"{a}{b}": k for (a, b), k in zip(equal, lost) if k})
    return None


def main():
    base, out, fail = graph(B), dict(cases_per_r=len(splits()) * 32, residues={}), []
    for r in (0, 1, 2):
        rows, bad = common(base, graph(R[r]), r)
        fail += [bad] if bad else []
        size = sum(R[r])
        # ceil(14 (3 q + r) / 3) = 14 q + ceil(14 r / 3)
        tight = size == -(-14 * r // 3)
        fail += [] if tight else [dict(r=r, size=size)]
        out["residues"][r] = dict(size=f"14q+{size}", meets_lower_bound=tight, first_common_alternative={a: rows.count(a) for a in sorted(set(rows))})
    out["literal"] = {}
    for f in range(1, 6):
        q, r = divmod(f + 1, 3)
        g = graph([q * b + c for b, c in zip(B, R[r])])
        bad = literal(g, f)
        fail += [dict(f=f, **bad)] if bad else []
        less = [f"{a}{b}" for a, b in ORDER if literal({**g, (a, b): g[a, b] - 1}, f) is None]
        fail += [dict(f=f, still_exact_without_one_result_of=less)] if less else []
        out["literal"][f] = dict(results=sum(g.values()), exact=not bad)
    out["failures"] = fail
    return out


if __name__ == "__main__":
    result = main()
    print(json.dumps(result, indent=1))
    sys.exit(bool(result["failures"]))
