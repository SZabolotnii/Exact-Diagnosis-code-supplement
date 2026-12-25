"""Price per copy c(n, d): one finite problem for all loss budgets at once. Exact arithmetic, standard library only.

python3 -B checkers/run_price.py [folder]   checks every certificate in the folder, by default certificates/small

Divide the number of copies of every pair by t = f + 1. A multigraph is exact for f losses iff the weights w satisfy, for
every non-constant labeling x with at most d labels and every set H of agents,

    lost(x, H) >= 1   or   zeros(x, i) + lost(x, H, i) >= 1 for some agent i outside H.                       (*)

lost(x, H) is the weight of the equal pairs that touch H, lost(x, H, i) the part of it at agent i, zeros(x, i) the weight of
the unequal pairs at i. If (*) fails, losing all equal pairs that touch H leaves no witness. If no witness is left after
some loss, the agents with at least t zeros form a set H for which (*) fails. c(n, d) is the least total weight under (*).
Hence M(n, d, f) >= ceil(c t) for every f, and rounding an optimal w up gives M(n, d, f) <= c t + n(n - 1)/2.

A certificate for c(n, d) >= T is a tree. The root cases say which pairs have weight >= 1. Every agent v has one: give v a
label of its own and take H = {v}; then lost = 0, and an agent i outside H sees only the weight of the pair iv. These pairs
cover all agents, a cover that is minimal under inclusion is a star forest, and (*) does not depend on the names of the
agents, so one forest per isomorphism class is enough. An inner node
applies (*) to its x and H; every child adds one of the alternatives. A leaf gives multipliers y >= 0 for the inequalities
"sum of w over S >= 1" collected on its path, with sum of y over S containing e at most 1 for every pair e and sum y >= T.
The trees were found by search programs that are not part of this repository. Nothing of that search is trusted here.
"""
import gzip
import json
import lzma
import re
import sys
import zlib
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "certificates/small"
COMPLETE = [(3, 2), (4, 2), (4, 3), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (7, 2), (7, 3), (7, 4), (7, 5), (8, 4), (8, 5), (8, 6)]


def pairs_of(n):
    return list(combinations(range(n), 2))


def index(n):
    return {p: k for k, (a, b) in enumerate(pairs_of(n)) for p in ((a, b), (b, a))}


def labelings(n, d):
    """Non-constant labelings with at most d labels, one per partition."""
    out = [((0,), 1)]
    for _ in range(n - 1):
        out = [(x + (c,), max(top, c + 1)) for x, top in out for c in range(min(top + 1, d))]
    return [x for x, top in out if top > 1]


def alternatives(n, ix, x, H):
    """The sets S of (*). A set that contains another one is implied by it, so only maximal sets are kept."""
    out = {frozenset(ix[i, j] for i in H for j in range(n) if j != i and x[i] == x[j])}
    for i in range(n):
        if i not in H:
            out.add(frozenset(ix[i, j] for j in range(n) if j != i and (x[i] != x[j] or j in H)))
    out.discard(frozenset())
    return sorted((s for s in out if not any(s < t for t in out)), key=sorted)


def star_forests(n):
    """Spanning star forests without isolated agents, one per isomorphism class, as lists of pairs."""
    def sizes(k, top):
        if k == 0:
            yield ()
        for a in range(min(k, top), 1, -1):
            yield from ((a,) + r for r in sizes(k - a, a))
    for parts in sizes(n, n):
        v, out = 0, []
        for a in parts:
            out += [(v, v + i) for i in range(1, a)]
            v += a
        yield out


def silenced(n, w, x):
    """The least set H for which (*) fails, or None. w is a symmetric matrix of exact numbers."""
    zeros = [sum(w[i][j] for j in range(n) if x[i] != x[j]) for i in range(n)]
    H = set()
    while True:
        lost = [sum(w[i][j] for j in range(n) if x[i] == x[j] and (i in H or j in H)) for i in range(n)]
        new = {i for i in range(n) if zeros[i] + lost[i] >= 1} | H
        if new == H:
            return None if sum(w[i][j] for i, j in pairs_of(n) if x[i] == x[j] and (i in H or j in H)) >= 1 else H
        H = new


class Rejected(AssertionError):
    """The certificate proves nothing. Raised explicitly, so python3 -O changes nothing."""


def need(ok, why):
    if not ok:
        raise Rejected(why)


def whole(v, least=0):
    return type(v) is int and v >= least


def fraction(text):
    """An exact number >= 0 in lowest terms, written as "2" or "2/3"."""
    need(type(text) is str and re.fullmatch(r"(0|[1-9][0-9]*)(/[1-9][0-9]*)?", text), f"number {text!r}")
    value = F(text)
    need(str(value) == text, f"not in lowest terms: {text}")
    return value


def matrix(n, weights):
    """The one form of the weights used for both the total and the condition: pairs i < j, each once, weights >= 0."""
    need(type(weights) is dict, "weights")
    w = [[F(0)] * n for _ in range(n)]
    for e, k in weights.items():
        need(re.fullmatch(r"[0-9][0-9]", e, re.ASCII) and e[0] < e[1] and int(e[1]) < n, f"pair {e!r}")
        a, b = int(e[0]), int(e[1])
        w[a][b] = w[b][a] = fraction(k)
    return w


def total(w):
    return sum((w[i][j] for i, j in pairs_of(len(w))), F(0))


def sufficient(d, w):
    return all(silenced(len(w), w, x) is None for x in labelings(len(w), d))


def exact_weights(n, d, weights):
    return sufficient(d, matrix(n, {e: str(k) for e, k in weights.items()}))


def check_tree(n, d, target, trees):
    """Raises Rejected unless the trees prove c(n, d) >= target. Returns the number of leaves."""
    ix, m, leaves, known = index(n), n * (n - 1) // 2, 0, {"".join(map(str, x)): x for x in labelings(n, d)}
    forests = list(star_forests(n))
    need(type(trees) is list and len(trees) == len(forests), "root cases")
    stack = [(t, tuple(frozenset([ix[e]]) for e in f)) for t, f in zip(trees, forests)]
    while stack:
        node, path = stack.pop()
        if type(node) is dict:  # leaf: common denominator and numerators of the multipliers
            need(set(node) == {"q", "y"} and whole(node["q"], 1) and type(node["y"]) is list, "leaf layout")
            leaves += 1
            load, gain, used = [0] * m, 0, set()
            for item in node["y"]:
                need(type(item) is list and len(item) == 2 and whole(item[0]) and whole(item[1], 1), "multiplier")
                i, y = item
                need(i < len(path) and i not in used, "multiplier index")
                used.add(i)
                gain += y
                for e in path[i]:
                    load[e] += y
            need(max(load) <= node["q"], "a pair is used more than once")
            need(gain >= target * node["q"], "leaf below the target")
        else:
            need(type(node) is list and len(node) == 3 and type(node[2]) is list, "node layout")
            x, H, children = node
            need(type(x) is str and x in known, "labeling")
            need(type(H) is str and re.fullmatch(r"[0-9]*", H, re.ASCII) and list(H) == sorted(set(H))
                 and all(int(h) < n for h in H), "set H")
            alts = alternatives(n, ix, known[x], set(map(int, H)))
            need(alts and len(alts) == len(children), "cases")
            stack += [(c, path + (s,)) for c, s in zip(children, alts)]
    return leaves


def once(items):
    out = dict(items)
    need(len(out) == len(items), "repeated key")
    return out


def no_float(text):
    raise Rejected(f"inexact number {text}")


def verify(name, data):
    """Check one compressed certificate. The name must be n<n>d<d>.json.gz or .json.xz."""
    try:
        text = (lzma if name.endswith(".xz") else gzip).decompress(data).decode("ascii")
        c = json.loads(text, object_pairs_hook=once, parse_float=no_float, parse_constant=no_float)
    except (OSError, EOFError, zlib.error, lzma.LZMAError, ValueError, RecursionError) as e:
        raise Rejected(f"{name}: unreadable, {e}") from e
    try:
        need(type(c) is dict and set(c) == {"n", "d", "price", "weights", "trees"}, "keys")
        n, d = c["n"], c["d"]
        need(whole(n, 3) and whole(d, 2) and d < n < 10, "parameters")
        need(re.fullmatch(rf"n{n}d{d}\.json\.(gz|xz)", name), "file name")
        price, w = fraction(c["price"]), matrix(n, c["weights"])
        need(total(w) == price, "the weights do not add up to the price")
        need(sufficient(d, w), "the weights are not sufficient")
        return dict(n=n, d=d, price=c["price"], weights=c["weights"], leaves=check_tree(n, d, price, c["trees"]))
    except Rejected as e:
        raise Rejected(f"{name}: {e}") from None


def main(folder=DATA):
    """All certificates of a folder. The default folder has to be complete."""
    files = sorted(Path(folder).glob("n*"))
    need(files, "no certificates")
    if Path(folder).resolve() == DATA:
        need([f.name for f in files] == [f"n{n}d{d}.json.gz" for n, d in COMPLETE], "the set of certificates is not complete")
    return [verify(f.name, f.read_bytes()) for f in files]


if __name__ == "__main__":
    try:
        print(json.dumps(main(*sys.argv[1:2]), indent=1))
    except Rejected as error:
        sys.exit(f"REJECTED {error}")
