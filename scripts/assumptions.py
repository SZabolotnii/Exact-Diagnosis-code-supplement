"""What each assumption of the model costs in the smallest case: n = 3 agents, d = 2 labels, f = 1 loss.

python3 -B scripts/assumptions.py

The computation works on observations and does not use the local criterion. An agent may never vote above the reference
verdict of any world that looks the same to it, so its best vote is the least verdict among those worlds. A scheme is
exact iff in every world the highest of these votes equals the reference verdict (P < U < V).
"""
from itertools import product

PAIRS = [(0, 1), (0, 2), (1, 2)]
PROFILES = list(product((0, 1), repeat=3))
P, U, V = 0, 1, 2
CAP = 4  # largest multiplicity tried


def losses(m, unit):
    """All losses within the budget of one unit, as sets of (pair, copy, agent that misses it)."""
    copies = [(p, c) for p, k in enumerate(m) for c in range(k)]
    yield frozenset()
    if unit == "copy":
        for p, c in copies:
            yield frozenset((p, c, i) for i in PAIRS[p])
    elif unit == "pair":
        for p in range(3):
            yield frozenset((q, c, i) for q, c in copies if q == p for i in PAIRS[p])
    elif unit == "end":
        for p, c in copies:
            for i in PAIRS[p]:
                yield frozenset([(p, c, i)])


def exact(m, unit="copy", profiles=PROFILES, known=False):
    worlds, least = [], {}
    for x, K in product(profiles, (0, 1)):
        verdict = U if K == 0 else P if len(set(x)) == 1 else V
        for lost in losses(m, unit):
            views = []
            for i in range(3):
                ones = frozenset(
                    (p, c) for p, k in enumerate(m) for c in range(k)
                    if i in PAIRS[p] and K and x[PAIRS[p][0]] == x[PAIRS[p][1]] and (p, c, i) not in lost)
                view = (i, x[i], ones, K if known else None)
                views.append(view)
                least[view] = min(least.get(view, V), verdict)
            worlds.append((verdict, views))
    return all(max(least[v] for v in views) == verdict for verdict, views in worlds)


def minimum(**variant):
    good = [sum(m) for m in product(range(CAP + 1), repeat=3) if exact(m, **variant)]
    return min(good) if good else f"none with multiplicities up to {CAP}"


if __name__ == "__main__":
    restricted = [x for x in PROFILES if not x[0] == x[1] != x[2]]
    print("model as stated                               ", minimum())
    print("one failure destroys all copies of a pair     ", minimum(unit="pair"))
    print("a loss affects only one of the two agents     ", minimum(unit="end"))
    print("agents 0 and 1 never agree apart from agent 2 ", minimum(profiles=restricted))
    print("agents know K                                 ", minimum(known=True))
