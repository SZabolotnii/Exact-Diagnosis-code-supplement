"""Upper bound for six agents and two labels, for every loss budget. Integers only, standard library only.

python3 -B scripts/six_agents.py            exit code 0, or prints the first counterexample and returns 1
python3 -B scripts/six_agents.py --break    negative control: one unit is removed from B, so the check has to fail

Write t = f + 1 = 2q + r with r in {0, 1}. The multiplicities are q*B + r*R. Every alternative of condition (*) is
the total multiplicity of a set S of pairs that depends only on the split x, the set H and the alternative. If one and
the same S has B(S) >= 2 and R(S) >= 1, then (q*B + r*R)(S) >= 2q + r = t for all q and r.
"""
import sys
from itertools import product

PAIRS = [(0, 3), (1, 2), (4, 5), (0, 1), (0, 2), (3, 4), (1, 4), (3, 5)]
B = [2, 2, 2, 1, 1, 1, 1, 1]
R = [1, 1, 1, 1, 1, 1, 0, 0]


def alternatives(x, H):
    """Yields (name, S); S lists the positions in PAIRS that the alternative counts."""
    yield "pairs touching H", [k for k, (i, j) in enumerate(PAIRS) if x[i] == x[j] and (i in H or j in H)]
    for a in range(6):
        if a not in H:
            yield f"agent {a}", [k for k, (i, j) in enumerate(PAIRS)
                                 if a in (i, j) and (x[i] != x[j] or i in H or j in H)]


def cases():
    """The 31 non-constant splits (agent 0 has label 0) times the 64 sets H."""
    for tail in product((0, 1), repeat=5):
        if any(tail):
            for bits in range(64):
                yield (0,) + tail, {i for i in range(6) if bits >> i & 1}


def first_failure(base, rest):
    count = 0
    for x, H in cases():
        count += 1
        if not any(sum(base[k] for k in S) >= 2 and sum(rest[k] for k in S) >= 1 for _, S in alternatives(x, H)):
            return count, (x, H)
    return count, None


def main():
    base = list(B)
    if "--break" in sys.argv[1:]:
        base[0] -= 1
    count, bad = first_failure(base, R)
    if bad:
        x, H = bad
        print(f"FAIL at case {count}: split {''.join(map(str, x))}, H = {sorted(H)}")
        for name, S in alternatives(x, H):
            print(f"  {name}: B = {sum(base[k] for k in S)}, R = {sum(R[k] for k in S)}")
        return 1
    if (sum(B), sum(R), count) != (11, 6, 1984):
        print("FAIL: unexpected totals", sum(B), sum(R), count)
        return 1
    print(f"{count} cases, 0 failures; total multiplicity {sum(B)}q + {sum(R)}r")
    return 0


if __name__ == "__main__":
    sys.exit(main())
