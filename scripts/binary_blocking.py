"""Independent checks for Proposition 5.12 (binary blocking vs exact three-verdict diagnosis).

python3 -B scripts/binary_blocking.py

Checks:
1. Observation-level exactness equivalence among binary blocking (merging U and V with K hidden),
   three-verdict diagnosis with K known to all agents, and the H = empty condition of (*), for
   (n, d, f) in {(3, 2, 1), (3, 2, 2), (4, 2, 1)}.
2. Absence of matching cuts and exact edge counts ceil(3(n-1)/2) for the odd/even constructions
   for 3 <= n <= 16 (testing both vertex degrees on K4 - e as the attachment hub for even n).
3. The identity (2n - 1) - ceil(3(n - 1) / 2) = ceil(n / 2) for 6 <= n <= 100.
"""
from itertools import combinations, product


def check_equivalence(n, d, f, cap, max_total=None):
    pairs = list(combinations(range(n), 2))
    profiles = list(product(range(d), repeat=n))
    P, B = 0, 1
    P3, U3, V3 = 0, 1, 2
    mismatches = 0
    best_bin = best_known = best_h0 = None
    checked = 0
    for m in product(range(cap + 1), repeat=len(pairs)):
        total = sum(m)
        if max_total is not None and total > max_total:
            continue
        checked += 1
        h0 = True
        for x in profiles:
            if len(set(x)) == 1:
                continue
            if not any(
                sum(m[idx] for idx, (u, v) in enumerate(pairs) if (u == i or v == i) and x[u] != x[v]) >= f + 1
                for i in range(n)
            ):
                h0 = False
                break
        copies = [(p, c) for p, k in enumerate(m) for c in range(k)]
        all_losses = [frozenset(comb) for r in range(f + 1) for comb in combinations(copies, r)]
        worlds_b, least_b = [], {}
        worlds_k, least_k = [], {}
        for x, K in product(profiles, (0, 1)):
            vb = P if (K == 1 and len(set(x)) == 1) else B
            vk = U3 if K == 0 else (P3 if len(set(x)) == 1 else V3)
            for lost in all_losses:
                views_b, views_k = [], []
                for i in range(n):
                    ones = frozenset(
                        (p, c)
                        for p, c in copies
                        if i in pairs[p] and K and x[pairs[p][0]] == x[pairs[p][1]] and (p, c) not in lost
                    )
                    vbi = (i, x[i], ones)
                    vki = (i, x[i], ones, K)
                    views_b.append(vbi)
                    views_k.append(vki)
                    least_b[vbi] = min(least_b.get(vbi, B), vb)
                    least_k[vki] = min(least_k.get(vki, V3), vk)
                worlds_b.append((vb, views_b))
                worlds_k.append((vk, views_k))
        ok_b = all(max(least_b[v] for v in vs) == v0 for v0, vs in worlds_b)
        ok_k = all(max(least_k[v] for v in vs) == v0 for v0, vs in worlds_k)
        if not (ok_b == ok_k == h0):
            mismatches += 1
        if ok_b and (best_bin is None or total < best_bin):
            best_bin = total
        if ok_k and (best_known is None or total < best_known):
            best_known = total
        if h0 and (best_h0 is None or total < best_h0):
            best_h0 = total
    assert mismatches == 0, f"mismatch for {(n, d, f)}: {mismatches}"
    assert best_bin == best_known == best_h0
    print(f"equiv n={n} d={d} f={f} checked={checked}: B={best_bin} knownK={best_known} H0={best_h0} mismatches=0")


def has_matching_cut(n, edges):
    for mask in range(1, 1 << (n - 1)):
        deg = [0] * n
        for u, v in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                deg[u] += 1
                deg[v] += 1
        if max(deg) <= 1:
            return True
    return False


def check_constructions():
    for n in range(3, 17):
        target = (3 * (n - 1) + 1) // 2
        if n % 2 == 1:
            edges = []
            for k in range(1, n, 2):
                edges.extend([(0, k), (0, k + 1), (k, k + 1)])
            assert len(edges) == target and not has_matching_cut(n, edges), f"odd construction failed for n={n}"
        else:
            for hub in (0, 2):
                edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
                for k in range(4, n, 2):
                    edges.extend([(hub, k), (hub, k + 1), (k, k + 1)])
                assert len(edges) == target and not has_matching_cut(n, edges), f"even construction failed for n={n} hub={hub}"
    print("constructions 3<=n<=16: all match ceil(3(n-1)/2) and have no matching cut")


def check_overhead():
    for n in range(6, 101):
        m = 2 * n - 1
        b = (3 * (n - 1) + 1) // 2
        diff = (n + 1) // 2
        assert m - b == diff, f"overhead mismatch for n={n}"
    print("overhead (2n-1) - ceil(3(n-1)/2) == ceil(n/2): OK for 6<=n<=100")


if __name__ == "__main__":
    check_equivalence(3, 2, 1, cap=2)
    check_equivalence(3, 2, 2, cap=3)
    check_equivalence(4, 2, 1, cap=2, max_total=6)
    check_constructions()
    check_overhead()
