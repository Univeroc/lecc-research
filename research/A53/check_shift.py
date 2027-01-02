"""Finite pressure tests for the matching-shift proof. Python 3.10+."""
from itertools import combinations, product


def check_cycle():
    # Nonempty w-t paths. R records (colour at w, colour at t).
    palette = range(4)
    pairs = list(combinations(palette, 2))
    triples = list(combinations(palette, 3))
    seen = {frozenset((a, a) for a in L) for L in pairs}
    pending = list(seen)
    while pending:
        R = pending.pop()
        for L in pairs:
            T = frozenset((a, c) for a, b in R for c in L if c != b)
            if T not in seen:
                pending.append(T)
                seen.add(T)
    count = 0
    for R, F, G in product(seen, triples, pairs):
        # F closes the cycle to w. G starts the tail from w.
        assert any(d != b and len({a, d, g}) == 3
                   for (a, b), d, g in product(R, F, G))
        count += 1
    print("cycle states, tests:", len(seen), count)


def check_path():
    count = 0
    for n in range(1, 16, 2):
        E = list(range(1, n + 1))  # edge i has vertices i-1, i
        for bits in range(1 << n):
            holes = {i for i in E if bits & (1 << (i - 1))}
            even = [i for i in E if i % 2 == 0 and i in holes]
            k = min(even, default=n + 1)
            if any(i > k and i % 2 for i in holes):
                continue
            M = {i for i in E if (i < k and not i % 2) or (i > k and i % 2)}
            assert not (M & holes)
            rest_misses = {k, n} if even else set()
            for S, misses in [(M, {0, k - 1}), (set(E) - M - {k}, rest_misses)]:
                vertices = [v for i in S for v in [i - 1, i]]
                assert len(vertices) == len(set(vertices))
                assert set(range(n + 1)) - set(vertices) == misses
            count += 1
    print("admissible path patterns:", count)


def check_example():
    # Cube edges in three coordinate matchings, root (0,1) omitted.
    edges = [(2, 3), (4, 5), (6, 7),
             (0, 2), (1, 3), (4, 6), (5, 7),
             (0, 4), (1, 5), (2, 6), (3, 7)]
    colour_class = [0] * 3 + [1] * 4 + [2] * 4
    # Make one copy of each required missing position. x=3, y=1, z=2.
    missing = [1, 0, 3, 2, 0, 1, 3, 2, 0, 1, 3]
    lists = [({1, 2, 3, 4} - {d} if d else {1, 2, 3}) for d in missing]
    assert sum(len(L - {1, 2, 3}) for L in lists) == 8
    # Verify that the 3x3 necessary count pattern alone is met.
    for i, want in enumerate([{1, 3}, {1, 2, 3}, {1, 2, 3}]):
        assert {d for d, m in zip(missing, colour_class) if m == i and d} == want
    # h_2=(0,4) is adjacent to g_1=(4,6), so use a direct witness.
    used = [set() for _ in range(8)]
    sol = []

    def extend(i):
        if i == len(edges):
            return True
        a, b = edges[i]
        for c in sorted(lists[i] - used[a] - used[b]):
            if c == 3 and 0 in (a, b):
                continue
            used[a].add(c)
            used[b].add(c)
            sol.append(c)
            if extend(i + 1):
                return True
            sol.pop()
            used[a].remove(c)
            used[b].remove(c)
        return False

    assert extend(0)
    assert all(c in L for c, L in zip(sol, lists))
    assert all(len({c for c, e in zip(sol, edges) if v in e}) == (2 if v < 2 else 3)
               for v in range(8))
    assert 3 not in used[0]
    print("cube witness:", *sol)


if __name__ == "__main__":
    check_cycle()
    check_path()
    check_example()
