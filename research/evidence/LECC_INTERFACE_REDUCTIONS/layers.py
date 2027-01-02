"""Read every solution of two compressed prisms back, retaining all outside colours."""

from collections import defaultdict
from itertools import combinations, product

P = set(range(1, 5))


def prism(h):
    n = 2 * h
    g = {}
    for i in range(n):
        for t in [0, 1]:
            a = 1 + (i + t) % 2
            g[t, i] = ((t, i), (t, (i + 1) % n), P - {a}, a)
        g[2, i] = ((0, i), (1, i), P - {4 if i == 0 else 3}, 3)
    return g


def check(g, w, rows=False):
    used = defaultdict(set)
    tables = defaultdict(set)
    assert w.keys() == g.keys()
    for e, (a, b, L, _) in g.items():
        x = w[e]
        assert x in (range(1, 4) if rows else L) and a != b
        for v in [a, b]:
            assert x not in used[v]
            used[v].add(x)
            tables[v].add(tuple(sorted(L)))
    assert all(len(s) == 3 for s in tables.values())
    return sum(len(s) - 1 for s in tables.values())


def solve(g):
    keys = list(g)
    used = defaultdict(set)
    w = {}

    def gen(j):
        if j == len(keys):
            yield w.copy()
            return
        e = keys[j]
        a, b, L, _ = g[e]
        for x in L - used[a] - used[b]:
            w[e] = x
            used[a].add(x)
            used[b].add(x)
            yield from gen(j + 1)
            used[a].remove(x)
            used[b].remove(x)

    yield from gen(0)


def restore(g, w):
    # Inserting columns 1 and 2. Old horizontal edge 0 becomes two outer edges.
    y = {(t, i if i == 0 else i + 2): c for (t, i), c in w.items()}
    for t in [0, 1]:
        y[t, 2] = w[t, 0]
    rung = min((g[2, 1][2] & g[2, 2][2]) - {w[0, 0], w[1, 0]})
    y[2, 1] = y[2, 2] = rung
    for t in [0, 1]:
        y[t, 1] = min(g[t, 1][2] - {w[t, 0], rung})
    return y


def test_prism():
    for h in (2, 3):
        g = prism(h)
        small = prism(h - 1)
        for G, j in [(g, 8 * h), (small, 8 * (h - 1))]:
            assert check(G, {e: G[e][3] for e in G}, True) == j
        total = 0
        for w in solve(small):
            orig = restore(g, w)
            assert check(g, orig) == 8 * h
            assert all(orig[t, i if i == 0 else i + 2] == x for (t, i), x in w.items())
            total += 1
        assert total > 0
        print("C_" + str(2 * h), "all solutions lifted from C_" + str(2 * h - 2), total)


def square(x, y, A, B, M, N):
    return any(
        (M - {x, u, v}) and (N - {y, u, v}) for u, v in product(A - {x, y}, B - {x, y})
    )


def test_square():
    lists = list(map(set, combinations(range(5), 3)))
    n = 0
    for A, M, N in product(lists, repeat=3):
        for x, y in product(range(5), repeat=2):
            assert square(x, y, A, A, M, N)
            n += 1
    print("equal rung tables, local tests", n)
    A, B, M, N = {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}
    assert not square(0, 1, A, B, M, N)
    assert square(1, 0, A, B, M, N)
    print("unequal rung example: (0,1) blocked, (1,0) allowed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    test_prism()
    test_square()
