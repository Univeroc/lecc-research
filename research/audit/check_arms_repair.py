"""Finite checks for the conditional exterior repair lemma. Python 3.11, Z3, NetworkX."""

from itertools import permutations, product, combinations
from collections import Counter
import z3 as z
import networkx as nx


def smt(k, relaxed=False):
    # k-1 arms on each side. Colours 0,...,k-2 used on both sides,
    # x=0 and fresh t=k-1. Arm 0 of the left side can take x.
    m = k - 1
    y = [[z.Bool(f"a_{i}_{j}") for j in range(k)] for i in range(2 * m)]

    # y describes external availability before the swap, not list membership.
    # At the second endpoint delete both touched colours, even if only one drops.
    def choice(rows, cols):
        return z.Or(
            *[z.And(*[y[i][c] for i, c in zip(rows, p)]) for p in permutations(cols)]
        )

    l = list(range(m))
    r = list(range(m, 2 * m))
    base = list(range(m))
    s = z.Solver()
    s.set(timeout=20000)
    s.add(y[0][0], z.Not(y[0][m]), choice(l[1:], base[1:]), choice(r, base))
    i = z.Int("other")
    s.add(i >= 0, i < 2 * m)
    if not relaxed:
        for j in r:
            s.add(
                z.Implies(
                    i == j,
                    z.Or(
                        *[
                            z.And(y[q][0], choice([h for h in r if h != q], base[1:]))
                            for q in r
                            if q != j
                        ]
                    ),
                )
            )

    def match_after(rows, cols):
        def legal(h, c):
            if h == 0:
                return z.BoolVal(c == m)
            return z.And(y[h][c], i != h if c in [0, m] else True)

        return z.Or(
            *[
                z.And(*[legal(h, c) for h, c in zip(rows, p)])
                for p in permutations(cols)
            ]
        )

    s.add(z.Not(z.And(match_after(l, base[1:] + [m]), match_after(r, base))))
    result = s.check()
    print("matrix", k, "opposite restriction removed", relaxed, result)
    assert result == (z.sat if relaxed else z.unsat)


def example():
    # Labels p,u,v,A,B,C,D = 0..6
    E = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (4, 6), (4, 5)]
    P = {0, 1, 2}
    L = [P for _ in range(7)] + [{1, 2, 3}, {0, 1, 3}]
    old = [None, 2, 0, 1, 0, 1, 2, 2, 3]
    new = [0, 2, 2, 1, 1, 0, 0, 2, 3]
    G = nx.Graph(E)

    def proper(f):
        return all(
            f[i] != f[j]
            for i, j in combinations(range(len(E)), 2)
            if set(E[i]) & set(E[j])
        )

    assert max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())
    assert all(
        len(set.union(*(L[i] for i, e in enumerate(E) if w in e))) <= 4 for w in G
    )
    for f in [old, new]:
        assert proper(f) and all(a is None or a in b for a, b in zip(f, L))
    answer = next((f for f in product(range(3), repeat=len(E)) if proper(f)), None)
    print("ordinary", answer)
    assert answer is not None
    for a in [0, 1]:
        B = nx.Graph(e for e, c in zip(E, old) if c in [2, a])
        print("old path", nx.shortest_path(B, 0, 1))
    H = nx.DiGraph()
    A = {3, 4, 5, 6}
    for v in A:
        H.add_edge("source", (v, 0), capacity=1)
        H.add_edge((v, 0), (v, 1), capacity=1)
    for i in [6, 7, 8]:
        x, y = E[i]
        if {0, 2} <= L[i]:
            for a, b in [(x, y), (y, x)]:
                H.add_edge((a, 1), (b, 0), capacity=5)
        elif len(L[i] & {0, 2}) == 1:
            for v in (x, y):
                H.add_edge((v, 1), "sink", capacity=1)
    value = nx.maximum_flow_value(H, "source", "sink")
    print("flow", value, "before", old, "after", new)
    assert value == 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for k in range(3, 7):
        smt(k)
    smt(3, True)
    example()
