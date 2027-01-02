"""Graph-level cross-checks. Only the Python standard library is needed."""

import json
from collections import defaultdict
from itertools import combinations, pairwise, permutations, product
from pathlib import Path

BASE = (0, 1, 2)
D = {"F": (1, 2), "B": (2, 1), "U": (1, 1)}


def make_bonds(w, l, r):
    """A path of parallel bundles. First and last bundles are exterior test edges."""
    word = w["word"] or [("F", list(BASE))]
    inc, out = zip(*(D[op] for op, _ in word))
    sets = [BASE] + [tuple(T) for _, T in word]

    def end(S, d, e):
        return [(S, d), (S, 3 - d)] + ([(S, d)] if d == e else [])

    bonds = end(sets[0], l, inc[0])
    for i, S in enumerate(sets[1:-1], 1):
        bonds.append((S, out[i - 1]))
        if out[i - 1] != inc[i]:
            bonds.append((S, inc[i]))
    bonds += end(sets[-1], r, out[-1])[::-1]
    return bonds


def rel(bonds):
    # At a vertex incident to two bundles the used sets must be disjoint.
    # All orders of each set give solutions of the same labelled parallel edges.
    def token(T, X):
        return next(iter(X if len(X) == 1 else set(T) - set(X)))

    S, d = bonds[0]
    A = {(token(S, b), frozenset(b)) for b in combinations(S, d)}
    for T, d in bonds[1:]:
        A = {
            (x, frozenset(b))
            for x, z in A
            for b in combinations(T, d)
            if z.isdisjoint(b)
        }
    return {(x, token(T, z)) for x, z in A}


def probes():
    n = 0
    for w in json.loads(
        Path(__file__).with_name("paths.json").read_text(encoding="utf8")
    ):
        for l, r in product((1, 2), repeat=2):
            b = make_bonds(w, l, r)
            assert sum(S != T for (S, _), (T, _) in pairwise(b)) == w["cost"]
            assert all(d + e <= 3 for (_, d), (_, e) in pairwise(b))
            assert rel(b) == {
                (x, y)
                for x, a in enumerate(w["rows"])
                for i, y in enumerate(w["end"])
                if a >> i & 1
            }
            assert rel([(BASE, d) for S, d in b]) == {
                (x, y) for x, y in product(BASE, repeat=2) if int(x != y) == w["u"]
            }
            n += 1
    print("probe multigraphs checked with list and ordinary palettes", n)


def build(s):
    # ordinals of the edges are identities, including within a parallel bundle.
    g = []
    m = 6
    for i in range(m):
        S = frozenset([i, (i + 1) % m, (i + 2) % m])
        v = [(i, j) for j in range(2 * s + 2)] + [((i + 1) % m, 0)]
        g.extend((v[0], v[1], S, c) for c in [1, 2])
        for j in range(1, 2 * s + 2):
            g.append((v[j], v[j + 1], S, (j + 1) % 2))
            if j % 2 == 0:
                P = frozenset((i, (i + 1) % m, 6 + i * s + j // 2 - 1))
                g.append((v[j], v[j + 1], P, 2))
    return g


def stats(g):
    at = defaultdict(list)
    parent = list(range(len(g)))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, (u, v, S, c) in enumerate(g):
        assert u != v and len(S) == 3
        at[u].append(i)
        at[v].append(i)
    J = 0
    for v, E in at.items():
        assert len(E) == len({g[i][3] for i in E}) == 3
        J += len({g[i][2] for i in E}) - 1
        for i, j in combinations(E, 2):
            if g[i][2] == g[j][2]:
                parent[find(i)] = find(j)
    b = len({find(i) for i in range(len(g))})
    return J, b, J - b + 1


def ring_examples():
    for s in [1, 2, 10, 100]:
        g = build(s)
        before = stats(g)
        assert before == (6 + 12 * s, 6 + 6 * s, 1 + 6 * s)
        assert all(not {0, 3} <= S for _, _, S, _ in g)

        def reduce(c):
            return 0 if c == 3 else c

        g2 = [(u, v, frozenset(map(reduce, S)), c) for u, v, S, c in g]
        after = stats(g2)
        assert after[0] == before[0] - 2 and before[2] == after[2]
        # Local injectivity and persistence of every shared old name imply
        # universal read-back, even for vertices inside parallel bundles.
        assert all(len(T) == len(S) for (_, _, S, _), (_, _, T, _) in zip(g, g2))
        print("s", s, "edges", len(g), "(J*,blocks,beta)", before, "->", after)
    for k in range(3, 21):
        m = 2 * k - 1
        L = [{(i + j) % m for j in range(k)} for i in range(m)]
        assert all(sum(x in S for S in L) == k for x in range(m))
        assert all(
            any(x in S and y in S for S in L) for x, y in combinations(range(m), 2)
        )
    print("window examples with all support pairs meeting: k=3,...,20")


def rings_small():
    # A separate check on all cyclic sequences of six consecutive *distinct
    # neighbours* from a palette of five names. Repeated non-neighbours allowed.
    sets = list(map(set, combinations(range(5), 3)))
    n = 0
    for suffix in product(range(10), repeat=5):
        q = (0,) + suffix
        if any(q[i] == q[i - 1] for i in range(6)):
            continue
        L = [sets[i] for i in q]

        def component(i, c, L=L):
            reach = {i}
            while True:
                add = {
                    j
                    for j in range(6)
                    if c in L[j] and ((j + 1) % 6 in reach or (j - 1) % 6 in reach)
                }
                if add <= reach:
                    return reach
                reach |= add

        def clear(i, L=L, component=component):
            j = (i + 1) % 6
            return any(
                all(
                    not component(i, x) & component(j, y)
                    for x, y in zip(L[i] - L[j], p)
                )
                for p in permutations(L[j] - L[i])
            )

        assert any(clear(i) for i in range(6))
        n += 1
    print("six-region windows, five names, first table fixed", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    probes()
    ring_examples()
    rings_small()

