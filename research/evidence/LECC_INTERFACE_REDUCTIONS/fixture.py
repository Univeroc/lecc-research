"""Fixture adapted from project A53/check_interface_components.py (27 December 2026)."""

from collections import defaultdict

I = (1, 2, 3)
S = {i: frozenset({1, 2, 3, 4} - {i}) for i in range(1, 5)}
q = {1: 2, 2: 3, 3: 1}
p = {i: q[q[i]] for i in I}


def incidence(G):
    adj = defaultdict(list)
    for e, (u, v, _, _) in G.items():
        assert u != v
        adj[u].append(e)
        adj[v].append(e)
    return adj


def traverse(G, adj, seed, allowed):
    seen, stack = {seed}, [seed]
    while stack:
        for v in G[stack.pop()][:2]:
            for e in adj[v]:
                if e not in seen and allowed(e):
                    stack.append(e)
                    seen.add(e)
    return seen


def normal(G, solution=None):
    adj = incidence(G)
    if solution is None:
        solution = {e: row for e, (_, _, _, row) in G.items()}
        assert set(solution.values()) <= set(I)
    else:
        assert solution.keys() == G.keys()
        assert all(solution[e] in S[G[e][2]] for e in G)
    assert all(len({solution[e] for e in es}) == len(es) == 3 for es in adj.values())


def stats(G):
    normal(G)
    adj = incidence(G)
    assert len(traverse(G, adj, next(iter(G)), lambda e: True)) == len(G)
    blocks, unseen = {}, set(G)
    while unseen:
        start = next(iter(unseen))
        i = G[start][2]
        part = traverse(G, adj, start, lambda e, i=i: G[e][2] == i)
        assert i not in blocks
        blocks[i] = part
        unseen -= part
    W = [{G[e][2] for e in es} for es in adj.values()]
    W = [w for w in W if len(w) > 1]
    contacts = sum(map(len, W))
    return (
        len(adj),
        len(G),
        len(blocks),
        contacts - len(W),
        contacts - len(W) - len(blocks) + 1,
    )


def build(m, twist=False):
    G, pairs = {}, {i: [] for i in I}

    def add(e, a, b, i, r):
        assert e not in G
        G[e] = (a, b, i, r)

    n = 2 * m
    edges = [(a, (a + 1) % n, 1 + a % 2) for a in range(n)]
    edges += [(a, a + m, 3) for a in range(m)]
    near = {}
    for u, v, i in edges:
        a, b = ("a", i, u), ("a", i, v)
        j = len(pairs[i])
        pairs[i].append((a, b))
        add(("mid", i, j), a, b, 4, p[i])
        for t, x, side in [(u, a, 0), (v, b, 1)]:
            add(("arm", i, t), ("u", t), x, 4, q[i] if twist and t == 0 else i)
            if t == 0:
                near[i] = (x, j, side)
    for i in I:
        size = n + (4 if i == 1 else 2)
        V = [("ring", i, j) for j in range(size)]
        for j in range(size):
            if i == 2 and j == 0:
                add(("c", 0), V[0], "c", i, 1)
                add(("c", 1), "c", "d", i, 3)
                add(("c", 2), "d", V[1], i, 1)
            else:
                add(
                    ("ring", i, j),
                    V[j],
                    V[(j + 1) % size],
                    i,
                    p[i] if j % 2 == 0 else i,
                )
        for t in range(2):
            add(("z", i, t), V[t], ("z", t), i, q[i])
        for j, pair in enumerate(pairs[i]):
            for t, x in enumerate(pair):
                if twist and x == near[i][0]:
                    x = near[q[i]][0]
                add(("spoke", i, j, t), V[2 + 2 * j + t], x, i, q[i])
        if i == 1:
            add(("extra", 0), V[-2], "c", 1, 2)
            add(("extra", 1), V[-1], "d", 1, 2)
    assert len({frozenset(data[:2]) for data in G.values()}) == len(G)
    assert stats(G) == (14 * m + 12, 21 * m + 18, 4, 6 * m + 6, 6 * m + 3)
    normal(G, {e: (4 if i == r else r) for e, (_, _, i, r) in G.items()})
    return G, pairs
