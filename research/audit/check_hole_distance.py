"""Layered cubic graphs of LECC_HOLE_DISTANCE.md. Standard library only.

Run: python -X utf8 audit/check_hole_distance.py
"""

from collections import defaultdict
from itertools import combinations

from check_hole_50 import G, I, near, full, rows, require


def build(m):
    # Values on an edge are (ordinary row, initial colour, final colour).
    K = frozenset({1, 2, 3})
    edges = []
    starts = {}
    offset = 50

    def old(e):
        return rows[e] + 1, near[e], full[e]

    def add(a, b, data, F=K):
        edges.append((a, b, data, F))

    def other(x, y):
        return tuple(min(K - {a, b}) for a, b in zip(x, y))

    for e in sorted(I):
        a, b, F = G[e]
        add(a, b, old(e), F)
    for e in range(57, 75, 2):
        y = other(old(e), old(e + 1))
        outs = []
        for h in (e, e + 1):
            x = old(h)
            z = other(x, y)
            for u in G[h][:2]:
                b = offset
                offset += 4
                starts[u, h] = len(edges)
                add(u, b, x)
                for j, col in enumerate((y, z, x, z)):
                    add(b + j, b + (j + 1) % 4, col)
                tip = (b+1, b+2, b+3)
                for _ in range(m):
                    b = offset
                    offset += 6
                    for j, col in enumerate((x, y, y)):
                        add(tip[j], b + 2*j, col)
                    for j, col in enumerate((y, z, x, z, x, z)):
                        add(b+j, b + (j + 1) % 6, col)
                    tip = (b+1, b+3, b+5)
                outs.append(tip)
        for i, j in ((0, 1), (2, 3)):
            add(outs[i][0], outs[j][0], old(e + i//2))
        for i in range(2):
            for j in range(2):
                add(outs[i][j+1], outs[j+2][i+1], y)
    return edges, offset, starts


def check(m, cuts):
    edges, n, starts = build(m)
    require((n, len(edges)) == (194+216*m, 291+324*m), "size")
    require(len(starts) == 36, "contacts")
    pairs = {frozenset((a,b)) for a,b,_,_ in edges}
    require(len(pairs) == len(edges) and all(len(x) == 2 for x in pairs), "simple")
    inc = defaultdict(list)
    nb = defaultdict(set)
    for a,b,C,F in edges:
        require(C[0] in (1, 2, 3) and (C[1] in F or C[1] == -1) and C[2] in F, "lists")
        inc[a].append(C)
        inc[b].append(C)
        nb[a].add(b)
        nb[b].add(a)
    require(list(sorted(inc)) == list(range(n)), "vertices")
    require(sum(x[2][1] == -1 for x in edges) == 1 and edges[0][2][1] == -1, "hole")
    for u in range(n):
        require(len(inc[u]) == 3 and all(len(set(C)) == 3 for C in zip(*inc[u])), ("star",u))
    parity = {0: 0}
    queue = [0]
    for u in queue:
        for v in nb[u] - parity.keys():
            parity[v] = 1 - parity[u]
            queue.append(v)
    require(len(queue) == n and any(parity[u] == parity[v] for u,v,_,_ in edges), "nonbipartite")
    if cuts:
        # After deleting each one vertex, find cut vertices in one DFS.
        import sys
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 2*n + 100))
        for skip in range(n):
            tick = {}
            low = {}

            def visit(u, parent):
                low[u] = tick[u] = len(tick)
                children = 0
                for v in nb[u]:
                    if v in (skip, parent):
                        continue
                    if v not in tick:
                        visit(v, u)
                        children += 1
                        if parent is not None:
                            require(low[v] < tick[u], ("cut", skip, u))
                        low[u] = min(low[u], low[v])
                    else:
                        low[u] = min(low[u], tick[v])
                if parent is None:
                    require(children < 2, ("cut at root", skip, u))
            visit(int(skip == 0), None)
            require(len(tick) == n - 1, "disconnected")
    print("m =", m, "vertices =", n, "edges =", len(edges), "cuts checked =", cuts,
          "actual exterior distance =", sum(C[1] != C[2] for _, _, C, _ in edges[57:]))


if __name__ == "__main__":
    for height in (0, 1, 2, 5, 100):
        check(height, height <= 2)
