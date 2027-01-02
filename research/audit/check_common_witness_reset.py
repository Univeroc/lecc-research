"""Reproduce the finite checks in LECC_COMMON_WITNESS_RESET.md.

Python 3.11, networkx 3.6.1, python-sat 1.9.dev27.
Pass --explore to also run the separate small-graph search in section 7.
"""
import sys
import time
from itertools import combinations

import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool


def analyse(E, k, q, limit=40):
    """Search for an uncolourable list assignment with k-colourable supports."""
    N = len(E)
    V = IDPool()
    adj = [(i, j) for i, j in combinations(range(N), 2) if set(E[i]) & set(E[j])]
    allow = lambda e, c: V.id(('a', e, c))
    mark = lambda e, c, r: V.id(('b', e, c, r))
    pick = lambda e, c: e * q + c + 1

    def oneof(sol, lits):
        sol.add_clause(lits)
        for a, b in combinations(lits, 2):
            sol.add_clause([-a, -b])
    st = time.monotonic()
    with Solver(name='cadical195') as S, Solver(name='cadical195') as R:
        for i in range(N):
            oneof(R, [pick(i, c) for c in range(q)])
            for subset in combinations(range(q), k + 1):
                S.add_clause([-allow(i, c) for c in subset])
            for subset in combinations(range(q), q - k + 1):
                S.add_clause([allow(i, c) for c in subset])
            for c in range(q):
                S.add_clause([-allow(i, c)] + [mark(i, c, r) for r in range(k)])
        for i, j in adj:
            for c in range(q):
                R.add_clause([-pick(i, c), -pick(j, c)])
                for r in range(k):
                    S.add_clause([-mark(i, c, r), -mark(j, c, r)])
        for c in range(k):
            S.add_clause([allow(0, c)])
        for c in range(q):
            for i in range(N):
                for r in range(1, k):
                    S.add_clause([-mark(i, c, r)] + [mark(j, c, r - 1) for j in range(i)])
        if q == k + 1:
            for i in range(N):
                for c in range(1, k):
                    S.add_clause([allow(i, c)] + [-allow(j, c - 1) for j in range(i)])
        it = 0
        while time.monotonic() - st < limit:
            if not S.solve():
                return ('NO', it, round(time.monotonic() - st, 2))
            val = set(S.get_model())
            it += 1
            forbidden = [-pick(i, c) for i in range(N) for c in range(q) if allow(i, c) not in val]
            if not R.solve(assumptions=forbidden):
                return ('FOUND', it, E, [[c for c in range(q) if allow(i, c) in val] for i in range(N)])
            t = set(R.get_model())
            row = [next((c for c in range(q) if pick(i, c) in t)) for i in range(N)]
            S.add_clause([-allow(i, c) for i, c in enumerate(row)])
        return ('UNKNOWN', it)


def examples():
    yield ('petersen', list(nx.petersen_graph().edges()), 3)
    yield ('double triangle bridge', [(0, 1), (0, 2), (1, 2), (1, 2), (0, 3), (3, 4), (3, 5), (4, 5), (4, 5)], 3)
    yield ('K5', list(nx.complete_graph(5).edges()), 4)
    yield ('subdivided K4', [(0, 4), (4, 1)] + list(nx.complete_graph(4).edges())[1:], 3)
    yield ('three petals', sum(([(0, i), (i, i + 1), (i, i + 2), (i + 1, i + 2), (i + 1, i + 2)] for i in (1, 4, 7)), []), 3)
    yield ('cycle5double', list(nx.cycle_graph(5).edges()) * 2, 4)
    yield ('Petersen-v', [(u, v) for u, v in nx.petersen_graph().edges() if u * v], 3)
    yield ('two diamonds', [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 0), (0, 5), (5, 6), (5, 7), (6, 7), (6, 7)], 3)


# Build the graph from scratch, without fixing any row assignments.
def paired_ring(k, simple=False, copies=1, join=False):
    assert k >= 2 and (not join or (k >= 3 and copies >= 2))
    G = nx.MultiGraph()
    q = k + 1

    def add(u, v, i):
        key = G.add_edge(u, v)
        G[u][v][key]['skip'] = i

    def wire(u, v, i, tag):
        if not simple:
            add(u, v, i)
            return
        left = lambda j: (tag, 'left', j)
        right = lambda j: (tag, 'right', j)
        for a in range(k):
            for b in range(k):
                if a or b:
                    add(left(a), right(b), i)
        add(u, right(0), i)
        add(left(0), v, i)
    for h in range(copies):
        for i in range(q):
            u = (h, 'u', i)
            v = (h, 'v', i)
            w = (h, 'v', (i + 1) % q)
            if not join or i:
                add(u, v, i)
            else:
                a = lambda j: (h, 'a', j)
                b = lambda j: (h, 'b', j)
                add(v, a(1), 0)
                add(u, a(4), 0)
                for p, z in [(1, 2), (2, 3), (3, 4)]:
                    add(a(p), a(z), 0)
                for p, z in [(2, 4), (4, 1), (1, 3)]:
                    add(b(p), b(z), 0)
                for j in range(1, 5):
                    for r in range(k - 2):
                        wire(a(j), b(j), 0, ('sp', h, j, r))
                add(b(3), ((h + 1) % copies, 'b', 2), 0)
            for t in range(k - 1):
                if t == 0:
                    add(u, w, i)
                else:
                    wire(u, w, i, ('fat', h, i, t))
    assert nx.is_connected(G)
    assert all((d == k for _, d in G.degree))
    if simple:
        assert len(set((frozenset((u, v)) for u, v in G.edges()))) == G.number_of_edges()
    if not join:
        assert nx.is_bipartite(G)
    return G


def feasible(G, k, mode):
    assert mode in {'ordinary', 'list', 'rows'}
    E = list(G.edges(keys=True, data='skip'))
    inc = {v: [] for v in G}
    V = IDPool()

    def pos(i, c, r):
        return V.id((i, c, r))
    with Solver(name='cadical195') as s:

        def atmost(lits):
            for x, y in combinations(lits, 2):
                s.add_clause([-x, -y])

        def exactly(lits):
            s.add_clause(lits)
            atmost(lits)
        for i, (u, v, key, skip) in enumerate(E):
            inc[u].append(i)
            inc[v].append(i)
            opts = [c for c in range(k + 1) if c != skip]
            if mode == 'ordinary':
                exactly([pos(i, 0, r) for r in range(k)])
            elif mode == 'list':
                exactly([pos(i, c, 0) for c in opts])
            else:
                for c in opts:
                    exactly([pos(i, c, r) for r in range(k)])
                s.add_clause([pos(i, c, 0) for c in opts])
        for edges in inc.values():
            if mode == 'ordinary':
                for r in range(k):
                    atmost([pos(i, 0, r) for i in edges])
            else:
                for c in range(k + 1):
                    for r in range(k if mode == 'rows' else 1):
                        atmost([pos(i, c, r) for i in edges if c != E[i][3]])
        return s.solve()


def test():
    for k, simple, t in [(k, False, 1) for k in range(2, 7)] + [(2, True, 1), (3, True, 1), (4, True, 1), (3, True, 2)]:
        G = paired_ring(k, simple, t, t > 1)
        ans = tuple((feasible(G, k, mode) for mode in ('ordinary', 'list', 'rows')))
        print('k, simple request, copies, vertices, edges, (ordinary, list, row cover):', k, simple, t, len(G), G.number_of_edges(), ans, flush=True)
        assert ans == (True, True, False)


def test_maximum_union(k, p, b):
    """Section 3.1. Test if each support edge extends to any maximum matching."""
    assert k >= 2 and p > k and b >= 1
    n, w = p*b, k-1
    graph = nx.Graph()
    left = {(0, i, a) for i in range(n) for a in range(w)}
    for i in range(n):
        skip = min(i % p, k)  # k denotes the extra colour
        for a in range(w):
            u = (0, i, a)
            graph.add_edge(u, (1, (i+1) % n, a), skip=k)
            for j in range(w):
                graph.add_edge(u, (1, i, j), skip=skip)
    assert nx.is_connected(graph) and nx.is_bipartite(graph)
    assert all(d == k for _, d in graph.degree())
    for mode in ("ordinary", "list", "rows"):
        assert feasible(nx.MultiGraph(graph), k, mode)

    def size(h):
        matching = nx.bipartite.hopcroft_karp_matching(h, top_nodes=left & set(h))
        return len(matching) // 2

    forced = None
    for c in range(k+1):
        h = nx.Graph()
        h.add_nodes_from(graph)
        h.add_edges_from((u, v) for u, v, d in graph.edges(data="skip") if d != c)
        best = size(h)
        if c == k:
            assert best == k*b*w
            assert all(not h.has_edge(*e) for e in forced)
            break
        assert best == n*w
        eligible = set()
        for u, v in h.edges():
            residual = h.copy()
            residual.remove_nodes_from((u, v))
            if 1 + size(residual) == best:
                eligible.add(frozenset((u, v)))
        assert len(eligible) == best
        if forced is None:
            forced = eligible
        assert forced == eligible
    covered = len(forced)+best
    print("k, period, repetitions, vertices, covered, edges:",
          k, p, b, len(graph), covered, graph.number_of_edges(), flush=True)
    assert covered == n*w+k*b*w


if __name__ == '__main__':
    test()
    for case in ((2, 5, 2), (3, 30, 1), (3, 7, 3), (4, 6, 2)):
        test_maximum_union(*case)
    if '--explore' in sys.argv:
        for name, edges, k in examples():
            print(name, analyse(edges, k, k + 1, 15), flush=True)
