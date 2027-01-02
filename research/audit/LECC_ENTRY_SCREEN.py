"""Sufficient test for offline edge lists with one short star. Requires NetworkX.

Rows are ordinary edge colours 0,...,k-1, independent of list entries.
Vertices and list entries may be any hashable objects. Edge IDs are positions.
PASS implies existence. UNKNOWN makes no assertion about colourability.
"""
from collections import defaultdict
from itertools import combinations
import networkx as nx


def _arcs(edges, rows, k, root):
    stars = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        if u == v or not isinstance(rows[i], int) or not 0 <= rows[i] < k:
            raise ValueError("Loop or invalid row")
        stars[u].append(i)
        stars[v].append(i)
    for s in stars.values():
        if len({rows[i] for i in s}) != len(s):
            raise ValueError("Ordinary colouring is improper")
    incident = stars.get(root, []) if root is not None else []
    used = {rows[i] for i in incident}
    order = sorted(set(range(k)) - used) + sorted(used)
    rank = {}
    d = len(incident)
    for j in range(k // 2):
        hi = k - 1 - j
        pair = {order[j], order[hi]}
        graph = nx.MultiGraph()
        for i, (u, v) in enumerate(edges):
            if rows[i] in pair:
                graph.add_edge(u, v, key=i)
        for comp in nx.connected_components(graph):
            trail = list(nx.eulerian_path(graph.subgraph(comp), keys=True))
            if incident and root in comp and graph.degree(root) == 1 and trail[0][0] == root:
                trail = [(v, u, i) for u, v, i in reversed(trail)]
            for u, v, i in trail:
                rank[u, i] = j
                rank[v, i] = hi
    if k % 2:
        for i, edge in enumerate(edges):
            if rows[i] == order[k // 2]:
                for v in edge:
                    rank[v, i] = k // 2
    for i in incident:
        rank[root, i] -= k - d
    out = [set() for _ in edges]
    for v, s in stars.items():
        heights = [rank[v, i] for i in s]
        if min(heights) < 0 or len(set(heights)) != len(s):
            raise ArithmeticError("Invalid local ranks")
        for i in s:
            out[i].update(h for h in s if rank[v, h] < rank[v, i])
    return out


def _prune(edges, out, lists):
    while True:
        support = defaultdict(nx.DiGraph)
        for i, neighbors in enumerate(out):
            for j in neighbors:
                shared = lists[i] & lists[j]
                if len(shared) >= 2:
                    for c in shared:
                        support[c].add_edge(i, j)
        kept = [set() for _ in edges]
        for c, dig in support.items():
            seeds = set()
            for comp in nx.strongly_connected_components(dig):
                shape = nx.Graph()
                shape.add_edges_from(edges[i] for i in comp)
                if not nx.is_bipartite(shape):
                    seeds.update(comp)
            stack = list(seeds)
            while stack:
                i = stack.pop()
                for j in dig.predecessors(i):
                    if j not in seeds:
                        seeds.add(j)
                        stack.append(j)
            for i in seeds:
                kept[i].add(c)
        kept = [s if len(s) >= 2 else set() for s in kept]
        if kept == lists:
            return lists
        lists = kept


def _square(out, lists):
    dig = nx.DiGraph()
    squares = []
    for i, neighbors in enumerate(out):
        for j in neighbors:
            for c, d in combinations(lists[i] & lists[j], 2):
                dig.add_edge((i, c), (j, d))
                dig.add_edge((i, d), (j, c))
                squares.append(((i, c), (i, d), (j, c), (j, d)))
    ids = {v: n for n, comp in enumerate(nx.strongly_connected_components(dig)) for v in comp}
    return next((s for s in squares if len({ids[v] for v in s}) == 1), None)


def screen(edges, rows, lists, k, root=None):
    """Check the given lists as-is. If needed, remove a forbidden root colour first."""
    edges, rows, lists = list(edges), list(rows), list(map(set, lists))
    if k < 1 or not len(edges) == len(rows) == len(lists):
        raise ValueError("Invalid k or number of edges, rows, lists")
    out = _arcs(edges, rows, k, root)
    for i, nbrs in enumerate(out):
        if len(lists[i]) <= sum(bool(lists[i] & lists[j]) for j in nbrs):
            raise ValueError("Active outdegree exceeds budget at edge %s" % i)
    kept = _prune(edges, out, lists)
    sq = _square(out, kept)
    return dict(result="PASS" if sq is None else "UNKNOWN", square=sq,
                initial=sum(map(len, lists)), remaining=sum(map(len, kept)))


def _chain(n):
    """The family from the note. Ordinary row 0 is absent at the short root."""
    if n < 5:
        raise ValueError("Use at least five triangles")
    edges, rows, lists = [], [], []

    def add(u, v, row, colours):
        edges.append((u, v))
        rows.append(row)
        lists.append(set(colours))

    for i in range(3):
        for j in range(3):
            if i or j:
                add(i, 3+j, (i+j+1) % 3, {0, 1, 2})
    prev = 0
    for i in range(n):
        a, b, c = range(6+3*i, 9+3*i)
        r = 1 + i % 2
        add(prev, a, r, {0, 4+2*i, 5+2*i})
        x = i % 4
        y, z, w = sorted(set(range(4)) - {x})
        add(a, b, 0, {x, y, z})
        add(b, c, r, {x, z, w})
        add(c, a, 3-r, {x, w, y})
        prev = b
    lists[-1].remove(x)
    lists[-2].remove(x)
    return edges, rows, lists, 3, c


if __name__ == "__main__":
    def require(test):
        if not test:
            raise AssertionError("Regression failed")

    edges, rows, lists, k, root = _chain(5)
    out = _arcs(edges, rows, k, root)
    require(_square(out, lists) is not None)
    for i in range(4):
        a, b, c = range(9+4*i, 12+4*i)
        require((b in out[a] and c in out[b] and a in out[c]) or
                (a in out[b] and b in out[c] and c in out[a]))
    case = screen(edges, rows, lists, k, root)
    require(case['result'] == 'PASS' and case['remaining'] == 0)
    print('Short root, direct test UNKNOWN, after pruning:', case)

    # K3,3 with one vertex replaced by a triangle, ordinary rows retained.
    graph = [(i, 3+j) for i in [1, 2] for j in range(3)]
    colouring = [(i+j) % 3 for i in [1, 2] for j in range(3)]
    for i in range(3):
        graph.extend([(6+i, 3+i), (6+i, 6+(i+1)%3)])
        colouring.extend([i, (i+2)%3])
    case = screen(graph, colouring, [{0, 1, 2}]*12, 3)
    require(case['result'] == 'UNKNOWN')
    print('Uniform G8, a known colourable instance:', case)
    case = screen([(0, 1)]*3, [0, 1, 2], [{0, 1, 2}]*3, 3)
    require(case['result'] == 'PASS')
    print('Three parallel edges:', case)
