"""Check the local proof and construct unlifted examples. Python 3, standard library."""
from collections import Counter
from itertools import combinations, product


R = {1, 2, 3}


def key(x, y):
    assert x != y
    return min(x, y), max(x, y)


def k4():
    return {(x, y): x ^ y for x, y in combinations(range(4), 2)}


def expand(g, v):
    """Reuse v for a child. The ith child carries external row i."""
    t = max(max(e) for e in g) + 1
    children = {1: v, 2: t, 3: t + 1}
    arms = {g[e]: sum(e) - v for e in g if v in e}
    assert set(arms) == R
    for i, u in arms.items():
        del g[key(u, v)]
    for i, u in arms.items():
        g[key(u, children[i])] = i
        j, k = sorted(R - {i})
        g[key(children[j], children[k])] = i
    return children


def tile():
    g = k4()
    expand(g, 0)
    expand(g, 1)
    links = {r: sum(e) - 3 for e, r in g.items() if 3 in e}
    inside = {e: r for e, r in g.items() if 3 not in e}
    assert Counter(inside.values()) == {i: 3 for i in R}
    return g, links, inside


def solutions(edges, domains):
    used = {v: set() for e in edges for v in e}
    def rec(i, s):
        if i == len(edges):
            yield tuple(s)
            return
        u, v = edges[i]
        for c in sorted(domains[i] - used[u] - used[v]):
            used[u].add(c)
            used[v].add(c)
            yield from rec(i + 1, s + [c])
            used[u].remove(c)
            used[v].remove(c)
    yield from rec(0, [])


def check_tile():
    graph, links, inside = tile()
    assert len(list(solutions(list(graph), [R] * 12))) == 6
    edges = list(inside) + [(links[i], 8 + i) for i in sorted(R)]
    counts = []
    for row in sorted(R):
        a = [i for i, e in enumerate(inside) if inside[e] == row]
        L = [R.copy() for _ in edges]
        for i, c in zip(a, sorted(R)):
            L[i] = R - {c} | {4}
        # The three port tips are distinct leaves. No boundary word is assumed.
        words = list(solutions(edges, L))
        assert min(sum(w[i] == 4 for i in a) for w in words) == 1
        counts.append(len(words))
    print("tile: 6 ordinary labelings; local solution counts", counts)


def example(q, t):
    assert q >= 4 and t >= 1 and q * t % 2 == 0
    requests = list(product(range(1, 4), range(1, q + 1))) * t
    n = len(requests)
    g = k4()
    for v in range((n - 4) // 2):
        expand(g, v)
    # Match each vertex to a different incident edge, excluding row d for d<=3.
    eligible = [[e for e in g if v in e and g[e] != d]
                for v, (j, d) in enumerate(requests)]
    owner = {}
    def find(v, seen):
        for e in eligible[v]:
            if e not in seen:
                seen.add(e)
                if e not in owner or find(owner[e], seen):
                    owner[e] = v
                    return True
        return False
    for v in range(n):
        assert find(v, set())
    rows = {v: g[e] for e, v in owner.items()}
    centers, changed = {}, []
    for v, (j, d) in enumerate(requests):
        children = expand(g, v)
        p = children[rows[v]]
        centers[p] = (j, d)
        if d in R:
            x, y = sorted(R - {d})
            changed.append(key(children[x], children[y]))
    assert all(len(set(e) & centers.keys()) <= 1 for e in g)
    real = dict(g)
    for e in changed:
        real[e] = 4
    # Only unassigned edges still need a list.
    L = {e: ({1, 2, 3, 4} - {1 if c != 1 else 2}) for e, c in real.items()}
    _, links, inside = tile()
    top = max(max(e) for e in g) + 1
    for p, (j, d) in centers.items():
        lab = {g[e]: real[e] for e in g if p in e}
        P = set(lab.values())
        assert P == (R - {d} | {4} if d in R else R)
        vertices = sorted({v for e in inside for v in e})
        m = dict(zip(vertices, [p] + list(range(top, top + 6))))
        top += 6
        for e in [e for e in g if p in e]:
            i = g.pop(e)
            real.pop(e)
            L.pop(e)
            z = key(sum(e) - p, m[links[i]])
            g[z], real[z], L[z] = i, lab[i], P
        omit = iter(sorted(P))
        for (x, y), i in inside.items():
            z = key(m[x], m[y])
            A = P if i != j else P - {next(omit)} | {d}
            g[z], real[z], L[z] = i, lab[i] if lab[i] in A else d, A
    return g, real, L


def verify(q, t):
    g, real, L = example(q, t)
    assert g.keys() == real.keys() == L.keys()
    V = set().union(*g)
    assert len(V) == 27 * q * t
    assert all(len(L[e]) == 3 and real[e] in L[e] for e in g)
    assert set().union(*L.values()) == set(range(1, q + 1))
    for v in V:
        E = [e for e in g if v in e]
        assert len(E) == 3 and {g[e] for e in E} == R
        assert len({real[e] for e in E}) == 3
        assert len(set().union(*(L[e] for e in E))) <= 4
    count = Counter((g[e], real[e]) for e in g)
    assert all(count[i, d] >= t for i in R for d in range(1, q+1))
    assert all(count[i, d] == t for i in R for d in range(5, q+1))
    print("q,t =", q, t, "vertices =", len(V), "row counts =",
          [[count[i, d] for d in range(1, q+1)] for i in sorted(R)])


def stress():
    # Triangle 012, arms 03 14 25 and a K_{3,2}. Every perfect matching
    # hits one edge of each omission group. A two-color row is still possible.
    edges = [(1,2),(2,0),(0,1),(0,3),(1,4),(2,5),
             (3,6),(4,6),(5,6),(3,7),(4,7),(5,7)]
    omit = [i for i in range(1,5) for _ in range(3)]
    ms = [s for s in combinations(range(12),4)
          if len(set().union(*(edges[i] for i in s))) == 8]
    assert all({omit[i] for i in s} == {1,2,3,4} for s in ms)
    M = (0,3,7,11)
    words = solutions(edges, [{1,2,3,4} - {d} for d in omit])
    w = next(w for w in words if {w[i] for i in M} == {1,2})
    print("G8: M =", M, "witness =", w)
    for E, lists, row in [(edges, [{1,2,3,4} - {d} for d in omit], M),
                          ([(0,1)] * 3, [R]*3, (0,))]:
        check_pair(E, lists, row)
    assert len(list(solutions([(0,1)] * 3, [R] * 3))) == 6


def check_pair(E, L, M):
    # Compare component minima with a direct search in the relaxed lists.
    pair = {1,2}
    I = [i for i in range(len(E)) if i not in M]
    residual = [(L[i] - pair) | ({0} if L[i] & pair else set()) for i in I]
    scores = {}
    for s in solutions([E[i] for i in I], residual):
        left = set(M) | {i for i, c in zip(I, s) if c == 0}
        score = 0
        while left:
            C = {left.pop()}
            while True:
                touched = set().union(*(E[i] for i in C))
                extra = {i for i in left if touched.intersection(E[i])}
                if not extra:
                    break
                C.update(extra)
                left -= extra
            score += min(sum((x if i in M else 3-x) not in L[i] for i in C)
                         for x in pair)
        scores[s] = score
    relaxed = [pair if i in M else (L[i] | pair if L[i] & pair else L[i])
               for i in range(len(E))]
    actual = {}
    for w in solutions(E, relaxed):
        s = tuple(0 if w[i] in pair else w[i] for i in I)
        cost = sum(c not in L[i] for i,c in enumerate(w))
        actual[s] = min(cost,actual.get(s,len(E)+1))
    assert scores == actual
    print("component costs", dict(Counter(scores.values())))


if __name__ == "__main__":
    stress()
    check_tile()
    verify(4, 2)
    verify(7, 2)
