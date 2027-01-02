"""Reproduce the examples in LECC_TWO_COLOUR_ROUTES.md. Python 3, no packages."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product

A, B = {1, 2}, {3, 4}


def incidence(E, S):
    d = defaultdict(list)
    for i in sorted(S):
        a, b = E[i]
        assert a != b
        d[a].append(i)
        d[b].append(i)
    return d


def components(E, S):
    """Walk paths and cycles. Return the vertex sequence and edge indices."""
    d = incidence(E, S)
    assert all(len(z) <= 2 for z in d.values())
    left = set(S)
    for v in sorted(d, key=lambda a: (len(d[a]), a)):
        if not left.intersection(d[v]):
            continue
        vs, es = [v], []
        while True:
            nxt = left.intersection(d[vs[-1]])
            if not nxt:
                break
            i = min(nxt)
            a, b = E[i]
            left.remove(i)
            vs.append(b if a == vs[-1] else a)
            es.append(i)
        yield vs, es
    assert not left


def matchings(E):
    d = incidence(E, range(len(E)))

    def rec(left):
        if not left:
            yield set()
            return
        for i in d[min(left)]:
            end = set(E[i])
            if end <= left:
                for rest in rec(left - end):
                    yield rest | {i}

    yield from rec(set(d))


def forward(E, U, M):
    """All partitions from this matching, with duplicate cycle choices suppressed."""
    I = set(range(len(E)))
    V = set(incidence(E, I))
    assert Counter(v for i in M for v in E[i]) == Counter(V)
    choices = []
    for vs, es in components(E, I - M):
        assert vs[0] == vs[-1]
        if not U.intersection(vs):
            if len(es) % 2:
                return
            continue
        choices.append([{i for i, v in zip(es, seq) if v in U}
                        for seq in (vs[1:], vs[:-1])])
    for selection in product(*choices):
        yield frozenset(M.union(*selection))


def robust(E, P, X):
    I = set(range(len(E)))
    for S in (X, I - X):
        if any(len(z) > 2 for z in incidence(E, S).values()):
            return False
        for vs, es in components(E, S):
            if vs[0] == vs[-1] and len(es) % 2:
                return False
            if len((P ^ X).intersection(es)) > 1:
                return False
    return True


def reverse(E, U, P, X):
    """Recover a matching only from the partition, without its original M."""
    I = set(range(len(E)))
    assert robust(E, P, X)
    assert len(P - X) == len(U) and 2 * len(X - P) == len(E) * 2 // 3 - 2 * len(U)
    M = set()
    for vs, es in components(E, X):
        cycle = vs[0] == vs[-1]
        assert len(es) % 2 == (not cycle)
        assert len(set(es) - P) == (not cycle)
        M.update(es[::2])
    for vs, es in components(E, I - X):
        assert len(U.intersection(vs)) == (vs[0] != vs[-1])
    assert X in forward(E, U, M)
    return M


def solve(E, X, m):
    z = [None] * len(E)
    for S, pair in [(X, A), (set(range(len(E))) - X, B)]:
        for _, es in components(E, S):
            forced = [j for j, e in enumerate(es) if m[e] in pair]
            assert len(forced) <= 1
            j = forced[0] if forced else 0
            start = min(pair - {m[es[j]]})
            for k, e in enumerate(es):
                z[e] = start if (k - j) % 2 == 0 else sum(pair) - start
    check(E, X, m, z)
    return z


def check(E, X, m, z):
    assert len(z) == len(m) == len(E)
    assert all(a != m[i] and a in (A if i in X else B) for i, a in enumerate(z))
    assert all(len(set(z[i] for i in es)) == len(es)
               for es in incidence(E, range(len(E))).values())


def restore(E, X, m, z, pair):
    z = z.copy()
    flips = []
    for _, es in components(E, {i for i, a in enumerate(z) if a in pair}):
        if any(z[i] == m[i] for i in es):
            flips.append(es)
            for i in es:
                z[i] = sum(pair) - z[i]
    check(E, X, m, z)
    return z, flips


def J(E, m):
    return sum(m[i] != m[j] for es in incidence(E, range(len(E))).values()
               for i, j in combinations(es, 2))


def example(E, U, exhaustive=False):
    I = set(range(len(E)))
    d = incidence(E, I)
    assert all(len(z) == 3 for z in d.values()) and U <= set(d)
    assert all(len(set(e) & U) <= 1 for e in E)
    P = {i for i in I if U.intersection(E[i])}
    all_M = list(matchings(E))
    Xs = {X for M in all_M for X in forward(E, U, M)}
    for X in Xs:
        reverse(E, U, P, X)
    if exhaustive:
        independent = {frozenset(S) for r in range(len(E) + 1)
                       for S in combinations(range(len(E)), r) if robust(E, P, set(S))}
        assert Xs == independent
    print("vertices, perfect matchings, distinct partitions:", len(d), len(all_M), len(Xs))
    return all_M, Xs


def test_twenty():
    H = [(0, 1), (0, 3), (0, 4), (1, 2), (1, 7), (2, 3),
         (2, 6), (3, 5), (4, 5), (4, 7), (5, 6), (6, 7)]
    E = [(v, 8 + j) for j, e in enumerate(H) for v in e] + [
        (8, 13), (17, 18), (19, 15), (16, 12), (10, 14), (9, 11)]
    U = set(range(8))
    r = [0, 1, 1, 0, 2, 0, 0, 1, 2, 1, 0, 1, 2, 0, 2,
         0, 2, 1, 1, 2, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2]
    assert all({r[i] for i in s} == {0, 1, 2} for s in incidence(E, range(30)).values())
    adj = {v: {w for i in s for w in E[i] if w != v}
           for v, s in incidence(E, range(30)).items()}
    assert all(len(s) == 3 for s in adj.values())
    assert all(not adj[a].intersection(adj[b]) for a, b in E)
    q = deque([0])
    dist = {0: 0}
    while q:
        v = q.popleft()
        for w in adj[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                q.append(w)
    assert len(dist) == 20 and any(dist[a] == dist[b] for a, b in E)
    _, Xs = example(E, U)
    M = {i for i, a in enumerate(r) if a == 0}
    X = next(forward(E, U, M))
    assert X in Xs and X - set(range(24)) == {25, 27}
    m = [3, 4] * 12 + [1, 2] * 3
    mm = [4 if a == 3 else a for a in m]
    z = solve(E, X, mm)
    old, flips = restore(E, X, m, z, B)
    assert J(E, m) > J(E, mm) and max(map(len, flips)) > 1
    print("A mask:", ''.join(str(int(i in X)) for i in range(30)))
    for missing, col in [(mm, z), (m, old)]:
        print("J, omissions, colours:", J(E, missing),
              ''.join(map(str, missing)), ''.join(map(str, col)))
    print("flipped components (0-based):", flips)


def test_small():
    # A double edge in C, both orientations; plus examples with no admissible M.
    example([(0, 1)] * 3, {0}, True)
    example([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
             (0, 3), (1, 4), (2, 5)], {0}, True)
    E = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5),
         (3, 4), (4, 5), (5, 3)]
    assert not list(forward(E, {0}, {3, 4, 5}))
    E = []
    for i in range(3):
        v, a, b = 1 + i, 4 + 2*i, 5 + 2*i
        E.extend([(0, a), (v, a), (v, b), (v, b), (a, b)])
    Ms, Xs = example(E, {0, 1, 2, 3}, True)
    assert not Ms and not Xs


def clauses(E, P, M, cycles):
    for i in M:
        a, b = (v + 1 for v in E[i])
        if i in P:
            yield -a, -b
        else:
            yield -a, -a
            yield -b, -b
    for vs, es in cycles:
        order = [v + 1 for v in vs[1:]]
        for i, x, y in zip(es, order, order[1:] + order[:1]):
            yield -x, -y
            if i not in P:
                yield -x, -x
        marked = [v for i, v in zip(es, order) if i in P]
        if len(marked) >= 2:
            yield from zip(marked, marked[1:] + marked[:1])


def orientations(E, M):
    options = []
    for vs, es in components(E, set(range(len(E))) - M):
        assert vs[0] == vs[-1]
        if len(es) % 2:
            return
        options.append([(vs, es), (vs[::-1], es[::-1])])
    yield from product(*options)


def heads(E, P, M, cycles):
    """Kosaraju on implications. Literals are signed (vertex+1)."""
    g, h = defaultdict(list), defaultdict(list)
    for a, b in clauses(E, P, M, cycles):
        for s, t in [(-a, b), (-b, a)]:
            g[s].append(t)
            h[t].append(s)
    literals = {k * (v+1) for e in E for v in e for k in (-1, 1)}
    seen, finish = set(), []
    for start in sorted(literals):
        stack = [(start, False)]
        while stack:
            v, done = stack.pop()
            if done:
                finish.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((w, False) for w in g[v])
    idx = {}
    for j, v in enumerate(reversed(finish)):
        stack = [v]
        while stack:
            w = stack.pop()
            if w not in idx:
                idx[w] = j
                stack.extend(h[w])
    if any(idx[v] == idx[-v] for v in literals):
        return None
    Y = {v - 1 for v in literals if v > 0 and idx[v] > idx[-v]}
    assert all(idx[a] > idx[-a] or idx[b] > idx[-b] for a, b in clauses(E, P, M, cycles))
    T = {i for vs, es in cycles for i, v in zip(es, vs[1:]) if v in Y}
    assert robust(E, P, M | T)
    return M | T


def test_clauses():
    E = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
         (0, 3), (1, 4), (2, 5)]
    I = set(range(len(E)))
    M = {0, 3, 8}
    P = {0, 1, 2, 8}
    C = next(orientations(E, M))
    X = heads(E, P, M, C)
    assert X == {0, 1, 3, 8}
    print("Prism, non-cut example:", sorted(X))
    # Directly check the 2-SAT implementation against the defining local conditions.
    n = 0
    for C in orientations(E, M):
        for bit in product((0, 1), repeat=len(E)):
            P = {i for i in I if bit[i]}
            generated = heads(E, P, M, C)
            def local(Y):
                T = {i for vs, es in C for i, v in zip(es, vs[1:]) if v in Y}
                if T - P or any(len(z) > 1 for z in incidence(E, T).values()):
                    return False
                if any(len(Y.intersection(E[i])) > int(i in P) for i in M):
                    return False
                return all(len(P.intersection(es)) <= 1 for vs, es in components(E, I - M - T))
            exists = any(local({v for v in range(6) if y[v]})
                         for y in product((0, 1), repeat=6))
            assert exists == (generated is not None)
            n += 1
    print("Prism, fixed matching, local checks:", n)
    E = list(combinations(range(4), 2))
    M, P = {0, 5}, {0, 1, 2, 3}
    assert all(heads(E, P, M, C) is None for C in orientations(E, M))
    assert robust(E, P, M | {2, 3})
    print("K4, both directions fail, same matching still works with one changed cycle edge.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, assertions are required")
    test_twenty()
    test_small()
    test_clauses()
    print("OK")
