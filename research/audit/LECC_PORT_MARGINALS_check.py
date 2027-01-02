"""Verification for LECC_PORT_MARGINALS.md. Python 3.10+ standard library.
No optimisation or input files are needed to check the displayed witnesses.
"""
from collections import Counter, defaultdict
from itertools import product


def permutation_table(k):
    # q[t] maps symbols 1,...,k to a permutation, with first-column value t.
    sym = list(range(1, k+1))
    rows = [sym, [2, 1] + sym[3:] + [3]]
    for t in range(3, k+1):
        partner = {}

        def join(i, seen):
            for c in sym:
                if c not in seen and all(row[i] != c for row in rows):
                    seen.add(c)
                    if c not in partner or join(partner[c], seen):
                        partner[c] = i
                        return True
            return False

        for i in range(k):
            assert join(i, set())
        rows.append([next(c for c in sym if partner[c] == i) for i in range(k)])
    assert all(sorted(c) == sym for c in zip(*rows))
    return sorted(rows, key=lambda row: row[0])


def lists(k):
    p = set(range(1, k+2))
    return {(i, j): tuple(sorted(p - {1 if not i else 2 if not j else k+1}))
            for i, j in product(range(k), repeat=2)}


# Each token lists the colour at the row and the column. The last
# two records need opposite orders on the single mismatched T.
SMALL = """
22 33 44 33 22 11 44 11 33
22 44 33 44 33 22 33 22 11
33 22 44 44 11 33 11 33 22
33 44 22 11 22 33 44 33 11
44 22 33 11 33 21 33 11 22
44 33 22 33 11 21 11 22 33
"""


def plans(k, double):
    z = k+1
    if double and k == 3:
        for n, line in enumerate(SMALL.strip().splitlines()):
            yield {e: tuple(map(int, c)) for e, c in zip(lists(k), line.split())}, n == 5
        return
    rows = permutation_table(k) if double else [
        [1+(j+t) % k for j in range(k)] for t in range(k)]
    for copy, row in product(range(2 if double else 1), rows):
        t, pairs = row[0], {}
        for i, j in lists(k):
            c = row[(i+j) % k]
            if not i and not j:
                a, b = (z, 2) if t == 1 else (2, z) if t == 2 else (t, t)
                if double:
                    b = a
            elif not i:
                a = b = z if c == 1 else c
            elif not j:
                a = b = z if c == 2 else c
                if double and t == 1 and c == 2:
                    b = 1
                if double and t == 2 and c == 1 and copy:
                    a = b = z
            else:
                a = b = c
            pairs[i, j] = a, b
        yield pairs, bool(copy)


def check_plans(k, double):
    L = lists(k)
    cnt = defaultdict(Counter)
    costs = []
    for data, reverse in plans(k, double):
        for i in range(k):
            assert len({data[i, j][0] for j in range(k)}) == k
            assert len({data[j, i][1] for j in range(k)}) == k
        costs.append(sum(x != y for x, y in data.values()))
        for e, (x, y) in data.items():
            assert x in L[e] and y in L[e]
            if reverse:
                x, y = y, x
            cnt[e, 0][x] += 1
            cnt[e, 1][y] += 1
    assert sum(costs) == 2 and max(costs) == 1
    assert len(costs) == (1+double)*k
    for e, end in product(L, (0, 1)):
        assert cnt[e, end] == Counter({c: 1+double for c in L[e]})


def check_small():
    # Exhaustive test on the original 3 by 3 array. Also collect all
    # feasible sets on the two sides of its corner.
    L = lists(3)
    R = [set() for _ in range(3)]
    C = [set() for _ in range(3)]
    seen = Counter()

    def visit(idx):
        if idx == 9:
            x, = set(L[0, 0])-R[0]
            for y in set(L[0, 0])-C[0]:
                seen[x, y] += 1
            return
        i, j = divmod(idx, 3)
        for c in set(L[i, j])-R[i]-C[j]:
            R[i].add(c)
            C[j].add(c)
            visit(idx+1)
            C[j].remove(c)
            R[i].remove(c)
    visit(1)
    assert {a for a, b in seen if a == b} == {2, 3}
    print("K33 corner with all other edges matched", sorted(seen.items()))


def four_port(k, x):
    # labels 1..4 on the outer path and 5..8 on the inner path.
    # All four external links use x.
    p = list(range(1, k+1))
    p = p[x-1:]+p[:x-1]
    yield 2, 3, x
    yield 8, 5, x
    cycle = [1, 2, 6, 8, 4, 3, 7, 5, 1]
    for i, (s, t) in enumerate(zip(cycle, cycle[1:])):
        yield s, t, p[1+i % 2]
    for i in range(1, 5):
        for colour in p[3:]:
            yield i, i+4, colour


def check_port3():
    # Recompute the pair constraint, without using the parity proof.
    edges = [(x, y) for x, y, c in four_port(3, 1)]
    pos = [1, 4, 6, 7]
    used = [set() for _ in range(9)]
    P = {1, 2, 3}
    possible = set()

    def rec(i):
        if i == len(edges):
            possible.add(tuple(next(iter(P-used[u])) for u in pos))
            return
        x, y = edges[i]
        for c in P-used[x]-used[y]:
            used[x].add(c)
            used[y].add(c)
            rec(i+1)
            used[x].remove(c)
            used[y].remove(c)
    rec(0)
    assert possible == {(a, a, b, b) for a, b in product(P, repeat=2)}
    print("cubic four-port support", len(possible))


def base(k, m, s, hole, data):
    # Every entry is (u, v, list, colour at u, colour at v).
    L, p = lists(k), tuple(range(1, k+1))
    q = L[0, 0]
    for h in range(m):
        R = [(h, 'R', i) for i in range(k)]
        C = [(h, 'C', i) for i in range(k)]
        B = [(h, 'B', i) for i in range(9)]
        for e, ell in L.items():
            if e not in ((0, 0), (1, 1)):
                yield R[e[0]], C[e[1]], ell, *data[e]
        x, y = data[1, 1]
        assert x == y
        yield R[1], B[1], p, x, x
        yield C[1], B[4], p, x, x
        for u, v, c in four_port(k, x):
            yield B[u], B[v], p, c, c
        yield B[7], ((h+1) % m, 'B', 6), p, x, x
        a, b = data[0, 0]
        start = R[0]
        for j in range(s):
            end = C[0] if j == s-1 else (h, 'left', j)
            c, d = a if j <= hole else b, a if j < hole else b
            yield start, end, q, c, d
            if j < s-1:
                start = (h, 'right', j)
                for off in range(1, k):
                    t = q[(q.index(d)+off) % k]
                    yield end, start, q, t, t


def terminals(k, records, reverse):
    # T with two incoming labels. Diagonal identity copies and one switch.
    for no, (u, v, ell, x, y) in enumerate(records):
        b0, b1, a0, a1 = [(no, t) for t in 'bcad']
        yield u, b0, ell, x, False
        yield v, b1, ell, y, False
        out = [(x, y), (y, x)][reverse]
        routes = [0]*(k-2)+[1]
        if x != y:
            # If a0 misses x, a0 must receive y from b0.
            mode = int(reverse)
            routes.remove(mode)
            yield a0, (b0, b1)[mode], ell, out[1], False
            yield a1, (b1, b0)[mode], ell, out[0], False
        for c, flip in zip(sorted(set(ell)-{x, y}), routes, strict=True):
            yield a0, (b0, b1)[flip], ell, c, False
            yield a1, (b1, b0)[flip], ell, c, False
        yield a0, a1, ell, out, True

def lift3(edges):
    # Private Heawood graph minus the edge from 0 to 1, with two leads.
    for i, (u, v, ell, label, is_pair) in enumerate(edges):
        if is_pair:
            yield u, v, ell, label, True
            continue
        def left(j):
            return ('left', i, j)
        def right(j):
            return ('right', i, j)
        yield u, right(1), ell, label, False
        yield left(0), v, ell, label, False
        for j, d in product(range(7), (1, 2, 4)):
            if j == 0 and d == 1:
                continue
            c = ell[(ell.index(label)+(1, 2, 4).index(d)) % 3]
            yield left(j), right((j+d) % 7), ell, c, False


def verify_shape(k, m, s, edges, lifted):
    H, g = defaultdict(set), defaultdict(set)
    sets = defaultdict(set)
    A, B, endpoints = set(), set(), set()
    pairs = []
    for a, b, ell, col, is_pair in edges:
        assert a != b and len(set(ell)) == k
        sets[a].add(ell)
        sets[b].add(ell)
        if lifted:
            assert b not in g[a]
        g[a].add(b)
        g[b].add(a)
        A.add(a)
        if is_pair:
            assert a not in endpoints and b not in endpoints
            endpoints.update([a, b])
            A.add(b)
            pairs.append((a, b))
        else:
            H[a].add(b)
            H[b].add(a)
            B.add(b)
    assert not A & B
    W = {v for v, t in sets.items() if len(t) > 1}
    assert len(W) == (2*k-1)*m and not W & endpoints
    assert len(pairs) == m*(k*k+4*k+(s-1)*k)
    assert all(len(set().union(*t)) <= k+1 for t in sets.values())
    visited = set()
    stack = [next(iter(g))]
    while stack:
        u = stack.pop()
        if u not in visited:
            visited.add(u)
            stack.extend(H[u]-visited)
    assert visited == set(g)
    if not lifted:
        return
    assert all(len(t) == k for t in g.values())
    # Every radius-two ball has the size of a tree, with no extra edge.
    for v in g:
        ball = {v} | g[v] | set().union(*(g[u] for u in g[v]))
        assert len(ball) == 1+k*k
        assert sum(len(g[u] & ball) for u in ball) == 2*(len(ball)-1)
    groups = [(v,) for v in W] + pairs
    for group in groups:
        ball = set(group)
        for _ in range(6):
            ball |= set().union(*(g[u] for u in ball))
        assert ball & (W | endpoints) == set(group)
    print("lift |V|,|E|,|F|,|W|", len(g), len(edges), len(pairs), len(W),
          "H connected, girth >=6, distances >6")


def verify(k, m, s, h, double, lifted=False):
    counts = defaultdict(Counter)
    histogram = Counter()
    template = None
    for data, rev in plans(k, double):
        edges = list(terminals(k, base(k, m, s, h, data), rev))
        # Match parallel edges by occurrence within each ordered endpoint pair.
        edges.sort(key=lambda e: repr(e[:2]))
        if lifted:
            edges = list(lift3(edges))
        shape = [(u, v, ell, flag) for u, v, ell, _, flag in edges]
        if template is None:
            template = shape
            verify_shape(k, m, s, edges, lifted)
        assert template == shape
        at = defaultdict(set)
        D = 0
        for u, v, ell, c, flag in edges:
            if not flag:
                assert c in ell and c not in at[u] and c not in at[v]
                at[u].add(c)
                at[v].add(c)
        for u, v, ell, c, flag in edges:
            if flag:
                for x, a in zip((u, v), c):
                    assert a in ell and at[x] == set(ell)-{a}
                    counts[x][a] += 1
                    at[x].add(a)
                D += int(c[0] != c[1])
        assert all(len(C) == k for C in at.values())
        histogram[D] += 1
    assert histogram == {0: k*(double+1)-2, m: 2}
    assert all(len(C) == k and set(C.values()) == {1+double} for C in counts.values())
    if lifted:
        print("batch size, defect histogram", k*(double+1), dict(sorted(histogram.items())))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required. Remove the optimisation flag.')
    check_small()
    check_port3()
    for k in range(3, 21):
        for dbl in (False, True):
            check_plans(k, dbl)
    print("arrays k=3..20 OK")
    for k in range(3, 8):
        for dbl in (False, True):
            for s in (1, 3):
                for h in range(s):
                    verify(k, 3, s, h, dbl)
    print("40 unlifted assemblies k=3..7, m=3, s=1,3, all cut positions OK")
    for dbl in (False, True):
        verify(3, 3, 3, 1, dbl, True)
