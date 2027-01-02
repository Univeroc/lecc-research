"""Four contacts: finite reduction and direct search. Python 3.11+, networkx, nauty geng.
Use without -O. Run with --fast to verify the exact reduction and gadgets alone.
"""

import sys
from collections import Counter, deque
import networkx as nx
import subprocess
from itertools import combinations, product, permutations
from functools import lru_cache


def canon(t):
    d = {}
    return tuple(d.setdefault(v, len(d)) for v in t)


states = sorted({canon(z) for z in product(range(3), repeat=4)})
ix = {u: i for i, u in enumerate(states)}


def nm(m):
    return ",".join("".join(map(str, z)) for i, z in enumerate(states) if m >> i & 1)


def parts(ls):
    if not ls:
        yield ()
        return
    for p in parts(ls[1:]):
        yield ((ls[0],),) + p
    for i in range(1, len(ls)):
        for p in parts(ls[1:i] + ls[i + 1 :]):
            yield ((ls[0], ls[i]),) + p


def gen(s, a, b):
    for p in parts([i for i, c in enumerate(s) if c in (a, b)]):
        m = 0
        for w in product([0, 1], repeat=len(p)):
            t = list(s)
            for e, on in zip(p, w):
                for i in e:
                    if on:
                        t[i] = a + b - t[i]
            m |= 1 << ix[canon(t)]
        yield m


def minimal(X):
    A = []
    for m in sorted(set(X), key=lambda m: (m.bit_count(), m)):
        if all(z & m != z for z in A):
            A.append(m)
    return A


req = [[minimal(gen(s, a, b)) for a, b in combinations(range(3), 2)] for s in states]


def good(m):
    return all(
        any(q & m == q for q in options)
        for i in range(len(states))
        if m >> i & 1
        for options in req[i]
    )


perms = list(permutations(range(4)))
trans = [[ix[canon(tuple(s[i] for i in p))] for s in states] for p in perms]


def move(m, t):
    return sum(1 << t[i] for i in range(14) if m >> i & 1)


def sig(n, E, ps):
    X = [0] * n

    def dfs(i, top):
        if i == len(E):
            return 1 << ix[canon([X[j] for j in ps])]
        u, v = E[i]
        r = 0
        for j in range(min(3, top + 1)):
            c = 1 << j
            if (X[u] | X[v]) & c:
                continue
            X[u] |= c
            X[v] |= c
            r |= dfs(i + 1, max(top, j + 1))
            X[u] ^= c
            X[v] ^= c
        return r

    return dfs(0, 0)


Gad = {
    9: (
        8,
        (0, 3, 1, 2),
        [
            (0, 4),
            (0, 5),
            (1, 4),
            (1, 7),
            (2, 5),
            (2, 6),
            (3, 6),
            (3, 7),
            (4, 6),
            (5, 7),
        ],
    ),
    22: (
        11,
        (1, 6, 4, 7),
        [
            (0, 4),
            (0, 7),
            (1, 5),
            (1, 8),
            (2, 6),
            (2, 8),
            (2, 10),
            (3, 7),
            (3, 8),
            (3, 9),
            (4, 10),
            (5, 9),
            (5, 10),
            (6, 9),
        ],
    ),
    72: (
        14,
        (4, 8, 9, 5),
        [
            (0, 6),
            (0, 10),
            (0, 12),
            (1, 7),
            (1, 10),
            (1, 11),
            (2, 8),
            (2, 9),
            (2, 13),
            (3, 8),
            (3, 9),
            (3, 13),
            (4, 10),
            (4, 13),
            (5, 11),
            (5, 12),
            (6, 11),
            (7, 12),
        ],
    ),
    180: (
        11,
        (5, 3, 4, 6),
        [
            (0, 5),
            (0, 8),
            (0, 9),
            (1, 6),
            (1, 7),
            (1, 10),
            (2, 6),
            (2, 7),
            (2, 10),
            (3, 8),
            (3, 9),
            (4, 8),
            (4, 9),
            (5, 10),
        ],
    ),
    2192: (
        13,
        (0, 3, 4, 5),
        [
            (0, 6),
            (0, 10),
            (1, 7),
            (1, 10),
            (1, 12),
            (2, 8),
            (2, 9),
            (2, 12),
            (3, 8),
            (3, 9),
            (4, 8),
            (4, 9),
            (5, 10),
            (5, 11),
            (6, 11),
            (6, 12),
            (7, 11),
        ],
    ),
    3632: (
        13,
        (6, 7, 5, 8),
        [
            (0, 6),
            (0, 7),
            (1, 7),
            (1, 9),
            (1, 10),
            (2, 8),
            (2, 11),
            (2, 12),
            (3, 8),
            (3, 11),
            (3, 12),
            (4, 9),
            (4, 10),
            (4, 12),
            (5, 9),
            (5, 10),
            (6, 11),
        ],
    ),
}
Gad[7296] = (11, (3, 4, 6, 7), Gad[180][2])

cost = {9: 14, 22: 11, 72: 14, 180: 11, 2192: 13, 3632: 13, 7296: 11}
cover = sorted({(cost[m], move(m, t)) for m in cost for t in trans})


@lru_cache(None)
def left(n, m):
    y = 0
    for c, w in cover:
        if c < n and w & m == w:
            y |= w
    return m & ~y


def check():
    assert __debug__ and len(states) == 14
    for m, (n, ps, E) in Gad.items():
        g = nx.Graph(E)
        assert len(g) == n and len(E) == g.number_of_edges() and nx.is_connected(g)
        assert all(0 <= u < v < n for u, v in E) and not any(nx.triangles(g).values())
        assert len(set(ps)) == 4 and all(g.degree[v] == 2 for v in ps)
        assert g.subgraph(ps).number_of_edges() == 0 and all(
            g.degree[v] in [2, 3] for v in g
        )
        assert m == 9 or any(g.degree[v] == 2 and v not in ps for v in g)
        assert sig(n, E, ps) == m
        print("gadget", m, n, nm(m))
    # Alternative realisation of 9 by two disconnected two-terminal gadgets.
    for e, a, b in [
        (Gad[9][2], 0, 3),
        ([(u, v) for u in range(3) for v in range(3, 6) if (u, v) != (0, 3)], 0, 3),
    ]:
        assert sig(1 + max(max(x) for x in e), e, (a, b, a, b)) == 1
    assert sig(5, [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)], (1, 2, 0, 3)) == 3632
    assert (
        sig(5, [(u, v) for u in range(2) for v in range(2, 5)], (2, 3, 4, 4))
        == 1 << ix[(0, 1, 2, 2)]
    )
    assert sum(1 << i for i, y in enumerate(states) if len(set(y[:3])) == 3) == 14336
    ok = [m for m in range(1, 1 << 14) if good(m)]
    assert len(ok) == 3767 and all(left(15, m) == 0 for m in ok)
    print("closure", len(ok), "covered")
    print("state index", states)
    # Certificates for a second implementation. Bit i is present if word i occurs.
    if "--export" in sys.argv:
        for c, r in cover:
            print("table", c, r)


def masks(g, T, Z):
    for s in product(range(4), repeat=4):
        if [a for a in s if a != 3] != list(canon([a for a in s if a != 3])):
            continue
        if any(
            g.has_edge(T[i], T[j]) and (s[i] == 3 or s[i] != s[j])
            for i, j in combinations(range(4), 2)
        ):
            continue
        if any(
            Z >> i & 1
            and any(
                all(u == 3 or p[z] == u for u, z in zip(s, y))
                for p in permutations(range(3))
            )
            for i, y in enumerate(states)
        ):
            continue
        yield s


from collections import deque


def closed(g, T, S, z):
    E = list(g.edges())
    n = len(g)
    m = len(E)
    A = [set() for _ in range(n)]
    for j, (a, b) in enumerate(E):
        A[a].add(j)
        A[b].add(j)
    C = [0] * n
    for i, c in zip(T, S):
        if c != 3:
            C[i] = 1 << c
    holes = [i for i, e in enumerate(E) if z in e]
    h = holes[0]
    R = [0] * m

    def run(i):
        if i == m:
            yield tuple(R)
            return
        if i == h:
            yield from run(i + 1)
            return
        a, b = E[i]
        for c in [1, 2, 4]:
            if (C[a] | C[b]) & c:
                continue
            R[i] = c
            C[a] |= c
            C[b] |= c
            yield from run(i + 1)
            C[a] ^= c
            C[b] ^= c

    seen = set()
    U = C[:]

    def ok(r):
        good = True
        q = deque([r])
        seen.add(r)
        B = set()
        while q:
            w = q.popleft()
            i = w.index(0)
            B.add(i)
            a, b = E[i]
            F = U[a] | U[b]
            K = U[a] & U[b]
            for j in A[a] | A[b]:
                K |= F & w[j]
                F |= w[j]
            if F != 7 or (U[a] | U[b]) & ~K:
                good = False
            for j in A[a] | A[b]:
                if w[j] and not K & w[j]:
                    r = list(w)
                    r[i] = w[j]
                    r[j] = 0
                    r = tuple(r)
                    if r not in seen:
                        q.append(r)
                        seen.add(r)
        return good and len(B) == m

    for r in run(0):
        if r not in seen and ok(r):
            return True
    return False


def verify_short(n, m, s):
    # Last cases with all four external edges leading out of H.
    # '3' is unconstrained. Never infer equality between two outside colours.
    if m == 14336:
        assert s in [(0, 0, 0, 0), (0, 0, 0, 3)] and n == 11
        return  # K2,3 on the first three positions
    assert s == (0, 0, 0, 0) and (n, m) in [(11, 7842), (13, 15394)]
    y = 0
    for code in [3632] if n == 11 else [180, 3632]:
        for z in trans:
            r = move(code, z)
            if r & m == r:
                y |= r
    assert y == m


def scan(n, d):
    e = (3 * n - d) // 2
    data = subprocess.check_output(["geng", "-qct", "-d2", "-D3", str(n), f"{e}:{e}"])
    cnt = Counter()
    for line in data.splitlines():
        g = nx.from_graph6_bytes(line.strip())
        E = list(g.edges())
        Z = [v for v in g if g.degree[v] == 2]
        assert len(g) == n and len(E) == e and len(Z) == d
        W = [v for v in Z if any(w in Z for w in g[v])]
        if len(W) > 4:
            continue
        for qq in combinations(sorted(set(Z) - set(W)), 4 - len(W)):
            t = W + list(qq)
            cnt["placed"] += 1
            m = sig(n, E, t)
            if not m:
                continue
            cnt["ordinary"] += 1
            if not left(n, m):
                continue
            cnt["left"] += 1
            p = next(v for v in Z if v not in t)
            for s in masks(g, t, m):
                cnt["boundaries"] += 1
                if closed(g, t, s, p):
                    cnt["closed"] += 1
                    print("hit", n, d, line.decode(), t, m, s, flush=True)
                    verify_short(n, m, s)
    print(n, d, dict(cnt), flush=True)
    return cnt


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
    if "--fast" not in sys.argv:
        totals = Counter()
        for n in range(9, 15):
            for d in range(5, n - 3):
                if (n - d) % 2 == 0:
                    totals.update(scan(n, d))
        print("total", dict(totals))
