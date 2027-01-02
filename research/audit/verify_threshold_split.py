"""Exact checks for LECC_THRESHOLD_SPLIT and LECC_THRESHOLD_ROUND.

Run from an environment with z3-solver. No numerical tolerances are used.
Vertex labels and the identities of parallel edges are separate.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
import z3


def orders(graph, rows, k):
    """Pair ordinary rows and orient each path or even cycle consistently."""
    stars = {}
    for i, (u, v) in enumerate(graph):
        assert u != v and 0 <= rows[i] < k
        for x in (u, v):
            stars.setdefault(x, {})
            assert rows[i] not in stars[x]
            stars[x][rows[i]] = i
    order = {v: {} for v in stars}
    for lo in range(k // 2):
        hi = k - 1 - lo
        adj = {v: {s[r] for r in (lo, hi) if r in s} for v, s in stars.items()}
        for deg in (1, 2):
            for start in stars:
                if len(adj[start]) != deg:
                    continue
                v = start
                while adj[v]:
                    i = min(adj[v])
                    u = sum(graph[i]) - v
                    order[v][lo] = i
                    order[u][hi] = i
                    adj[v].remove(i)
                    adj[u].remove(i)
                    v = u
    if k % 2:
        for v, s in stars.items():
            if k // 2 in s:
                order[v][k // 2] = s[k // 2]
    pref = {v: tuple(s[i] for i in sorted(s)) for v, s in order.items()}
    for v in stars:
        assert sorted(pref[v]) == sorted(stars[v].values())
    for i, (u, v) in enumerate(graph):
        assert pref[u].index(i) + pref[v].index(i) < k
    return pref


def prefixes(pref, X):
    b = {}
    for v, edges in pref.items():
        d = 0
        for e in edges:
            b[v, e] = d
            d += X[e]
        b[v, None] = d
    return b


def solution(graph, pref, a, X):
    p = prefixes(pref, X)
    return all(X[i] == min(1, max(0, a[i] - p[u, i] - p[v, i]))
               for i, (u, v) in enumerate(graph))


def double_cover(graph, pref, a):
    def reply(z):
        p, choice = {}, {}
        for v, edges in pref.items():
            d = 0
            for e in edges:
                u = sum(graph[e]) - v
                p[v, e] = d
                choice[v, e] = int(d + z[u, e] < a[e])
                d += choice[v, e]
            p[v, None] = d
        return p, choice

    low = {(v, e): 0 for v in pref for e in (*pref[v], None)}
    while True:
        high, plus = reply(low)
        nxt, minus = reply(high)
        assert all(low[t] <= nxt[t] <= high[t] for t in low)
        if low == nxt:
            break
        low = nxt
    assert all(low[v, None] == high[v, None] for v in pref)
    X = []
    for e, (u, v) in enumerate(graph):
        assert plus[u, e] == minus[v, e] and minus[u, e] == plus[v, e]
        du, dv = (high[t, e] - low[t, e] for t in (u, v))
        assert not (plus[u, e] > minus[u, e]) or dv == du + 1
        assert not (plus[v, e] > minus[v, e]) or du == dv + 1
        X.append(Q(plus[u, e] + minus[u, e], 2))
    assert solution(graph, pref, a, X)
    p = prefixes(pref, X)
    assert all(2 * p[t] == low[t] + high[t] for t in p)
    return X


def exact(graph, pref, a):
    """Return a Boolean assignment or a forced strictly half-integral prefix."""
    X = double_cover(graph, pref, a)
    p0 = prefixes(pref, X)
    if all(x.denominator == 1 for x in X):
        return tuple(map(int, X)), None
    y = [z3.Real(f"x{i}") for i in range(len(X))]
    p = prefixes(pref, y)
    S = z3.SolverFor("QF_LRA")
    for v in pref:
        S.add(p[v, None] == int(p0[v, None]))
    for i, (u, v) in enumerate(graph):
        S.add(0 <= y[i], y[i] <= 1)
        g0 = X[i] + p0[u, i] + p0[v, i] - a[i]
        g = y[i] + p[u, i] + p[v, i] - a[i]
        if g0:
            assert X[i] in (0, 1)
            S.add(y[i] == int(X[i]))
        S.add(g >= 0 if X[i] == 0 else g <= 0 if X[i] == 1 else g == 0)
    assert S.check() == z3.sat
    z = X
    for t in p:
        if prefixes(pref, z)[t].denominator != 2:
            continue
        assert not isinstance(p[t], int)
        S.push()
        S.add(p[t] != z3.Q(p0[t].numerator, p0[t].denominator))
        status = S.check()
        if status == z3.unsat:
            return None, (t, p0[t])
        assert status == z3.sat
        model = S.model()
        w = [model.eval(x, model_completion=True).as_fraction() for x in y]
        S.pop()
        assert solution(graph, pref, a, w)
        # Preserve every already resolved coordinate while moving this one.
        pz, pw = prefixes(pref, z), prefixes(pref, w)
        assert pz[t] != pw[t]
        keep = {j for j in pz if pz[j].denominator != 2}
        m = 2
        while True:
            z1 = [(x * (m - 1) + r) / m for x, r in zip(z, w)]
            p1 = prefixes(pref, z1)
            if all(p1[j].denominator != 2 for j in keep | {t}):
                z = z1
                break
            m *= 2
        assert solution(graph, pref, a, z)
    q = prefixes(pref, z)
    assert all(t.denominator != 2 for t in q.values())
    def rnd(t):
        return (t + Q(1, 2)) // 1
    out = []
    for e, (u, v) in enumerate(graph):
        d = rnd(q[u, e] + z[e]) - rnd(q[u, e])
        assert d == rnd(q[v, e] + z[e]) - rnd(q[v, e])
        assert d in (0, 1)
        out.append(d)
    assert solution(graph, pref, a, out)
    return tuple(out), None


def check(graph, pref, a):
    res, bad = exact(graph, pref, a)
    sols = [y for y in product((0, 1), repeat=len(graph)) if solution(graph, pref, a, y)]
    assert (res is None) == (not sols)
    assert not sols or res in sols
    if sols:
        q = prefixes(pref, sols[0])
        assert all(prefixes(pref, y)[v, None] == q[v, None] for y in sols for v in pref)
    return res, bad, sols


def family(k):
    G, rows, lists = [], [], []
    T = [set(range(i * k, (i + 1) * k)) for i in range(3)]
    def add(u, v, i, L):
        assert len(L) == k
        G.append((u, v))
        rows.append(i)
        lists.append(L)
    for t in range(6 * k):
        c = t // 2
        i = c // k
        base = 3 * t
        add(base+1, base+2, 0, T[i])
        for j in (1, 2):
            U = T[(i+j) % 3]
            add(base, base + 3 - j, j, (U - {min(U)}) | {c})
    for j in range(3):
        for t in range(j % 2, 6*k, 2):
            for r in (j, *range(3, k)):
                add(3*t+j, 3*((t+1) % (6*k))+j, r, T[0])
    pref = orders(G, rows, k)
    def bipartition(edges):
        adj = {}
        for e in edges:
            u, v = G[e]
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        side = {}
        for u in adj:
            if u in side:
                continue
            side[u] = 0
            queue = [u]
            for v in queue:
                for w in adj[v]:
                    if w not in side:
                        side[w] = 1 - side[v]
                        queue.append(w)
                    elif side[w] == side[v]:
                        return None
        return side
    for c in range(3*k):
        assert bipartition(e for e, L in enumerate(lists) if c in L) is None
    output = {}
    def split(groups, F):
        if not F:
            return
        if len(groups) == 1:
            colors = sorted(groups[0])
            if len(colors) == 1:
                for e in F:
                    output[e] = colors[0]
                return
            j = len(colors) // 2
            groups = [set(colors[:j]), set(colors[j:])]
        A, B = groups[0], set.union(*groups[1:])
        both = {e for e,L in enumerate(lists) if L & A and L & B}
        side = bipartition(both)
        assert side is not None
        left = {e for e in F if not lists[e] & B}
        H = F & both
        pr = {v: [e for e in row if e in H] for v,row in pref.items()}
        fixed = prefixes(pref, [int(e in left) for e in range(len(G))])
        a = [max(0, len(lists[e] & A)-fixed[u,e]-fixed[v,e]) for e,(u,v) in enumerate(G)]
        def reply(bit, q):
            p = {}
            for v,row in pr.items():
                if side.get(v) != bit:
                    continue
                d = 0
                for e in row:
                    p[e] = d
                    d += int(d + q[e] < a[e])
            return p
        p = dict.fromkeys(H, 0)
        while True:
            q = reply(1, p)
            nxt = reply(0, q)
            if nxt == p:
                break
            p = nxt
        left |= {e for e in H if p[e] + q[e] < a[e]}
        for F1, S in ((left, A), (F-left, B)):
            cnt = prefixes(pref, [int(e in F1) for e in range(len(G))])
            for e in F1:
                u,v = G[e]
                assert cnt[u,e] + cnt[v,e] < len(lists[e] & S)
        split([A], left)
        split(groups[1:], F-left)
    split(T, set(range(len(G))))
    assert all(output[e] in L for e,L in enumerate(lists))
    for row in pref.values():
        assert len({output[e] for e in row}) == len(row) == k
    return len(G)


if __name__ == "__main__":
    K = [(0, 3), (1, 2), (1, 3), (0, 2), (2, 3), (0, 1)]
    KP = {0: (0, 5, 3), 3: (2, 4, 0), 1: (1, 5, 2), 2: (3, 4, 1)}
    M = [(0, 1), (2, 3), (0, 1), (2, 3), (0, 2), (1, 3)]
    T = [(1,5), (0,4), (2,3), (1,3), (0,5), (2,4), (0,2), (3,5), (1,4)]
    TP = {1:(0,8,3), 5:(4,7,0), 0:(1,6,4), 4:(5,8,1), 2:(2,6,5), 3:(3,7,2)}
    for graph, pref, a in [(K, KP, [1]*6), (T, TP, [2,1,1,2,1,1,1,2,1])]:
        print("2x", [int(2*x) for x in double_cover(graph, pref, a)], check(graph, pref, a))
    for G, pref, sizes in ((K, KP, range(4)), (M, orders(M, [0,0,2,2,1,1], 3), range(4)),
                            (T, TP, [1,2])):
        bad = joint = 0
        for a in product(sizes, repeat=len(G)):
            Y, obstacle, sols = check(G, pref, a)
            joint += 1
            bad += int(Y is None)
        print(G, joint, bad, flush=True)
    rng = Random(457)
    for n in range(200):
        m = rng.randint(1, 9)
        G = [tuple(rng.sample(range(5), 2)) for _ in range(m)]
        P = {v: [e for e in range(m) if v in G[e]] for v in range(5)}
        for row in P.values():
            rng.shuffle(row)
        a = [rng.randrange(P[u].index(i) + P[v].index(i) + 2) for i,(u,v) in enumerate(G)]
        check(G, P, a)
    print("Random orders: 200. Family edge counts:", [family(k) for k in range(3,11)])
