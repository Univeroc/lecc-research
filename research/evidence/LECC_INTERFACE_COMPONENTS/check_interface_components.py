"""Self-check for LECC_INTERFACE_COMPONENTS.md. Python 3.10+, no packages."""
from collections import defaultdict
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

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
    assert all(len({solution[e] for e in es}) == len(es) == 3
               for es in adj.values())


def stats(G):
    normal(G)
    adj = incidence(G)
    assert len(traverse(G, adj, next(iter(G)), lambda e: True)) == len(G)
    blocks, unseen = {}, set(G)
    while unseen:
        start = next(iter(unseen))
        i = G[start][2]
        part = traverse(G, adj, start, lambda e: G[e][2] == i)
        assert i not in blocks
        blocks[i] = part
        unseen -= part
    W = [set(G[e][2] for e in es) for es in adj.values()]
    W = [w for w in W if len(w) > 1]
    contacts = sum(map(len, W))
    return (len(adj), len(G), len(blocks), contacts - len(W),
            contacts - len(W) - len(blocks) + 1)


def build(m, twist=False):
    G, pairs = {}, {i: [] for i in I}

    def add(e, a, b, i, r):
        assert e not in G
        G[e] = (a, b, i, r)

    n = 2*m
    edges = [(a, (a+1) % n, 1+a % 2) for a in range(n)]
    edges += [(a, a+m, 3) for a in range(m)]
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
                add(("ring", i, j), V[j], V[(j+1) % size], i, p[i] if j%2 == 0 else i)
        for t in range(2):
            add(("z", i, t), V[t], ("z", t), i, q[i])
        for j, pair in enumerate(pairs[i]):
            for t, x in enumerate(pair):
                if twist and x == near[i][0]:
                    x = near[q[i]][0]
                add(("spoke", i, j, t), V[2+2*j+t], x, i, q[i])
        if i == 1:
            add(("extra", 0), V[-2], "c", 1, 2)
            add(("extra", 1), V[-1], "d", 1, 2)
    assert len({frozenset(data[:2]) for data in G.values()}) == len(G)
    assert stats(G) == (14*m+12, 21*m+18, 4, 6*m+6, 6*m+3)
    normal(G, {e: (4 if i == r else r) for e, (_, _, i, r) in G.items()})
    return G, pairs


def check_old(G):
    adj = incidence(G)
    assert all(sum(i in {G[e][2] for e in es} and len({G[e][2] for e in es}) > 1
                   for es in adj.values()) > 3 for i in S)
    for i, j in combinations(S, 2):
        # A simple path suffices to join the two monochromatic blocks in H_ij.
        if j == 4:
            h = next(h for h in I if h != i)
            spoke = ("spoke", h, 0, 0)
            v = G[spoke][1]
            arm = next(e for e in adj[v] if e[0] == "arm")
            path = [arm, spoke, ("ring", h, 1), ("z", h, 1), ("z", i, 1)]
        else:
            h, = set(I) - {i, j}
            mid = ("mid", h, 0)
            u, v = (x[2] for x in G[mid][:2])
            def spoke_at(t, a):
                return next(e for e in adj[("a", t, a)] if e[0] == "spoke")
            path = [spoke_at(i, u), ("arm", i, u), ("arm", h, u), mid,
                    ("arm", h, v), ("arm", j, v), spoke_at(j, v)]
        assert {G[path[0]][2], G[path[-1]][2]} == {i, j}
        assert all(G[e][2] not in (i, j) for e in path[1:-1])
        endpoints = [set(G[e][:2]) for e in path]
        assert len(path) % 2 == 1 and len(set.union(*endpoints)) == len(path)+1
        assert all(len(a & b) == 1 for a, b in zip(endpoints, endpoints[1:]))
        assert all(not (a & b) for t, a in enumerate(endpoints) for b in endpoints[t+2:])


def components(G, i, perm):
    # Full degree in this family. External edges become separate temporary leaves.
    adj = incidence(G)
    B = {e: d for e, d in G.items() if d[2] == i}
    terminals, initial = {}, []
    for v in list(incidence(B)):
        F = [e for e in adj[v] if G[e][2] != i]
        if not F:
            continue
        R = {G[e][3] for e in F}
        U = S[i].intersection(set.union(*(set(S[G[e][2]]) for e in F)))
        terminals[v] = R
        for e in F:
            B["leaf", v, e] = (v, ("aux", v, e), i, G[e][3])
        initial.append((v, R | {r for r in I if perm[r] in U}, ("leaf", v, F[0])))
    ba = incidence(B)
    parts = []
    for v, C, seed in initial:
        group = {v}
        while True:
            Q = traverse(B, ba, seed, lambda e: B[e][3] in C)
            t = next((t for t, (_, _, E) in enumerate(parts) if E & Q), None)
            if t is None:
                parts.append((group, C, Q))
                break
            old, rows, _ = parts.pop(t)
            group |= old
            C |= rows
    for group, C, Q in parts:
        rows = [terminals[v] for v in group]
        if sum(map(len, rows)) != len(set.union(*rows)):
            if len(rows) != 2 or rows[0] != rows[1]:
                return None
    return parts


def reduce_centre(G, pairs):
    parts = components(G, 4, {r: r for r in I})
    assert parts is not None
    assert {frozenset(g) for g, _, _ in parts} == {
        frozenset(pair) for i in I for pair in pairs[i]}
    H = {e: d for e, d in G.items() if d[2] != 4}
    for i in I:
        for j, (a, b) in enumerate(pairs[i]):
            for r in (i, p[i]):
                H["bundle", i, j, r] = (a, b, i, r)
    m = len(pairs[1])
    assert stats(H) == (14*m+12-2*m, 18*m+18, 3, 6, 4)
    return H

def smaller_solution(H, row, seed):
    # Set one entire row to 4. Walk the residual even cycles using two-lists.
    rng = Random(seed)
    z = {e: 4 for e, d in H.items() if d[3] == row}
    pool = {e: d for e, d in H.items() if e not in z}
    adj = incidence(pool)
    assert all(len(es) == 2 for es in adj.values())
    lists = {e: S[d[2]] - {4} for e, d in pool.items()}
    seen = set()
    for e in pool:
        if e in seen:
            continue
        order, v, f = [], pool[e][0], e
        while f not in seen:
            seen.add(f)
            order.append(f)
            x, y = pool[f][:2]
            v = y if v == x else x
            g, h = adj[v]
            f = g if h == f else h
        assert f == e and len(order) % 2 == 0
        cut = next((t for t, f in enumerate(order) if lists[f] != lists[order[t-1]]), 0)
        order = order[cut:] + order[:cut]
        for t, f in enumerate(order):
            choices = (lists[f] - {z[order[t-1]]} if t else
                       (lists[f] - lists[order[-1]] or lists[f]))
            z[f] = rng.choice(sorted(choices))
    if row == 1:
        for j in (0, 1):
            for t in (0, 1):
                z["spoke", 1, j, t] = 2+j
            z["bundle", 1, j, 3] = 3-j
            z["ring", 1, 2+2*j] = 3-j
    normal(H, z)
    return z


def restore(G, pairs, z):
    result = {e: z[e] for e in G if e in z}
    for e, (_, _, _, r) in G.items():
        if e[0] == "arm":
            result[e] = r
    for i in I:
        for j in range(len(pairs[i])):
            x, y = (z["spoke", i, j, t] for t in (0, 1))
            assert x == y
            result["mid", i, j] = q[i] if x == p[i] else p[i]
    normal(G, result)
    assert all(result[e] == z[e] for e in G if e in z)


def no_partner(G):
    # In the twisted graph, ignore all row restrictions. Contract only the interior.
    B = {e: d for e, d in G.items() if d[2] == 4}
    adj, ba = incidence(G), incidence(B)
    label = {v: next(G[e][2] for e in adj[v] if e not in B)
             for v in ba if len(ba[v]) == 2}
    for i in I:
        start = ("a", i, 0)
        seen, stack, ends = {start}, [start], set()
        while stack:
            v = stack.pop()
            for e in ba[v]:
                a, b = B[e][:2]
                w = a if b == v else b
                if w not in seen:
                    seen.add(w)
                    if w in label:
                        ends.add(w)
                    else:
                        stack.append(w)
        assert ends and all(label[w] != label[start] for w in ends)


def local_bundles():
    # Exhaust all non-S outside lists over five names, k=3, one or two edges per end.
    # Enumerate only proper tuple colors. Check every disjoint bundle color set at once.
    P = {1, 2, 3}
    choices = [set(t) for t in combinations(range(1, 6), 3) if set(t) != P]
    counts = []
    for s in (1, 2):
        n = passed = 0
        for ts in product(choices, repeat=2*s):
            U = P & set.union(*ts)
            X = next((T for T in ts if U <= T), None)
            if X is None:
                X = U | set(sorted(ts[0] - U)[:3-len(U)])
                delta = sum(len(T & X) - len(T & P) for T in ts)
                assert delta >= int(U != P)
            assert len(X) == 3 and U <= X
            for vals in product(*ts):
                if len(set(vals[:s])) != s or len(set(vals[s:])) != s:
                    continue
                n += 1
                if len(X - set(vals)) < 3-s:
                    continue
                passed += 1
                assert len(P & set(vals)) <= s
                assert any(not (set(a) & set(vals)) for a in combinations(P, 3-s))
        counts.append((s, n, passed))
    print("bundle (outside degree, proper tuples, extendible tuples)", counts)


def triangles():
    # All nonempty proper internal row sets, k=4. Use X=0123 and
    # one outside-X true color 4 in S, or two etc., varying S cap X.
    K = frozenset(range(4))
    sets = [frozenset(t) for n in (1, 2, 3) for t in combinations(K, n)]
    checks = maps = 0
    for A, B in product(sets, repeat=2):
        edges = {r: ("vw" if r in A & B else "vt" if r in A else "wt")
                 for r in A | B}
        assert {r for r, ends in edges.items() if "v" in ends} == A
        assert {r for r, ends in edges.items() if "w" in ends} == B
        assert all(set(a) & set(b) for a, b in combinations(edges.values(), 2))
        for h in permutations(K):
            maps += 1
            # All potential X-colors on original outside edges are in the
            # complements below. Check the maximal demand for each S cap X.
            Av = K - {h[r] for r in A}
            Bw = K - {h[r] for r in B}
            for common in sets + [K, frozenset()]:
                Yv, Yw = Av & common, Bw & common
                # Use true names 0..3 in X and names 4..7 in S outside X.
                # pi maps ordinary rows in increasing order to sorted S.
                pi = sorted(common | set(range(4, 8-len(common))))
                C = (K-A) | (K-B) | {pi.index(y) for y in Yv | Yw}
                cmd = {h.index(y): pi.index(y) for y in Yv | Yw}
                assert set(cmd) <= C and set(cmd.values()) <= C
                cmd.update(zip(sorted(C-set(cmd)), sorted(C-set(cmd.values()))))
                assert set(cmd.values()) == C and len(cmd) == len(C)
                assert {pi[cmd.get(r, r)] for r in A}.isdisjoint(Yv)
                assert {pi[cmd.get(r, r)] for r in B}.isdisjoint(Yw)
                checks += 1
    print("triangles (row-set pairs, completed maps, checks)", len(sets)**2, maps, checks)


def main():
    local_bundles()
    triangles()
    for m in (2, 3, 5, 12, 30):
        G, pairs = build(m)
        check_old(G)
        H = reduce_centre(G, pairs)
        for row in I:
            for seed in range(8):
                restore(G, pairs, smaller_solution(H, row, seed))
        T, _ = build(m, True)
        no_partner(T)
        for i in S:
            for colors in permutations(sorted(S[i])):
                assert components(T, i, dict(zip(I, colors))) is None
        print("m =", m, "  (V,E,b,J*,beta)", stats(G), "->", stats(H),
              "  24 lift runs, twisted example OK")
    print("PASS")


if __name__ == "__main__":
    main()
