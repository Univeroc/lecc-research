"""Self-check for LECC_STAR_RELAY.md. Use Python 3.10+ with assertions enabled."""
from itertools import combinations, permutations, product
from collections import defaultdict

def triangles():
    P, O = {0, 1, 2}, set(range(3, 8))
    n = 0
    for triple in combinations(P | O, 3):
        S = set(triple)
        for y, z in product({1} | O, {2} | O):
            for b in ({0} if 0 in S else S - P):
                x = y if y == z and y in S else b
                assert x == 0 or x in O
                assert any(i != y and j != z and P - {i, j, y, z}
                           for i, j in permutations(S - {x}))
                n += 1
    return n

def blocks():
    # All partial injections (k<=5) with no fixed point on spoke rows.
    # Unmapped spokes have no input. A mapped port is its row or an outside colour.
    n = 0
    for k in (3, 4, 5):
        P = set(range(k))
        I = set(range(1, k))
        for g in product(range(k), repeat=k-1):
            G = {a:b for a,b in enumerate(g, 1) if b}
            if any(a == b for a,b in G.items()) or len(set(G.values())) != len(G):
                continue
            for bits in product((0,1), repeat=k):
                S = {a for a in P if bits[a]}
                O = set(range(k, 2*k-len(S)))
                S |= O
                R = I - S
                if not R:
                    continue
                # A relevant outside colour, or an irrelevant other colour.
                choices = [({b, -1} | O) if b else {None} for b in g]
                cyc = set()
                for i in R:
                    a = i
                    path = set()
                    while a in G and a not in path:
                        path.add(a)
                        a = G[a]
                    if a != i:
                        break
                    cyc |= path
                full = R <= cyc
                for data in product(*choices):
                    seen = {a:y for a,y in enumerate(data,1)}
                    W = {seen[a] for a in cyc}
                    forced = full and len(W) == 1 and W <= O
                    outputs = W if forced else {0} if 0 in S else O
                    # Directly check distinct representatives from the remaining
                    # colour choices, after the one allowed internal transposition.
                    def fits(x):
                        switch = forced and 0 in S
                        i = min(R)
                        if switch and (i not in G.values() or
                                       any(seen[a] == i for a in G)):
                            return False
                        def rename(c):
                            return i if switch and c == 0 else 0 if switch and c == i else c
                        possible = {0}
                        for a in range(1,k):
                            fixed = {rename(c) for c in P - {a,G.get(a, -1)}}
                            if seen[a] in fixed:
                                return False
                            Q = S - {x,seen[a]} - fixed
                            possible = {m | (1 << c) for m in possible for c in Q if not m & (1 << c)}
                            if not possible:
                                return False
                        return True
                    assert all(fits(x) for x in outputs), (k, g, S, data, outputs)
                    n += 1
    return n


def cycles():
    # -1 denotes an output in its ordinary row. x >= 0 is an outside colour.
    p, E = -1, (3, 4, 5)
    # A type is a nonempty allowable set of defaults and a possible trigger.
    # If the ordinary row is present, the only default is p.
    families = [(p,)] + [pair for pair in combinations(E, 2)]
    gates = [(D, w) for D in families for w in (None, *E)
             if w is None or D == (p,) or w in D]
    def allowed(t, u):
        D, w = t
        return (w,) if u == w else D
    n = 0
    for size in range(2, 6):
        for seq in product(gates, repeat=size):
            # Choose the constant output of a gate if possible.
            values = []
            for t in seq:
                common = set.intersection(*(set(allowed(t, x)) for x in (p, *E)))
                values.append(min(common) if common else None)
            if all(x is None for x in values):
                values = [p]*size
            else:
                j = next(i for i,x in enumerate(values) if x is not None)
                for h in range(1,size):
                    i = (j+h)%size
                    values[i] = allowed(seq[i], values[i-1])[0]
            assert all(values[i] in allowed(t, values[i-1]) for i,t in enumerate(seq))
            n += 1
    return n

def example():
    # Make a triangular prism by expanding vertex 3 of K4.
    P = {0, 1, 2}
    def expand(edges, marked):
        new = [((v, r) if v in marked else v, (w, r) if w in marked else w, r)
               for v, w, r in edges]
        for v in marked:
            for r in P:
                i, j = sorted(P - {r})
                new.append(((v, i), (v, j), r))
        return new
    seed = [(i, j, (i ^ j) - 1) for i, j in combinations(range(4), 2)]
    G = expand(seed, {3})
    V = list(dict.fromkeys(v for a, b, _ in G for v in (a, b)))
    ps = list(permutations(range(3)))
    assert len(V) == len(ps)
    # Direct the cycle in rows 0,1.
    nxt = {(v,r):w for a,b,r in G for v,w in [(a,b),(b,a)]}
    out = {}
    v, r = V[0], 0
    for _ in V:
        out[v] = r
        v, r = nxt[v,r], 1-r
    assert v == V[0] and len(out) == 6
    H = expand(G, set(V))
    C, S, tests = {}, {}, {}
    for v, pi in zip(V, ps):
        p = out[v]
        q, r = sorted(P - {p})
        a, b, c = (v,p), (v,r), (v,q)
        C.update({a:p, b:q, c:r})
        S[a] = S[b] = (P - {pi[q]}) | {3}
        S[c] = (P - {pi[r]}) | {3}
        tests[pi] = (a,b,c,p,q,r)
    G2 = expand(H, set(C))
    center = {(a,C[a]):S[a] for a in C}
    def palette(u,v):
        assert not (u in center and v in center)
        return center.get(u, center.get(v, P))
    # Verify that in each permutation a disjoint local block has no
    # full extension with only ordinary row or exterior allowed.
    def restricted(pi):
        a,b,c,p,q,r = tests[pi]
        ys = S[b] & {pi[q],3}
        zs = S[c] & {pi[r],3}
        for y,z in product(ys,zs):
            for x,i,j in permutations(S[a]):
                if (x in {pi[p],3} and i in {pi[r],3} and j in {pi[q],3}
                    and len({y,i,pi[p]}) == len({z,j,pi[p]}) == 3):
                    return True
        return False
    assert all(not restricted(pi) for pi in ps)
    # A source b or c has its outgoing row in its list or must use 3.
    # Its side on b--c has ordinary colour, so no double outside input.
    X = {}
    for a,b,c,p,q,r in tests.values():
        for v in (b,c):
            X[v] = C[v] if C[v] in S[v] else 3
        X[a] = 3 if X[b] == X[c] == 3 or p not in S[a] else p
    colors = {}
    def put(u,v,t):
        e = frozenset((u,v))
        assert e not in colors and t in palette(u,v)
        colors[e] = t
    Y = {}
    for a,b,r in H:
        send = [v for v in (a,b) if C[v] == r]
        assert len(send) <= 1
        t = X[send[0]] if send else r
        Y[a,r] = Y[b,r] = t
        put((a,r),(b,r),t)
    for a,p in C.items():
        q,r = sorted(P - {p})
        y,z = Y[a,q],Y[a,r]
        i,j,t = next((i,j,t) for i,j in permutations(S[a] - {X[a]}) for t in P
                     if len({y,i,t}) == len({z,j,t}) == 3)
        put((a,p),(a,q),i)
        put((a,p),(a,r),j)
        put((a,q),(a,r),t)
    seen = defaultdict(set)
    assert len(G2) == len(colors) == 81
    for u,v,r in G2:
        t = colors[frozenset((u,v))]
        assert t in palette(u,v)
        for w in (u,v):
            assert t not in seen[w]
            seen[w].add(t)
    assert len(seen) == 54 and all(len(s) == 3 for s in seen.values())
    return len(ps), len(seen), len(G2)

def split_lists():
    P = {1, 2, 3}
    for p,q,r in permutations(P):
        A, B = {p,q,4}, {p,r,4}
        def can(x,y,z):
            return any(len({x,i,j}) == len({y,i,c}) == len({z,j,c}) == 3
                       for i,j,c in product(A,B,P))
        assert all(not can(x,q,r) for x in P)
        assert all(can(w,w,w) for w in P)
    return 18, 18

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("triangle cases", triangles())
    print("block cases", blocks())
    print("cycle words", cycles())
    print("blocked permutations, vertices, edges", example())
    print("split-list impossible, attainable", split_lists())
