"""Degree-two centres, local lifting, and the existing Fano example.
Run python -B -X utf8 check_interface_centres.py with assertions enabled.
Uses LECC_INTERFACE_RESELECT.py only to generate the input and its ordinary rows.
"""
from collections import Counter, defaultdict
from itertools import combinations, product, permutations

import networkx as nx
import z3
import LECC_INTERFACE_RESELECT as old

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
T = frozenset((1, 2, 3))


def distinct(*xs):
    return len(set(xs)) == len(xs)


def path_ok(ports, inner):
    l, x, y, r = ports
    f, m, g = inner
    return l != f and distinct(x, f, m) and distinct(y, m, g) and g != r


def fill(ports, palette):
    return next(w for w in product(sorted(palette), repeat=3) if path_ok(ports, w))


def same_or_outside(a, b):
    return a == b or a not in T or b not in T


def local():
    # 4 and 5 are two outside names. Only membership in T and equality
    # inside either contracted pair can affect the tests.
    counts = Counter()
    for w in product(range(1, 6), repeat=4):
        l, x, y, r = w
        modes = {
            "cross": any(distinct(l,y,c) and distinct(x,r,c) for c in T),
            "xy": x == y and same_or_outside(l,r),
            "lr": l == r and same_or_outside(x,y),
            "lx": l == x and same_or_outside(r,y),
            "ry": r == y and same_or_outside(l,x),
        }
        for name, valid in modes.items():
            if valid:
                assert path_ok(w, fill(w, T))
                counts[name] += 1
    ordinary = Counter()
    for l, x, y, r, f, m, g in product(T, repeat=7):
        if not path_ok((l,x,y,r), (f,m,g)) or {l,f} != {r,g}:
            continue
        if l == x == y == r:
            ordinary["same"] += 1
        else:
            assert {l,y} == {r,x} and l != y
            ordinary["cross"] += 1
    print("boundary words", dict(counts), "ordinary", dict(ordinary))
    # Two-edge segment with arbitrary lists. The star fails precisely when
    # the two forced singletons coincide.
    tested = bad = 0
    for U in map(frozenset,combinations(range(1,7),3)):
        for l,x,r in permutations(range(1,8),3):
            F, G = T-{l,x}, U-{x,r}
            fails = not any(f!=g for f in F for g in G)
            assert fails == (T-U=={l} and U-T=={r} and x in T & U)
            tested += 1
            bad += fails
    print("two-edge stars",tested,"exclusions",bad)


def missing_rows():
    # Necessary for no immediate reduction: a centre has different neighbours
    # in different missing rows, both different from its own row.
    def survives(w):
        return all(distinct(*w[i:i+3]) for i in range(len(w)-2))
    live = [w for w in product(T,repeat=4) if survives(w)]
    assert len(live) == 6
    for a,b,c,d in live:
        assert a == d and not survives((a,b,d,c))
    # With equal ordinary rows on the two arms, f and g have a common tag.
    # Count hits where the tag and arm row exhaust the selected pair.
    total = 0
    for rows in product(T, repeat=3):
        tags = [t for t in permutations(T) if all(x!=y for x,y in zip(t, rows))]
        if len(set(rows)) == 1:
            assert not tags
            continue
        assert len(tags) == 2
        for pair in map(set,combinations(T,2)):
            hits = [tuple(i for i in range(3) if {t[i],rows[i]}==pair) for t in tags]
            if distinct(*rows):
                assert sorted(hits) == [(i,) for i,r in enumerate(rows) if r in pair]
            else:
                p = next(r for r in rows if rows.count(r)==2)
                if p not in pair:
                    assert hits == [(),()]
                elif pair == set(rows):
                    assert all(len(h)==2 for h in hits)
                else:
                    assert sorted(hits) == [(i,) for i,r in enumerate(rows) if r==p]
            total += 1
    print("four centres",len(live),"of 81 survive initially, 0 after swap; tag tests",total)


def ring_ok(u, w):
    # Direct enumeration of the nine inside edges, no residual-set formula.
    opts = []
    for h, (x,y) in enumerate(w):
        opts.append([(f,m,g) for f,m,g in product((1,2,u[h]), repeat=3)
                     if distinct(x,f,m) and distinct(y,m,g)])
    return any(all(s[i-1][2] != s[i][0] for i in range(3))
               for s in product(*opts))


def odd_test():
    # Fixed P={1,2}. The three exceptional colours may repeat.
    tested = varied = failures = 0
    for u in product((3,4,5), repeat=3):
        for k in range(3):
            for a, b in product((1,2,u[k]), repeat=2):
                w = [(c,c) for c in u]
                w[k] = a,b
                assert ring_ok(u,w) == ((a,b) != (u[k],u[k]))
                tested += 1
        a,t,v = u
        for d,x,y in product((1,2,v), (1,2,t), (1,2,t)):
            bad = not ring_ok(u, [(a,a),(x,y),(d,d)])
            expect = (x,y)==(t,t) if d==v else t==v and (x,y)==(t,d)
            assert bad == expect
            if bad:
                assert x == t
                failures += 1
            varied += 1
    print("nine-cycle one-segment changes", tested)
    print("nine-cycle variable other edge",varied,"blocked",failures)
    # In fact it suffices for the left arm to lie in the previous residual
    # pair P. There is no restriction on the next residual pair V.
    tested = 0
    P = {1,2}
    for V in map(set,combinations(range(1,6),2)):
        for x,y in product(P,T):
            assert any(h!=k and h!=f and k!=g and distinct(x,f,m) and distinct(y,m,g)
                       for h,k,f,m,g in product(P,V,T,T,T))
            tested += 1
    print("left arm in previous pair",tested)


def open_relations():
    # Abstract sets of pairs, not asserted to be graph-realizable.
    pairs = list(product(T,repeat=2))
    passed = 0
    one_diag = []
    for bits in range(1 << len(pairs)):
        R = {w for i,w in enumerate(pairs) if (bits>>i)&1}
        if any(R.isdisjoint((p[a-1],p[b-1]) for a,b in R) for p in permutations(T)):
            continue
        passed += 1
        assert all(len({w[i] for w in R})>=2 for i in (0,1))
        if sum(a==b for a,b in R)==1:
            one_diag.append(len(R)-1)
    assert passed==362 and min(one_diag)==3
    print("relations passing all twists",passed,"of 512; min off-diagonal with one diagonal",min(one_diag))


def incident(G):
    a = defaultdict(list)
    for e,(u,v,L,r) in G.items():
        assert u != v and len(L) == 3 and r in T
        a[u].append(e)
        a[v].append(e)
    return a


def verify(G, z=None):
    a = incident(G)
    assert all(distinct(*(G[e][3] for e in es)) for es in a.values())
    if z is not None:
        assert G.keys() == z.keys()
        assert all(z[e] in G[e][2] for e in G)
        assert all(distinct(*(z[e] for e in es)) for es in a.values())
    return len(a), len(G), sum(len({G[e][2] for e in es})-1 for es in a.values())


def paint(G):
    # No initial true colours. Only the reduced graph is passed to the solver.
    s = z3.Solver()
    s.set(timeout=20000)
    b = {(e,c):z3.Bool("e%d_%d" % (i,c))
         for i,e in enumerate(G) for c in G[e][2]}
    for e in G:
        s.add(z3.PbEq([(b[e,c],1) for c in G[e][2]], 1))
    for es in incident(G).values():
        for e,f in combinations(es,2):
            for c in G[e][2] & G[f][2]:
                s.add(z3.Or(z3.Not(b[e,c]), z3.Not(b[f,c])))
    status = s.check()
    if status != z3.sat:
        raise RuntimeError(str(status))
    m = s.model()
    return {e:next(c for c in G[e][2] if z3.is_true(m[b[e,c]])) for e in G}


def split_example():
    # Two copies of K4 in H. Smaller side B contains TWO direct edges.
    H, z = {}, {}
    pairs = [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
    for side, rows, extras, colours in (
            ("A",(1,2,3),(4,4,6,6,7,7),(4,4,1,1,2,2)),
            ("B",(2,1,3),(3,5,3,3,3,3),(3,5,1,1,2,2))):
        for i,(u,v) in enumerate(pairs):
            H[side,i] = (side+str(u),side+str(v),frozenset((1,2,extras[i])),rows[i//2])
            z[side,i] = colours[i]
    direct = [("A",0),("B",0),("B",1)]
    assert verify(H,z)==(8,12,10)
    for e in direct:
        for v in H[e][:2]:
            assert {z[f] for f in incident(H)[v] if f!=e}=={1,2}
    B = {e:t for e,t in H.items() if e[0]=="B"}
    assert verify(B)==(4,6,2)
    def perm(c):
        return {1:3,3:1}.get(c,c)
    K, k = {}, {}
    for copy in range(2):
        for e,(u,v,L,r) in B.items():
            if e==direct[1]:
                continue
            K[copy,e] = ((copy,u),(copy,v),frozenset(perm(c) for c in L) if copy else L,r)
            k[copy,e] = ((5 if copy else 1) if e==direct[2] else (2 if e[1]<4 else 3))
    for end in ("B0","B1"):
        K[end] = ((0,end),(1,end),T,2)
        k[end] = 1
    assert verify(K,k)==(8,12,4)
    # Read the two real open states back in the original palette.
    states=[]
    for copy in range(2):
        restore = perm if copy else lambda c:c
        b = {e:restore(k[copy,e]) for e in B if e!=direct[1]}
        arms = tuple(restore(k[v]) for v in ("B0","B1"))
        open_B = {e:t for e,t in B.items() if e!=direct[1]}
        for i,v in enumerate(("B0","B1")):
            open_B[i] = (v,("leaf",i),T,2)
        verify(open_B, b | dict(enumerate(arms)))
        states.append((arms,b))
    (x,y),b = next(s for s in states if s[0][0] in (1,2))
    d = b[direct[2]]
    assert (x,y,d)==(1,1,1)
    G = {e:t for e,t in H.items() if e not in direct}
    w = {e:b[e] if e in b else z[e] for e in G}
    for i,e in enumerate(direct):
        u,v,L,r = H[e]
        s = (2,3,1)[i]
        chain = [u,("a",i),("b",i),v]
        edges = [(u,chain[1]),(chain[2],v),(("z",i),chain[1]),
                 (chain[1],chain[2]),(chain[2],("z",(i+1)%3))]
        colours = [(4,4,1,2,1),(x,y,3,2,3),(d,d,5,2,5)][i]
        for j,(a,c) in enumerate(edges):
            G[i,j] = (a,c,L,(r,r,s,6-r-s,s)[j])
            w[i,j] = colours[j]
    assert verify(G,w)==(17,24,13)
    print("split example G,H,K",verify(G),verify(H),verify(K),"arms",(x,y),"other",5,"->",d)


def fano():
    G, H, _, _, words, _ = old.build(7, fano=True, centres=False)
    initial = verify(G)
    assert initial == (350,490,224)
    owner = {e:q for q,(ids,_) in words.items() for e in ids}
    q = owner["d",0,0,1]
    q2 = owner["d",0,0,3]
    assert q != q2 and q[0] == q2[0] == "Q"
    # Shrink only the 14 nine-cycles and retain all of the six-cycles.
    H9 = G.copy()
    marked = {}
    for Q,(ids,edges) in words.items():
        if Q[0] != "Q":
            continue
        for e in edges:
            del H9[e]
        assert {H[d][3] for d in ids} == T
        for d in ids:
            for h in "lr":
                del H9[(h,)+d[1:]]
            H9[d] = H[d]
            marked[d] = Q
    assert verify(H9)[:2] == (224,322)
    two = nx.MultiGraph()
    for e,(u,v,L,c) in H9.items():
        if c in (1,3):
            two.add_edge(u,v,key=e)
    covered = []
    for V in nx.connected_components(two):
        hits = [marked[e] for u,v,e in two.subgraph(V).edges(keys=True) if e in marked]
        if hits:
            assert len(V) == 6 and len(hits) == len(set(hits)) == 2
            assert all(two.degree(v)==2 for v in V)
            covered.append(hits)
    assert len(covered)==14
    print("ordinary 1/3 cycles touching marked edges",len(covered),"each hits two triples")
    for line, tags in ((q,(3,1,2)),(q2,(2,3,1))):
        ids, path = words[line]
        for i,d in enumerate(ids):
            x = G[("l",)+d[1:]][3]
            assert x == i+1
            for h, c in enumerate((tags[i],6-x-tags[i],tags[i])):
                e = path[3*i+h]
                G[e] = G[e][:3]+(c,)
    verify(G)
    # Follow the actual ordinary two-colour component through the upper ring.
    a = incident(G)
    seed = ("f",0,0,1)
    comp = {seed}
    stack = [seed]
    while stack:
        e = stack.pop()
        assert G[e][3] in (1,3)
        for v in G[e][:2]:
            for f in a[v]:
                if G[f][3] in (1,3) and f not in comp:
                    comp.add(f)
                    stack.append(f)
    ends = Counter(v for e in comp for v in G[e][:2])
    terminals = {v for v,d in ends.items() if d == 1}
    start = ("z",q,0)
    assert terminals == {start, ("z",q2,1)}
    trace = [seed,("l",0,0,1),("ring",0,0,0,1),("ring",0,0,0,2),
             ("l",0,0,3),("f",0,0,3)] + words[q2][1][3:6][::-1]
    assert len(comp)==9 and set(trace)==comp
    v = start
    for i,e in enumerate(trace):
        assert G[e][3] == (3 if i%2==0 else 1)
        v, = set(G[e][:2]) - {v}
    assert v == ("z",q2,1)
    for e in comp:
        G[e] = G[e][:3]+(4-G[e][3],)
    verify(G)
    ids,path = words[q]
    def deficit(v):
        return T - {G[e][3] for e in a[v]}
    i = next(t for t in range(3) if deficit(("z",q,t)) == deficit(("z",q,(t+1)%3)))
    inside = path[3*i:3*i+3]
    U = {v for e in inside for v in G[e][:2]}
    assert len(U) == 4
    ports = [path[3*i-1], ("l",)+ids[i][1:], ("r",)+ids[i][1:], path[(3*i+3)%9]]
    l,x,y,r = [G[e][3] for e in ports]
    assert l != y and {l,y} == {r,x}
    assert all(G[e][2] == T for e in inside)
    K = {e:t for e,t in G.items() if e not in inside}
    for e,new in zip(ports, ("P","Q","P","Q")):
        u,v,L,c = K[e]
        assert (u in U) != (v in U)
        K[e] = (v if u in U else u, new, L, c)
    c, = T-{l,y}
    K["join"] = ("P","Q",T,c)
    reduced = verify(K)
    assert reduced == (348,488,224)
    z = paint(K)
    verify(K, z)
    boundary = tuple(z[e] for e in ports)
    w = fill(boundary, T)
    restored = {e:z[e] for e in K if e != "join"}
    restored.update(zip(inside,w))
    assert verify(G,restored) == initial
    assert sum(restored[e] == z[e] for e in G if e in K) == 487
    print("Fano ordinary path",len(comp),"rows",(l,x,y,r),"V,E,J*",initial,"->",reduced)
    print("true ports",boundary,"inner",w,"retained",487)


if __name__ == "__main__":
    print("NetworkX",nx.__version__,"Z3",z3.get_version_string())
    local()
    missing_rows()
    odd_test()
    open_relations()
    split_example()
    fano()
    print("PASS")
