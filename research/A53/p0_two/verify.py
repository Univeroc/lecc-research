"""P0: exact distance three. Requires only Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Run without -O")
P, R = "xyz", (1, 2, 3)
V = set(range(90))
root = (34, 64)
# k, c, left A, right A. On the left omit the earlier q in xyz minus c.
pairs = [(1,"x",0,15), (1,"y",5,10), (1,"z",20,25),
         (2,"x",35,50), (2,"y",30,40), (2,"z",45,55),
         (3,"x",70,85), (3,"y",60,65), (3,"z",75,80)]
links = {1:[(0,15),(5,10),(20,25),(34,64),(39,44),(49,79),(54,59),
            (69,74),(84,89)],
         2:[(4,14),(9,66),(19,29),(24,81),(30,40),(35,50),(45,55),
            (61,71),(76,86)],
         3:[(1,6),(11,41),(16,21),(26,56),(31,36),(46,51),(60,65),
            (70,85),(75,80)]}
fill = ("ayz yza xaz ayz zya xya axz xaz yxz yxa yaz axy "
        "zxa yxa zay zxy zay azy").split()
# Paths are vertex sequences. Each must be a complete current component.
steps = [((2,3), [(9,66),(31,36),(49,48,45,55,58,59)]),
         ((1,3), [(1,6),(16,21),(36,35,38),(83,84,89,88)]),
         ((2,3), [(6,5,8)])]
H, L, marked, labels = {}, {}, {}, {}


def add(e, i, omit=None):
    u, v = e
    assert u in V and v in V and u < v and e not in H and i in R
    H[e] = i
    if e != root:
        L[e] = P if omit is None else P.replace(omit, "") + "a"
        assert len(set(L[e])) == len(L[e]) == 3


for row in R:
    for e in links[row]:
        add(e, row)
assert {(k,c) for k,c,_,_ in pairs} == set(product(R,P))
for k,c,u,v in pairs:
    assert H[u,v] == k and L[u,v] == P
    f, g = sorted(set(R) - {k})
    for base,q in zip([u,v], P.replace(c,""), strict=True):
        A,B,C,D,E = range(base, base+5)
        labels[A] = k,c,q
        add((A,B),f)
        add((A,D),g)
        add((B,C),k,q)
        add((C,D),f,c)
        add((C,E),g,c)
        add((D,E),k)
        for e,a in zip([(B,C),(C,D),(C,E)], fill[A//5], strict=True):
            marked[e] = a
assert sorted(labels) == list(range(0,90,5))
U = {e for e in L if L[e] == P}
T = set(L) - U
assert set(marked) == T
assert (len(H),len(L),len(U),len(T)) == (135,134,80,54)
assert sum(len(set(l)-set(P)) for l in L.values()) == 54
assert set(H)-set(L) == {root} and H[root] == 1
inc = {v:{e for e in H if v in e} for v in V}
assert all(sorted(H[e] for e in es) == list(R) for es in inc.values())
for A,(k,c,q) in labels.items():
    B,C,D,E = range(A+1,A+5)
    # The only external edges needed in the local contradiction.
    assert inc[A] <= U and inc[B]-{(B,C)} <= U
    assert len(inc[B] & U) == 2 and all(H[e] != k for e in inc[B] & U)
    assert H[D,E] == k and (D,E) in U
print("H 90 135 | root",root,"| X 134 | U 80 | T 54 | B 54")


def check_contractions():
    # Contract CDE triangles, the outer triangles, the 6 groups,
    # then one face of the triangular prism. Check every resulting row.
    graph = H.copy()
    def contract(a,b,c):
        S = {a,b,c}
        assert len(S) == 3 and all(e in graph for e in combinations(sorted(S),2))
        new = {}
        for e,i in graph.items():
            if set(e) <= S:
                continue
            t = tuple(sorted(a if x in S else x for x in e))
            assert t not in new
            new[t] = i
        graph.clear()
        graph.update(new)
        for v in {x for e in graph for x in e}:
            assert sorted(i for e,i in graph.items() if v in e) == list(R)
    for A in sorted(labels):
        contract(A+2,A+3,A+4)
        contract(A,A+1,A+2)
    for a in range(0,90,15):
        contract(a,a+5,a+10)
    contract(0,30,60)
    assert set(graph) == set(combinations([0,15,45,75],2))
    print("43 triangle contractions -> K4 | one ordinary decomposition up to names")


def check_forcing():
    # Columns: K at A, AB, AD, external at B, BC, CD, CE, DE.
    # The E-port is deliberately omitted in every test.
    for A,(k,c,q) in labels.items():
        B,C,D,E = range(A+1,A+5)
        edges = [next(e for e in inc[A] if H[e] == k), (A,B), (A,D),
                 next(e for e in inc[B] if e[0]//5 != e[1]//5),
                 (B,C), (C,D), (C,E), (D,E)]
        assert len(set(edges)) == 8 and set(edges) <= set(L)
        assert [H[e] for e in edges[:4]] == [k, min(set(R)-{k}),
                                             max(set(R)-{k}), max(set(R)-{k})]
        counts = Counter()
        for z in product(*(L[e] for e in edges)):
            K,ab,ad,b,bc,cd,ce,de = z
            if c in (K,de) or c not in (ab,ad) or c not in (ab,b):
                continue
            if all(len(set(z[i] for i in ids)) == len(ids)
                   for ids in [(0,1,2),(1,3,4),(4,5,6),(2,5,7),(6,7)]):
                counts[K] += 1
        assert counts == Counter({P.replace(c,"").replace(q,""):3}), (A,counts)
    print("18 local checks x 3^8 | 3 survivors per side, 1 forced color")
    print("9 incompatible center edges | 0 possible completions in <= 2 rounds")


def proper(colors):
    for v in V:
        vals = [colors[e] for e in inc[v] if e in colors]
        assert len(set(vals)) == len(vals), (v,vals)


def replay():
    state = {e:H[e] for e in U}
    history = [state.copy()]
    proper(state)
    for (i,j),paths in steps:
        pool = {e for e in U if state[e] in (i,j)}
        components = set()
        while pool:
            stack = [pool.pop()]
            part = set(stack)
            while stack:
                for v in stack.pop():
                    adjacent = pool & inc[v]
                    pool -= adjacent
                    part |= adjacent
                    stack.extend(adjacent)
            components.add(frozenset(part))
        flip = set()
        for path in paths:
            part = frozenset(tuple(sorted(e)) for e in zip(path,path[1:]))
            assert len(part) == len(path)-1 and part in components and not flip & part
            flip |= part
        for e in flip:
            state[e] = i+j-state[e]
        proper(state)
        history.append(state.copy())
        print("pair",i,j,"| components",len(components),"| selected",len(paths),
              "| flipped edges",len(flip))
    W = {e:P[state[e]-1] for e in U} | marked
    assert set(W) == set(L) and all(W[e] in L[e] for e in W)
    proper(W)
    ends = [{W[e] for e in inc[v] if e != root} for v in root]
    assert ends == [set("yz"),set("az")]
    assert "x" not in (ends[0]&ends[1]) or "y" not in (ends[0]|ends[1])
    proper(W | {root:"x"})
    print("F_34 = {y,z}, F_64 = {a,z} | root can even be reinserted with x")
    print("X (lex order)", "".join(W[e] for e in sorted(W)))
    if "--csv" in argv:
        rows = ["id,u,v,H_row,L_X,part,U_0,U_1,U_2,U_3,X_color"]
        for idx,e in enumerate(sorted(H),1):
            part = "root" if e == root else "U" if e in U else "T"
            rows.append(",".join(map(str,[idx,*e,H[e],L.get(e,""),part,
                                      *(z.get(e,"") for z in history),W.get(e,"")])))
        Path("edges.csv").write_bytes(("\n".join(rows)+"\n").encode("ascii"))
    print("PASS | minimum rounds = 3")


if __name__ == "__main__":
    check_contractions()
    check_forcing()
    replay()
