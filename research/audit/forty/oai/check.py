"""Finite checks for REPORT.md. Python 3, no imports outside the standard library."""
from itertools import combinations
from math import log

def matchings(vertices, edges):
    if not vertices:
        yield ()
        return
    v = min(vertices)
    for i, e in enumerate(edges):
        if v in e and set(e) <= vertices:
            for rest in matchings(vertices - set(e), edges):
                yield (i,) + rest

paths = [(0, 2, 1), (0, 3, 4, 5, 6, 1), (0, 7, 8, 9, 10, 1)]
def edges_of(p):
    return list(zip(p, p[1:]))
inner = [e for p in paths for e in edges_of(p)]
n = 11
V = set(range(n))
for v in V:
    near = list(matchings(V - {v}, inner))
    assert near
    for m in near:
        for p in paths[1:]:
            assert set(inner[i] for i in m).intersection(edges_of(paths[0]) + edges_of(p))

# Two copies, seven parallel edges after contraction. Two missing-color edges
# join the remaining ports. Every vertex has degree three.
E = inner + [(x+n,y+n) for x,y in inner] + [(x,x+n) for x in range(2,n)]
L = [(0,1,2)] * (2 * len(inner)) + [(0,1,3)] * 7 + [(1,2,3)] * 2
assert all(sum(v in e for e in E) == 3 for v in range(2*n))
adj = [[j for j,f in enumerate(E) if j != i and set(f).intersection(e)] for i,e in enumerate(E)]
def complete(f):
    if len(f) == len(E):
        return f
    opts = [(set(L[i]) - {0} - {f[j] for j in adj[i] if j in f},i)
            for i in range(len(E)) if i not in f]
    choices,i = min(opts, key=lambda x: (len(x[0]),x[1]))
    for c in sorted(choices):
        r=complete({**f,i:c})
        if r is not None:
            return r
    return None

# Use a different palette for the second block so the two non-support edges
# themselves fail the auxiliary-chord test. Seven contracted edges stay in S.
L[len(inner):2*len(inner)] = [(0,1,3)] * len(inner)
L[2*len(inner):2*len(inner)+7] = [(0,2,3)] * 7
seen=set()
for v in range(2,9):
    a=next(matchings(V-{v},inner))
    f={i:0 for i in a}
    f.update({i+len(inner):0 for i in a})
    f[2*len(inner)+v-2]=0
    y=complete(f)
    assert y is not None and len(y)==len(E)
    assert all(y[i] in L[i] and all(y[i]!=y[j] for j in adj[i]) for i in range(len(E)))
    assert {i for i in y if y[i]==0}==set(f)
    seen.add(tuple(y[i] for i in range(len(E))))
assert len(seen)==7
print('11 deletions, both odd cycles hit in each near-perfect matching.')
print('22 vertices, 33 edges, 7 distinct full list colorings verified.')
print('entropy exponent for d=7:',log(7)+12*log(6/7))
