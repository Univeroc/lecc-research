"""Direct test of the proposed half-weight bound, Python 3.10+, no dependencies."""
from itertools import product, permutations
P = (1,2,3)
edges = [(0,4),(0,5),(1,3),(2,3),(1,4),(1,4),(2,5),(2,5)]
lists = [P,(1,2,4),(1,2,4),P,(1,3,4),(1,3,4),(2,3,4),(2,3,4)]
def test(edges, lists, ports):
    proper = {}
    for colors in product(*lists):
        used = [set() for _ in range(7)]
        for (u,v),c in zip(edges,colors):
            if c in used[u] or c in used[v]:
                break
            used[u].add(c)
            used[v].add(c)
        else:
            for t in product(P, repeat=len(ports)):
                if len(set(zip(ports,t))) < len(t): continue
                if all(c not in used[u] for c,u in zip(t,ports)):
                    proper.setdefault(t,colors)
    return proper
A = test(edges,lists,[0,3])
assert set(A)==set(product(P,repeat=2))-{(1,1),(2,2)}
X = edges+[(0,6)]
R = test(X,lists+[P],[6,6,3])
Q = test(X,[P]*9,[6,6,3])
assert set(Q)==set(permutations(P))
assert len(R)==14 and len(Q.keys() & R.keys())==2
print('A',sorted(A),'edge 03=3 witness',A[3,3])
print('R',sorted(R),'W',len(R)+3*len(Q.keys() & R.keys()))
# Keep exceptional color 3 fixed and move the singleton port to coordinate i.
family = [set(Q)]
for i in range(3):

    family.append({tuple(t[(j-i+2)%3] for j in range(3)) for t in R})
for t in product(P,repeat=3):
    assert sum(t in S for S in family)==(0 if len(set(t))==1 else 2)
print('Every nonconstant tuple occurs twice, every constant tuple zero times.')

