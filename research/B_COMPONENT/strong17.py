from itertools import product
F=range(3)
L=[set(F)-{i} for i in range(4)]
def arcs(a,b,t):
    base=set(product(a,b))
    yield base
    for p in base:
        yield base-{p}
    for i,j in [(0,1),(0,2),(1,2)]:
        yield base-({(i,j),(j,i)} if t else {(i,i),(j,j)})
S=set()
for a,b,c,d in product(L,repeat=4):
    if max(len(a),len(c))<3 or max(len(b),len(d))<3: continue
    for t in [0,1]:
        for r,h in product(arcs(a,b,t),arcs(c,d,t)):
            z=frozenset((3-i-k,3-j-l) for i,j in r for k,l in h if i!=k and j!=l)
            S.add(z)
for z in S:
    assert {i for i,j in z}=={j for i,j in z}==set(F)
    assert (all((i,i) in z for i in F)
            or any(all((i,j) in z for j in F) for i in F)
            or any(all((j,i) in z for j in F) for i in F))
print(len(S))
