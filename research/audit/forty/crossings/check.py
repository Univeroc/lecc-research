"""Exact six-terminal test. Python 3 stdlib, no graph search."""
from collections import Counter
from itertools import combinations, permutations, product

def pairings(v):
    if not v:
        yield ()
        return
    for i in range(1,len(v)):
        for p in pairings(v[1:i]+v[i+1:]):
            yield ((v[0],v[i]),)+p

b=(0,0,1,1,2,2)
names=range(3)

def weight(w):
    if any(w.count(i)%2 for i in names):
        return 0
    d=sorted([sorted(b[j] for j in range(6) if w[j]==i) for i in names],key=len)
    if len(d[-1])==6:
        return 4
    if len(d[-1])==4 and len(set(d[1]))==2:
        return 1
    if any(x==y and len(set(x))==2 for x,y in combinations(d,2)):
        return 1
    return 0

def blocks(W,x,y):
    for w in W:
        for p in pairings([i for i,a in enumerate(w) if a in (x,y)]):
            G={w}
            for i,j in p:
                G|={tuple(x+y-a if k in (i,j) else a for k,a in enumerate(u)) for u in G}
            if G<=W.keys():
                yield frozenset(G)

def tile(W,Q):
    if not W:
        return ()
    w=min(W,key=lambda u:len(Q[u]))
    for G in Q[w]:
        if G<=W.keys():
            t=tile(W-Counter(G),Q)
            if t is not None:
                return (G,)+t
    return None

W=Counter({w:weight(w) for w in product(names,repeat=6) if weight(w)})
assert all(any(a==c for a,c in zip(w,b)) for w in W)
print('words, total weight',len(W),sum(W.values()))
for x,y in combinations(names,2):
    groups=set(blocks(W,x,y))
    Q={w:[G for G in groups if w in G] for w in W}
    tiles=tile(W,Q)
    assert tiles and Counter(w for G in tiles for w in G)==W
    print(x,y,'group sizes and multiplicities',sorted(Counter(map(len,tiles)).items()))
