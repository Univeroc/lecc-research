from itertools import product
from collections import Counter
E='01 02 03 14 15 24 26 37 38 45 57 68 69 79 89'.split()
L=[set(map(int,s)) for s in '123 234 013 123 013 024 014 034 012 012 134 012 013 134 123'.split()]
N=[{j for j,f in enumerate(E) if i!=j and set(e)&set(f)} for i,e in enumerate(E)]
def solve(D,c=()):
    i=len(c)
    if i==len(E):yield c;return
    for x in sorted(D[i]-{c[j] for j in N[i] if j<i}):
        yield from solve(D,c+(x,))
O=list(solve([set(range(3))]*15))
M=sorted({tuple(i for i,x in enumerate(c) if x==0) for c in O})
assert len(O)==6 and len(M)==3
C=list(solve(L))
print(len(C),C[0])
for I in M:
    P={tuple(c[i] for i in I) for c in C}
    H=Counter()
    for w in product(*(L[i] for i in I)):
        b=dict(zip(I,w))
        thin=sum(len(L[i]-{b[j] for j in N[i] if j in b})==1 for i in range(15) if i not in b)
        H[thin,w in P]+=1
    print(I,len(P),sorted(H.items()))
    assert min(t for t,_ in H)==1 and H[1,True]>0 and sum(H.values())==243
for e in range(15):
    if all(all(any(len(L[i]-{w[t] for t,j in enumerate(I) if j in N[i] and j!=e})==1 for i in range(15) if i not in I and i!=e) for w in product(*(L[j] for j in I))) for I in M):
        print('robust',e)
for e in range(15):
    print(e,[int(all(any(len(L[i]-{w[t] for t,j in enumerate(I) if j in N[i] and j!=e})==1 for i in range(15) if i not in I and i!=e) for w in product(*(L[j] for j in I)))) for I in M], [int(e in I) for I in M])
assert all(any(len(L[i]-{w[t] for t,j in enumerate(I) if j in N[i]})==1 for i in range(15) if i not in I and i!=1) for I in M if 1 not in I for w in product(*(L[j] for j in I)))
assert len([I for I in M if 1 not in I])==2
assert all(len({C[0][i] for i,e in enumerate(E) if str(v) in e})==3 for v in range(10))
print('cut 02 verified')
P=list(solve([s if j!=1 else {9} for j,s in enumerate(L)]))
for a,b in product(range(6),repeat=2):
    assert any(a not in (c[0],c[2]) and b not in (c[5],c[6]) for c in P)
print('arbitrary ports',len(P))
