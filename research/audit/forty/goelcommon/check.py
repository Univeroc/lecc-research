from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from math import prod
def rank(L,D):
    k=len(L[0])
    n=len(L)
    t=[0]*(1<<n)
    for s in range(1,1<<n):
        J=[i for i in range(n) if s>>i&1]
        t[s]=len(set().union(*(L[i] for i in J)))-k+max(D[i] for i in J)
        a=(s-1)&s
        while a:
            t[s]=min(t[s],t[a]+t[s^a])
            a=(a-1)&s
    return t[-1]
def numeric(L,D):
    Z=[2,3,7,19,71,257,1321,3203,7433]
    M={}
    for e,d in zip(L,D):
        for i in range(d):
            r=[Fraction(z**i,prod(z-Z[b] for b in e if b!=a)) if a in e else Fraction(0) for a,z in enumerate(Z)]
            for a in range(len(r)):
                x=r[a]
                if not x: continue
                if a in M: r=[u-x*v for u,v in zip(r,M[a])]
                else:
                    M[a]=[v/x for v in r]
                    break
    return len(M)
for k,n,d in [(3,5,(1,1,1)),(4,6,(1,1,1,1)),(5,7,(1,1,2,2,2))]:
    count=miss=0
    for L in combinations_with_replacement(list(combinations(range(n),k)),k):
        count+=1
        if rank(L,d)!=numeric(L,d): miss+=1
        if count>=3000: break
    print(k,count,miss)
L=[(2,3,4,5)]*2+[(0,1,2,3),(0,1,4,5)]
print('four',rank(L[1:],(1,1,1)),rank(L[2:],(1,1)),numeric(L[1:],(1,1,1)))

