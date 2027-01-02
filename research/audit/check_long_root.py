from itertools import product,combinations
from random import Random
def check(L,T):
    k=len(L[0])
    A=L[0]
    rows={}
    for a in A:
        R={a}
        for B,S in zip(L[1:]+L[:1],T):
            R={b for b in B if any(len({b,c}&S)<=1 for c in R)}
        if a not in R: rows[a]=R
    if rows:
        X=next(iter(rows.values()))
        assert all(Y==X for Y in rows.values())
        assert len(rows)<=len(X)<=k-len(rows)
    return len(rows)
sets=list(map(set,combinations(range(4),3)))
for p in product(sets,repeat=7):
    check([{0,1,2}]+list(p[:3]),list(p[3:]))
rng=Random(271)
for k in range(2,11):
    for n in range(2,21):
        d=k//2
        A=set(range(k))
        B=set(range(d,d+k))
        T=set(range(d))|set(range(k,k+d))|set(range(d,k-d))
        assert check([A]*(n-1)+[B],[A]*(n-1)+[T])==d
        for _ in range(10):
            p=[set(rng.sample(range(k+2),k)) for i in range(2*n)]
            check(p[:n],p[n:])
print(4**7,171,1710)
