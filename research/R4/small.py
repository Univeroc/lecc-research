from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
def factors(u):
    if not u:yield ();return
    a=min(u)
    for b in sorted(u-{a}):
        for t in factors(u-{a,b}):yield ((a,b),)+t
def ways(E,n):
    L=[[(i,j) for i,j in combinations(range(12),2) if len(set(E[i]+E[j]+(v,)))==5] for v in range(n)]
    @lru_cache(None)
    def f(k,U):
        if k==6:return int(U==0)
        return sum(f(k+1,U^(1<<i)^(1<<j)) for i,j in L[k] if (U>>i)&(U>>j)&1)
    return f(0,4095)
def coeff4(E):
    P=[(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))) for p in permutations(range(4))]
    stars=[[i for i,e in enumerate(E) if v in e] for v in range(4)]
    @lru_cache(None)
    def f(k,a):
        if k==4:return int(not any(a))
        z=0
        for p,sign in P:
            b=list(a)
            for i,x in zip(stars[k],p):
                b[i]-=x
                if b[i]<0 or (E[i][1]==k and b[i]):break
            else:z+=sign*f(k+1,tuple(b))
        return z
    return f(0,(3,)*8)
for n in (4,6):
    F=sorted(set(tuple(sorted(sum(t,()))) for t in combinations_with_replacement(factors(set(range(n))),4)))
    vals=Counter()
    for E in F:
        if n==4:
            if len(set(E))<6:continue
            z=abs(coeff4(E))
        else:
            if any(sum(i in U and j in U for i,j in E)>3 for U in combinations(range(n),3)): continue
            z=ways(E,n)
        assert z
        vals[z]+=1
    print(n,len(F),sum(vals.values()),vals)
