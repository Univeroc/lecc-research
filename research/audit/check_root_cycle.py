from itertools import combinations,product
def step(R,B,S):
    if not R:return set()
    return B if R-S else (B-S)|(B&R)
def options(L,T):
    good=set()
    for a in L[0]:
        R={a}
        for B,S in zip(L[1:]+L[:1],T):
            R=step(R,B,S)
        if a in R:good.add(a)
    return good
for k in (3,4):
    A=set(range(k))
    sets=list(map(set,combinations(range(k+2),k)))
    for n in (2,3):
        m=k
        for p in product(sets,repeat=2*n-1):
            g=options((A,)+p[:n-1],p[n-1:])
            if len(g)<m:
                m=len(g)
                print(k,n,p,g)
            if m==1:break
for k in range(2,101):
    d=k//2
    A=set(range(k))
    F=set(range(d))
    X=set(range(k,k+d))
    B=(A-F)|X
    T=F|X|set(range(d,k-d))
    assert len(T)==k and options((A,B),(A,T))==A-F
print("sharp 2..100")
