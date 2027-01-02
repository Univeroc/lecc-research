from itertools import combinations,product

def extend(L,cycle=False):
    n=len(L)
    assert n and all(L) and (not cycle or n%2==0)
    single=[i for i,S in enumerate(L) if len(S)==1]
    I=list(range(n))
    if cycle and single:
        j=single[0]
        I=I[j:]+I[:j+1]
    elif cycle:
        j=next((i for i in I if L[i]-L[i-1]),None)
        if j is None:
            a,b=sorted(L[0])[:2]
            return [a,b]*(n//2),None
        I=I[j:]+I[:j]
    R=[L[I[0]]]
    if cycle and not single:R=[{min(L[j]-L[j-1])}]
    start=0
    for t,i in enumerate(I[1:],1):
        S=L[i]-R[-1] if len(R[-1])==1 else L[i]
        if not S:return None,I[start:t+1]
        if len(L[i])==1:start=t
        R.append(S)
    out=[None]*n
    prev=None
    for i,S in reversed(list(zip(I,R))):
        prev=min(S-{prev})
        out[i]=prev
    return out,None

if __name__=='__main__':
    lists=[set(p) for k in (1,2,3) for p in combinations(range(3),k)]
    count=fail=0
    for n in range(1,6):
        for cycle in ([False,True] if n%2==0 else [False]):
            for L in product(lists,repeat=n):
                count+=1
                def ok(c):
                    return all(x in S for x,S in zip(c,L)) and all(x!=y for x,y in zip(c,c[1:])) and (not cycle or c[0]!=c[-1])
                c,I=extend(L,cycle)
                if c:
                    assert len(c)==n and ok(c)
                else:
                    fail+=1
                    assert not any(ok(p) for p in product(*L))
                    assert len(L[I[0]])==len(L[I[-1]])==1
                    x=min(L[I[0]])
                    for i in I[1:-1]:
                        assert len(L[i])==2 and x in L[i]
                        x=min(L[i]-{x})
                    assert L[I[-1]]=={x}
    print(count,fail)
