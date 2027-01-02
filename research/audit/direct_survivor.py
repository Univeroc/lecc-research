from itertools import combinations, product
def check(A,S,D):
    def ok(a,b,s):return a==b or a not in s or b not in s
    W=[]
    for X,Y,s in zip(A,A[1:],S):
        p={x:x for x in X&Y&s}
        for x,y in zip(sorted(X-p.keys(),key=lambda z:z not in s),sorted(Y-set(p.values()),key=lambda z:z in s)):
            p[x]=y
        assert all(ok(x,y,s) for x,y in p.items())
        W.append(p)
    paths={}; good=set()
    for a in A[0]:
        z=a
        for p,B in zip(W,D):z=p[z] if z is not None and p[z] in B else None
        if z is not None:paths[a]=z
        if any(all(ok(x,y,s) for x,y,s in zip((a,)+t,t+(a,),S)) for t in product(*D[:-1])):good.add(a)
    bad={x:y for x,y in paths.items() if x not in good}
    assert not any(x in bad.values() and y in bad for x,y in bad.items())
    assert len(bad)<=2*len(A[0])//3
if __name__=='__main__':
    F=list(map(set,combinations(range(4),3)))
    n=0
    for B,C,s,t,u in product(F,repeat=5):
        for b,c in product(range(8),repeat=2):
            D=[{x for i,x in enumerate(sorted(X)) if m>>i&1} for X,m in [(B,b),(C,c)]]
            check([F[0],B,C,F[0]],[s,t,u],D+[F[0]])
            n+=1
    print(n)
