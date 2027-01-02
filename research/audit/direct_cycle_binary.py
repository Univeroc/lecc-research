from direct_force_arc import extend
from itertools import combinations,product
def compatible(R):
    n=len(R)
    assert n%2==0 and all(R)
    S=[i for i,A in enumerate(R) if len(A)==1]
    if not S:return True
    for i,j in zip(S,S[1:]+[S[0]+n]):
        a=next(iter(R[i]))
        for k in range(i+1,j+1):
            B=R[k%n]-{a}
            if not B:return False
            if len(B)>1:break
            a=next(iter(B))
    return True
def clauses(T,H,D):
    # H maps each vertex to a shared binary variable. D lists its two actual colours.
    ids=sorted(set(H))
    def bad(c):
        p=[D[h][c[h]] for h in H]
        R=[A-{p[i],p[(i+1)%len(p)]} for i,A in enumerate(T)]
        return not compatible(R)
    rows=[dict(zip(ids,r)) for r in product(range(2),repeat=len(ids))]
    good=[c for c in rows if not bad(c)]
    def hits(c,q):return all(c[i]==v for i,v in q)
    out=[]
    for k in range(3):
        for ix in combinations(ids,k):
            for r in product(range(2),repeat=k):
                q=tuple(zip(ix,r))
                if not any(hits(c,q) for c in good):out.append(q)
    exact=all(not bad(c) or any(hits(c,q) for q in out) for c in rows)
    return exact,out
if __name__=='__main__':
    F=[set(t) for i in (1,2,3) for t in combinations(range(3),i)]
    for n in (2,4,6):
        for R in product(F,repeat=n):
            assert compatible(R)==(extend(R,True)[0] is not None)
    print('cycles',sum(7**n for n in (2,4,6)))
    for H in ([0,1,0,1],[0,0,1,1],[0,1,2,3]):
        print(H,clauses([{0,1,2}]*4,H,[(0,1)]*4))
