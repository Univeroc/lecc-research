from collections import Counter, deque
from itertools import combinations, product

def allocate(rings):
    """rings[i][j] is the name of a resource. Each occurs at most twice."""
    assert max(Counter(x for r in rings for x in r).values(),default=0)<=2
    A=tuple(frozenset() for _ in rings)
    n=len(A)
    moves=0
    for _ in range(2*n):
        q=deque([A])
        seen={A}
        while q:
            S=q.popleft()
            owner={rings[i][p]:(i,p) for i,U in enumerate(S) for p in U}
            assert len(owner)==sum(map(len,S))
            found=False
            for i,U in enumerate(S):
                if len(U)==2: continue
                l=len(rings[i])
                cand=range(l) if not U else sorted({(next(iter(U))+d)%l for d in (-1,1)})
                for p in cand:
                    x=rings[i][p]
                    T=list(S)
                    if x in owner:
                        j,h=owner[x]
                        T[j]=T[j]-{h}
                    T[i]=T[i]|{p}
                    T=tuple(T)
                    if x not in owner:
                        A=T
                        found=True
                        break
                    if T not in seen:
                        seen.add(T)
                        q.append(T)
                if found: break
            if found:
                moves+=len(seen)-1
                break
        else:
            return None
    used=set()
    for r,U in zip(rings,A):
        i,j=sorted(U)
        assert (j-i) in (1,len(r)-1)
        assert r[i]!=r[j] and r[i] not in used and r[j] not in used
        used.update((r[i],r[j]))
    return A

def pairings(P):
    if not P:
        yield {}
        return
    a,*tail=P
    for b in tail:
        for result in pairings([x for x in tail if x!=b]):
            yield {**result,a:a,b:a}

def test_rings():
    checks=0
    for d in pairings(list(range(10))):
        assert allocate([[d[i] for i in range(5)],[d[i] for i in range(5,10)]]) is not None
        checks+=1
    assert checks==945
    assert allocate([[0,1,2],[0,1,2]]) is None
    # A 5-cycle with two resources repeated, and a triangle with a private resource
    assert allocate([[0,0,1,1,2],[2,3,4]]) is not None
    print("Two 5-cycles,",checks,"perfect pairings checked. Triangle obstruction checked.")

def parts(E,S):
    left=set(S)
    while left:
        B={min(left)}
        left-=B
        while True:
            ds=Counter(v for i in B for v in E[i])
            more={i for i in left if any(v in ds for v in E[i])}
            if not more:break
            left-=more; B|=more
        yield B,ds
def feasible(E,t,F):
    c=[v if i not in F else 1-v for i,v in enumerate(t)]
    for g in range(2):
        for B,d in parts(E,[i for i,v in enumerate(c) if v==g]):
            if max(d.values())>2 or len(B&F)>1:return False
            if min(d.values())==2 and len(B)%2:
                return False
    return True
def solve(E,t):
    for k in range(len(E)+1):
        for s in combinations(range(len(E)),k):
            F=set(s)
            if feasible(E,t,F):return F
    return None
def col(E,m,p,t,F):
    z=[None]*len(E)
    for g in range(2):
        for B,d in parts(E,[i for i,u in enumerate(t) if (u^(i in F))==g]):
            i=min(B&F or B)
            z[i]=min(p[g]-{m[i]})
            q=deque([i])
            while q:
                i=q.popleft()
                for j in sorted(B):
                    if j==i or not set(E[i])&set(E[j]):continue
                    a,=p[g]-{z[i]}
                    if z[j] is None:
                        z[j]=a;q.append(j)
                    assert z[j]==a and a!=m[j]
    assert all(a!=b for a,b in zip(z,m))
    assert all(z[i]!=z[j] for i,j in combinations(range(len(E)),2) if set(E[i])&set(E[j]))
    return ''.join(map(str,z))
E=[(0,1),(1,2),(2,3),(3,4),(4,0),(5,6),(6,7),(7,8),(8,9),(9,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
def J(E,m):
    return sum(len(set(E[i])&set(E[j])) for i,j in combinations(range(len(E)),2) if m[i]!=m[j])

def test_prism():
    p=[{1,3},{2,4}]
    m=list(map(int,'334132222122241'))
    t=[int(a in p[0]) for a in m]
    F=solve(E,t)
    assert F=={3,6,13}
    print("moved",sorted(E[i] for i in F))
    mm=[4 if a==2 else a for a in m]
    new=col(E,mm,p,t,F)
    assert J(E,mm)==14 and J(E,m)==17
    # Restore using only the actual components of the new solution.
    old=list(map(int,new))
    for B,d in parts(E,[i for i,x in enumerate(old) if x in (2,4)]):
        assert len(B&F)<=1
        if any(old[i]==m[i] for i in B):
            for i in B:old[i]=6-old[i]
    assert all(a!=b for a,b in zip(old,m))
    assert all(old[i]!=old[j] for i,j in combinations(range(len(E)),2) if set(E[i])&set(E[j]))
    assert [E[i] for i,a in enumerate(old) if a!=int(new[i])]==[(6,7)]
    print("14",new,"17",''.join(map(str,old)))
    # Every possible choice of the missing colour inside its pair.
    for w in product(*[sorted(p[1-u]) for u in t]):
        col(E,w,p,t,F)
    print("Prism:",2**len(t),"choices verified")

if __name__=="__main__":
    test_rings()
    test_prism()
