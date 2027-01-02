"""Safe matching step. Links (u,v,S) represent residual edges, including multiplicity."""
from itertools import combinations,product

def safe(L,links):
    k=len(L[0])
    assert all(len(s)==k for s in L)
    assert all(len(s)>=k for _,_,s in links)
    A=[[] for _ in L]
    for i,(u,v,S) in enumerate(links):
        if u==v or len(S)>k or not any(a!=b for a in L[u]&S for b in L[v]&S):continue
        A[u].append((v,i))
        A[v].append((u,i))
    alive=set(range(len(L)))
    out={}
    stack=[]
    while alive:
        for u in sorted(alive):
            nbr=[(v,i) for v,i in A[u] if v in alive]
            if len(nbr)<=1:
                stack.append((u,nbr))
                alive.remove(u)
                break
        else:
            if any(sum(v in alive for v,i in A[u])!=2 for u in alive):return None
            u=min(alive)
            cycle=[]
            prev=None
            while u in alive:
                alive.remove(u)
                cycle.append(u)
                v,i=next((v,i) for v,i in A[u] if i!=prev and (v in alive or v==cycle[0]))
                if v==cycle[0] and len(cycle)==1:raise ValueError
                prev=i
                u=v
            ids=set(cycle)
            for a in cycle:
                for b,i in A[a]:
                    if b in ids and L[a]-links[i][2]:
                        out[a]=min(L[a]-links[i][2])
                        j=cycle.index(a)
                        order=cycle[j:]+cycle[:j]
                        if order[-1]!=b:order=[a]+order[:0:-1]
                        prev=i
                        for x,y in zip(order,order[1:]):
                            t=next(t for z,t in A[x] if z==y and t!=prev)
                            S=links[t][2]
                            out[y]=min(c for c in L[y] if len({c,out[x]}&S)<=1)
                            prev=t
                        break
                if a in out:break
            else:
                for a in cycle:out[a]=min(L[a])
    for u,nbr in reversed(stack):
        out[u]=min(c for c in L[u] if all(len({c,out[v]}&links[i][2])<=1 for v,i in nbr))
    assert all(out[u] in L[u] for u in range(len(L)))
    assert all(len(S-{out[u],out[v]})>=k-1 for u,v,S in links)
    return out

if __name__=='__main__':
    for n in (2,3,4):
        count=0
        for p in product(map(set,combinations(range(4),3)),repeat=2*n):
            assert safe(p[:n],[(i,(i+1)%n,p[n+i]) for i in range(n)])
            count+=1
        print(n,count)
    from random import Random
    rng=Random(173)
    for k in range(3,10):
        def sample(t):return set(rng.sample(range(k+3),t))
        for _ in range(500):
            L=[sample(k) for i in range(20)]
            links=[(i,rng.randrange(i),sample(k)) for i in range(1,20)]
            links.extend([(0,1,sample(k)),(0,0,sample(k)),(0,4,sample(k+1))])
            assert safe(L,links)
    print("branched",3500)
