from itertools import combinations_with_replacement as multisets, permutations
from functools import lru_cache
from collections import Counter
from graph import E

def engine(edges):
    m=len(edges)
    stars=[[i for i,e in enumerate(edges) if v in e] for v in sorted(set().union(*edges))]
    assert all(len(s)==3 for s in stars) and all(i<j for i,j in edges)
    @lru_cache(None)
    def coeff(k,rem):
        if k==len(stars): return int(not any(rem))
        star=stars[k]
        total=0
        for p in permutations(range(3)):
            r=list(rem)
            for i,b in zip(star,p):
                r[i]-=b
                if r[i]<0 or (edges[i][1]==k and r[i]): break
            else:
                sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
                total+=sign*coeff(k+1,tuple(r))
        return total
    assert sorted(set().union(*edges))==list(range(len(stars)))
    def entry(d,j):
        a=[2]*m
        for x in d:a[x]-=1
        for x in j:a[x]+=1
        return coeff(0,tuple(a))
    return entry

def covers(m,B):
    def rec(r,choices):
        if not any(r):
            yield ()
            return
        k=next(i for i,x in enumerate(r) if x)
        for s in choices:
            if not s>>k&1:continue
            left=[x-(s>>i&1) for i,x in enumerate(r)]
            if min(left)<0:continue
            for tail in rec(left,[t for t in choices if s&t and (t>=s or not t>>k&1) and all(x or not t>>i&1 for i,x in enumerate(left))]):
                yield (s,)+tail
    return list(rec([3]*m,B))

def run(edges):
    m=len(edges)
    I=range(m)
    entry=engine(edges)
    if entry((),()): print("nonzero constant"); return
    rows=[[entry((i,),(j,)) for j in I] for i in I]
    B=[s for s in range(1,1<<m) if all(sum(x for j,x in enumerate(row) if s>>j&1)==0 for row in rows)]
    F=covers(m,B) if m<=12 else None
    print('m, first, covers',m,len(B),len(F) if F is not None else "skipped",flush=True)
    pairs=list(multisets(I,2))
    T={d:[(i,j,a) for i,j in pairs if (a:=entry(d,(i,j)))] for d in pairs}
    def pure(s,row):
        return sum(a for i,j,a in row if (s>>i)&(s>>j)&1)
    def mixed(s,t,row):
        return sum(a*(((s>>i)&(t>>j)&1)+(i!=j and ((s>>j)&(t>>i)&1))) for i,j,a in row)
    @lru_cache(None)
    def ok(s,t):return all(not mixed(s,t,row) for row in T.values())
    H=[s for s in B if all(not pure(s,row) for row in T.values())]
    print("pure",len(H),flush=True); print("compatible intersecting pairs",sum(ok(s,t) for s,t in multisets(H,2) if s&t),flush=True); G=covers(m,H)
    J=[f for f in G if all(ok(s,t) for n,s in enumerate(f) for t in f[:n])]
    print('pure supports, pure covers, both covers',len(H),len(G),len(J),H[:25],J[:3])
    print('conflict',next(((s,t,d,mixed(s,t,row)) for s in H for t in H if s&t and not ok(s,t) for d,row in T.items() if mixed(s,t,row)),None),flush=True)
    for f in G:
        if f not in J:
            print('mixed witness',f,next((s,t,d,mixed(s,t,row)) for n,s in enumerate(f) for t in f[:n] for d,row in T.items() if mixed(s,t,row)))
            break
    return [(s,t) for s,t in multisets(H,2) if s&t and ok(s,t)]
if __name__=='__main__':
    run([(i,j) for i in range(3) for j in range(3,6)])
    run(E)
