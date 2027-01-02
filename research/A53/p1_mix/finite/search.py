"""SAT pruning for P1, testing all 212 starts against legal Kempe escapes."""
from itertools import combinations,product,permutations
from collections import Counter
from time import perf_counter
from pysat.solvers import Solver
import sys,json
# Vertices 0,1,2 are the ordered ports. Colors 0,1,2 encode printed 1,2,3.
# Directly reconstruct F, then independently check that every learned
# obstruction uses an actual successful coloring.
def expansion(w):
    for a,b,c in product((0,1,3),(0,1,3),(0,2,3)):
        if len({a,b,c})==3 and w[0] not in (a,c) and w[1] not in (a,b) and w[2] not in (b,c):return True
    return False
F={w for w in product(range(3),repeat=3) if not expansion(w)}
assert {''.join(str(c+1) for c in w) for w in F}==set("113 121 123 212 223 311 321 322 323".split())
def guard(A,inc):
    assert all(len({A[i] for i in J})==len(J) for J in inc)
    assert any(w not in F for w in product(*(set(range(3))-{A[e] for e in inc[v]} for v in range(3))))

def pairs(U):
    if not U:yield ();return
    for j in range(1,len(U)):
        for R in pairs(U[1:j]+U[j+1:]):
            yield ((U[0],U[j]),)+R
def canonical(E,n):
    adj=[[] for _ in range(n)]
    for i,j in E:adj[i].append(j);adj[j].append(i)
    best=None
    for P in [(0,1,2),(2,1,0)]:
        labels=list(P)+[3]*(n-3)
        while True:
            sig=[(labels[v],tuple(sorted(labels[w] for w in adj[v]))) for v in range(n)]
            ids={z:i for i,z in enumerate(sorted(set(sig)))}
            new=[ids[z] for z in sig]
            if labels==new:break
            labels=new
        groups=[[i for i in range(n) if labels[i]==c] for c in sorted(set(labels))]
        for choices in product(*(permutations(group) for group in groups)):
            h=[0]*n
            for j,v in enumerate(k for g in choices for k in g):h[v]=j
            key=tuple(sorted((min(h[i],h[j]),max(h[i],h[j])) for i,j in E))
            if best is None or key<best:best=key
    return best

def graphs(n):
    assert n>=5 and n%2==1
    ms=[list(pairs(tuple(i for i in range(n) if i!=k))) for k in range(3)]
    seen=set()
    for a in ms[0]:
        if a[0] not in ((1,2),(1,3)):continue
        if a[0]==(1,3) and a[1]!=(2,4):continue
        if a[1:]!=next(pairs(tuple(i for i in range(2,n) if i!=a[0][1]))):continue
        for b,c in product(*ms[1:]):
            E=tuple(sorted(a+b+c))

            S={0}
            for _ in range(n):
                for i,j in E:
                    if i in S or j in S:S.update((i,j))
            if len(S)!=n:continue
            key=canonical(E,n)
            if key in seen:continue
            seen.add(key)
            yield E
def search(n,E,q):
    m=len(E); U=range(q); bits=tuple(1<<c for c in U)
    # color variables x(e,c) indicate inclusion of c in the static list.
    x=[[e*q+c+1 for c in U] for e in range(m)]
    # y(e,c) indicates selection in one tight 212 witness.
    y=[[e*q+c+1+m*q for c in U] for e in range(m)]
    inc=[[e for e in range(m) if i in E[e]] for i in range(n)]
    target=[1,0,1]
    with Solver(name='cadical195') as s:
        add=s.add_clause
        for e,(i,j) in enumerate(E):
            for X in combinations(x[e],4):add([-z for z in X])
            for X in combinations(x[e],q-2):add(list(X))
            add(y[e])
            for a,b in combinations(y[e],2):add([-a,-b])
            for c in U:
                add([-y[e][c],x[e][c]])
                if any(t<3 and (c>=3 or c==target[t]) for t in (i,j)):add([-y[e][c]])
        for I in inc:
            for e,f in combinations(I,2):
                for c in U:add([-y[e][c],-y[f][c]])
        stats=Counter()
        def starts(M):
            use=[2,1,2]+[0]*(n-3)
            cur=[None]*m
            def rec(left):
                if not left:
                    yield tuple(cur)
                    return
                arg=None; k=q+1
                for e in left:
                    i,j=E[e]
                    avail=M[e]&~(use[i]|use[j]); num=avail.bit_count()
                    if num<k:
                        if not num:return
                        arg=e; k=num; avail0=avail
                i,j=E[arg];rem=[e for e in left if e!=arg]
                while avail0:
                    d=avail0&-avail0;avail0-=d
                    use[i]|=d;use[j]|=d;cur[arg]=d.bit_length()-1
                    yield from rec(rem)
                    use[i]^=d;use[j]^=d
            return rec(range(m))
        def escapes(A):
            # paths from a port endpoint with target (the port's missing color) and other P color
            for v in range(3):
                for e in inc[v]:
                    color=target[v]
                    u=v;f=e;need=[]
                    while True:
                        need.append(x[f][color])
                        color,Aprev=A[f],color
                        u=sum(E[f])-u
                        f=next((j for j in inc[u] if A[j]==Aprev),None)
                        if f is None:break
                    if u>=3 or u>v:yield need
        while s.solve():
            model=s.get_model()
            M=[sum(bits[c] for c,z in enumerate(X) if model[z-1]>0) for X in x]
            caught=False
            stats['trials']+=1
            for A in starts(M):
                basecl=[-x[e][c] for e,c in enumerate(A)]
                if any(c>=3 and min(E[e])<3 for e,c in enumerate(A)):
                    guard(A,inc)
                    stats['loose_212']+=1;add(basecl);caught=True
                else:
                    for T in escapes(A):
                        if all(model[z-1]>0 for z in T):
                            B=list(A)
                            for z in T:
                                e,d=divmod(z-1,q); B[e]=d
                            guard(B,inc)
                            stats['kempe']+=1
                            add(basecl+[-z for z in T]);caught=True
            if not caught:
                return dict(stats),[''.join(str(c+1) for c in U if L&bits[c]) for L in M]
        return dict(stats),None
if __name__=='__main__':
    n,q=map(int,sys.argv[1:3])
    limit=int(sys.argv[3]) if len(sys.argv)>3 else None
    start=perf_counter()
    total=Counter(); count=0; infeasible=0; hit=False
    for i,E in enumerate(graphs(n)):
        if i==limit:break
        T,M=search(n,E,q)
        count+=1; total.update(T); infeasible+=int(not T)
        print(json.dumps(dict(i=i,E=E,stats=T,solution=M)),flush=True)
        if M:
            hit=True;break
    print(json.dumps(dict(n=n,q=q,limit=limit,graphs=count,initial_unsat=infeasible,stats=dict(total),survivor=hit,seconds=round(perf_counter()-start,3))),flush=True)
