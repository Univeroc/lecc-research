"""Exact checks of the punctured graph polynomial. Python standard library."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
import random

@lru_cache(None)
def alt(k):
    return {p:(-1)**sum(a>b for a,b in combinations(p,2)) for p in permutations(range(k))}

def clean(d):
    return {k:v for k,v in d.items() if v}

def poly_at(p,x):
    return sum(c*prod(y**e for y,e in zip(x,a)) for a,c in p.items())

def moment(L):
    k=len(L)
    assert k==len(set(L))
    h=[1]+[0]*(k-1)
    for x in L:
        for j in range(1,k):
            h[j]+=x*h[j-1]
    return [0]*(k-1)+h

def graph(E,r):
    slots=defaultdict(list)
    for i,(u,v) in enumerate(E):
        assert u!=v
        slots[u].append(i)
        slots[v].append(i)
    k=len(slots[r])
    assert k>0 and all(len(a)==k for a in slots.values())
    ports=slots.pop(r)
    inside=[i for i in range(len(E)) if i not in ports]
    return slots,ports,inside

def boundary(E,r,L,raise_once=None):
    """Expand each vertex determinant. Keep exponents along the frontier.
    raise_once=e extracts the coefficient at t_e^k and t_f^(k-1) elsewhere.
    raise_once=-1 is the homogeneous leading part."""
    slots,ports,inside=graph(E,r)
    k=len(ports)
    if raise_once is None:
        M={e:moment(L[e]) for e in inside}
    else:
        M={e:[int(i==k-1+(e==raise_once)) for i in range(2*k-1)] for e in inside}
    live={():1}
    seen=set()
    old=[]
    while slots:
        v=min(slots,key=lambda x:(-len(seen.intersection(slots[x])),len(set(ports).intersection(slots[x])),x))
        loc=slots.pop(v)
        past=[(old.index(e),j,M[e]) for j,e in enumerate(loc) if e in seen]
        seen.symmetric_difference_update(loc)
        new=sorted(seen)
        which=[old.index(e) if e in old else len(old)+loc.index(e) for e in new]
        nxt=defaultdict(int)
        for state,value in live.items():
            for p,s in alt(k).items():
                c=s*value
                for i,j,h in past:
                    c*=h[state[i]+p[j]]
                    if not c:break
                if c:
                    full=state+p
                    nxt[tuple(full[i] for i in which)]+=c
        old,live=new,clean(nxt)
    assert old==ports
    return live

def direct(E,r,L):
    """Independently enumerate proper interior assignments via the actual lists.
    Multiply univariate and same-vertex port factors directly, with exact fractions."""
    slots,ports,inside=graph(E,r)
    used={v:set() for v in slots}
    k=len(ports)
    out=defaultdict(Fraction)
    x={}
    def rec(d,den):
        if d!=len(inside):
            e=inside[d]
            u,v=E[e]
            for c in L[e]:
                if c in used[u] or c in used[v]:continue
                x[e]=c
                used[u].add(c)
                used[v].add(c)
                rec(d+1,den*prod(c-z for z in L[e] if z!=c))
                used[u].remove(c)
                used[v].remove(c)
                del x[e]
            return
        num=1
        terms={(0,)*k:1}
        for a in slots.values():
            for e,f in combinations(a,2):
                if e in x and f in x:
                    num*=x[f]-x[e]
                    continue
                nxt=defaultdict(int)
                for g,s in ((f,1),(e,-1)):
                    for b,t in terms.items():
                        if g in x:
                            nxt[b]+=s*x[g]*t
                        else:
                            u=list(b)
                            u[ports.index(g)]+=1
                            nxt[tuple(u)]+=s*t
                terms=clean(nxt)
        weight=Fraction(num,den)
        for a,c in terms.items():
            out[a]+=weight*c
    rec(0,1)
    return clean(out)

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

def times_k(p,q,k):
    out=defaultdict(int)
    for a,u in p.items():
        for b,v in q.items():
            c=plus(a,b)
            if max(c)<k:out[c]+=u*v
    return clean(out)

def eliminate(p,basis):
    p=p.copy()
    while p and min(p) in basis:
        t=min(p)
        z=p[t]
        for b,u in basis[t].items():
            p[b]=p.get(b,0)-z*u
            if not p[b]:del p[b]
    return p

@lru_cache(None)
def span(k):
    basis={}
    for p in product(*(range(i+1) for i in range(k))):
        low={tuple(x-y for x,y in zip(a,p)):u for a,u in alt(k).items() if all(x>=y for x,y in zip(a,p))}
        b=eliminate(low,basis)
        assert b
        t=min(b)
        basis[t]={c:Fraction(u,b[t]) for c,u in b.items()}
    return basis

def check(E,r,L,slow=False):
    slots,ports,inside=graph(E,r)
    k=len(ports)
    q=boundary(E,r,L)
    assert not eliminate(q,span(k))
    if slow:assert q==direct(E,r,L)
    if q:
        d=max(map(sum,q))
        top={a:b for a,b in q.items() if sum(a)==d}
        assert times_k(top,alt(k),k)
    if k==3:
        a=q.get((0,1,2),0)
        for p,s in alt(k).items():assert q.get(p,0)==s*a
        u=[q.get(tuple(int(i==j) for i in range(3)),0) for j in range(3)]
        b=[q.get(tuple(2*int(i==j) for i in range(3)),0) for j in range(3)]
        assert sum(b)==sum(u)==0
        for j in range(3):assert q.get(tuple(int(i!=j) for i in range(3)),0)==b[j]
    return q

def pairs(s):
    return [tuple(map(int,t)) for t in s.split()]

K4=list(combinations(range(4),2))
K33=list(product(range(3),range(3,6)))
G8=pairs('01 02 03 12 14 25 36 37 46 47 56 57')
N10=pairs('01 02 03 12 14 25 34 36 47 58 59 68 69 78 79')

def expand(E,v):
    """Replace a cubic vertex by K_2,3 retaining the ordering of old edges."""
    z=1+max(max(e) for e in E)
    t=iter((v,z,z+1))
    return [tuple(next(t) if x==v else x for x in e) for e in E]+list(product((v,z,z+1),(z+2,z+3)))

def lead_free(q,j):
    t=max(a[j] for a in q)
    return {a[:j]+a[j+1:]:v for a,v in q.items() if a[j]==t}

def leading_trim(q):
    if not q:return
    k=len(next(iter(q)))
    assert not eliminate(q,span(k))
    if k>1:
        for i in range(k):leading_trim(lead_free(q,i))

def extended(t):
    E=K4
    for i in range(1,t+1):E=expand(E,i)
    return E

def trilinear():
    """Each of the three K2,3 pieces has zero degree-3 term.
    Hence only one raised moment in each block can contribute.  Test all 216."""
    E=extended(3)
    assert not boundary(K33,0,{},-1)
    for h in range(6):
        q=boundary(K33,0,{},3+h)
        row=[q.get(tuple(2*int(i==j) for i in range(3)),0) for j in range(3)]
        assert row==[(-1)**(h//3)*(1-3*int(i==h%3)) for i in range(3)]
    for j,k,l in product(range(6),repeat=3):
        L={e:(1,2,3) for e in range(3,len(E))}
        for i,b in enumerate((j,k,l)):L[6*(i+1)+b]=(1,2,4)
        c=3*(1-3*int((j//2-k//2+l//2)%3==0))*(-1)**(j+k+l)
        assert boundary(E,0,L)=={(0,0,0):c}
    print('three blocks: 216 nonzero choices including both hub signs')

def run():
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    rng=random.Random(73)
    for t in range(4):
        E=extended(t)
        inside=graph(E,0)[2]
        L={e:(1,2,3) for e in inside}
        for i in range(t):L[6*(i+1)]=(1,2,4)
        q=check(E,0,L,True)
        leading_trim(q)
        assert max(map(sum,q))==3-t
        if t>=2:
            assert all(not boundary(E,0,{},e) for e in inside+[-1])
        if t==2:assert q=={(1,0,0):3,(0,1,0):-3}
        if t==3:assert q=={(0,0,0):-6}
        print('expanded K4',t,'blocks, Q =',sorted(q.items()))
    for E in (K33,G8,N10):
        inside=graph(E,0)[2]
        assert not check(E,0,{e:(1,2,3) for e in inside},True)
        L={e:tuple(rng.sample(range(1,7),3)) for e in inside}
        q=check(E,0,L,True)
        print('random cubic instance', len(E),'edges, terms',len(q))
        leading_trim(q)
    for k in (4,5,6):
        E=K4+[(0,1),(2,3)]*(k-3)
        L={e:tuple(rng.sample(range(1,k+4),k)) for e in graph(E,0)[2]}
        q=check(E,0,L,k<=5)
        leading_trim(q)
        print('parallel-edge example k =',k,'terms',len(q))
    trilinear()
    print('all checks passed')

if __name__=="__main__":
    run()