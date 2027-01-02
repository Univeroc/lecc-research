"""Enumerate all pointed inclusion-minimal Kempe-consistent sets modulo port relabelling."""
from ports_closure import Pole, bits, Counter
from pysat.solvers import Solver
import json
from pathlib import Path

def core(p,m):
    old=None
    while m!=old:
        old=m
        for i in bits(old):
            if any(not any(t&m==t for t in r) for r in p.req[i]):
                m ^= 1<<i
    return m

def minimal_anchors(p,m):
    assert core(p,m)==m
    a=m
    for i in bits(m):
        a &= ~core(p,m^(1<<i))
        if not a:break
    return a

def cover(p):
    n=len(p.words)
    seen={}
    reps={i for i in range(n) if min(g[i] for g in p.sym)==1<<i}
    with Solver(name='g4') as solver:
        j=n*2
        solver.add_clause([n+i+1 for i in sorted(reps)])
        for i in range(n):
            solver.add_clause([-(n+i+1),i+1])
            if i not in reps:solver.add_clause([-(n+i+1)])
            for r in p.req[i]:
                ws=[]
                for t in r:
                    j+=1
                    ws.append(j)
                    for k in bits(t):
                        solver.add_clause([-j,k+1])
                solver.add_clause([-(i+1)]+ws)
        while solver.solve():
            model=solver.get_model()
            m=sum(1<<i for i in range(n) if model[i]>0)
            i=next(i for i in range(n) if model[n+i]>0)
            assert core(p,m)==m
            for k in bits(m):
                if k!=i and (m>>k)&1:
                    r=core(p,m^(1<<k))
                    if r&(1<<i):m=r
            assert minimal_anchors(p,m)&(1<<i)
            m=p.canonical(m)
            assert m not in seen
            anchor=minimal_anchors(p,m)
            seen[m]=anchor
            blocked=set()
            for g in p.sym:
                b=p.act(m,g)
                for k in bits(p.act(anchor,g)):
                    if k not in reps or (b,k) in blocked:continue
                    blocked.add((b,k))
                    solver.add_clause([-(n+k+1)]+[-(a+1) for a in bits(b) if a!=k])
            if len(seen)%100==0:print('count',len(seen), flush=True)
    return sorted(seen,key=lambda x:(x.bit_count(),x))

if __name__=='__main__':
    data={}
    for n in range(2,7):
        p=Pole(n)
        ms=cover(p)
        data[n]=ms
        print(n,len(p.words),len(ms),Counter(m.bit_count() for m in ms),flush=True)
        if n<6:assert ms==p.shapes()
    with open(Path(__file__).with_name("ports_min.json"),"w") as f:json.dump(data,f)
