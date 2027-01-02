"""Exact four-colour search for D1. Python 3.10+ and python-sat. No sampling."""
import argparse
import json
import time
from itertools import combinations
from pysat.solvers import Solver

def cycle(n):
    return [(i,(i+1)%n) for i in range(n)]

def graph(name):
    if name=="K4":
        return list(combinations(range(4),2))
    if name=="K33":
        return [(i,j) for i in range(3) for j in range(3,6)]
    if name=="G8":
        return [(i,j) for i in range(2) for j in range(2,5)]+[(2,5),(3,6),(4,7),(5,6),(6,7),(7,5)]
    if name.startswith("M"):
        n=int(name[1:])
        assert n>=6 and n%2==0
        return cycle(n)+[(i,i+n//2) for i in range(n//2)]
    with open(name,encoding="utf-8-sig") as f:
        return list(map(tuple,json.load(f)))

def colours(E,ports=(),omit=None,q=4):
    # Parallel edges are distinct by their index. Work with masks of occupied colours.
    used=[0]*(1+max(max(e) for e in E+list(ports)))
    for v,c in ports: used[v]|=1<<c
    allowed=[((1<<q)-1) if omit is None else ((1<<q)-1)^(1<<omit[i]) for i in range(len(E))]
    z=[-1]*len(E)
    def extend(left):
        if not left:
            yield tuple(z)
            return
        best=q+1
        for i in left:
            a,b=E[i]
            d=allowed[i]&~(used[a]|used[b])
            n=d.bit_count()
            if not n: return
            if n<best:
                best,idx,mask=n,i,d
        a,b=E[idx]
        rest=[i for i in left if i!=idx]
        while mask:
            bit=mask&-mask
            mask-=bit
            used[a]|=bit
            used[b]|=bit
            z[idx]=bit.bit_length()-1
            yield from extend(rest)
            used[a]^=bit
            used[b]^=bit
    yield from extend(list(range(len(E))))

def verify(E,uv,omit):
    # Independent fixed-order recursion over the concrete 3-lists.
    neighbours=[[j for j in range(i) if set(e)&set(E[j])] for i,e in enumerate(E)]
    R=set()
    def rec(seq):
        i=len(seq)
        if i==len(E):
            S,T=[set(range(4))-{seq[j] for j,e in enumerate(E) if v in e} for v in uv]
            R.update((s,t) for s in S for t in T)
            return
        for c in range(4):
            if c!=omit[i] and all(seq[j]!=c for j in neighbours[i]):
                rec(seq+[c])
    rec([])
    return R

def run(name,root,case,cap):
    start=time.monotonic()
    H=graph(name)
    vertices={v for e in H for v in e}
    assert all(a!=b and min(a,b)>=0 for a,b in H)
    assert all(sum(v in e for e in H)==3 for v in vertices)
    seen={min(vertices)}
    for _ in vertices:
        for e in H:
            if seen.intersection(e): seen.update(e)
    assert seen==vertices
    tait=next(colours(H,q=3),None)
    assert tait is not None,"not Class-1"
    assert 0<=root<len(H)
    uv=H[root]
    E=H[:root]+H[root+1:]
    pairs=[(0,0),(1,2)] if case=="L" else [(0,1),(2,3)]
    record=dict(name=name,root=root,uv=uv,case=case,pairs=pairs)
    def lit(i,c): return 4*i+1+c
    n=0
    with Solver(name="g4") as sat:
        for i in range(len(E)):
            row=[lit(i,c) for c in range(4)]
            sat.add_clause(row)
            for a,b in combinations(row,2): sat.add_clause([-a,-b])
        # Every proper colouring that works for either requested pair must
        # be broken on at least one internal edge by its omitted colour.
        for a,b in pairs:
            for seq in colours(E,[(uv[0],a),(uv[1],b)]):
                if cap and n>=cap:
                    if sat.solve():
                        return dict(record,status="UNKNOWN",clauses=n)
                    return dict(record,status="UNSAT",clauses=n)
                sat.add_clause([lit(i,c) for i,c in enumerate(seq)])
                n+=1
        ok=sat.solve()
        record.update(clauses=n,seconds=round(time.monotonic()-start,3))
        if not ok: return dict(record,status="UNSAT")
        model=set(sat.get_model())
        omit=[next(c for c in range(4) if lit(i,c) in model) for i in range(len(E))]
    R=verify(E,uv,omit)
    assert not R.intersection(pairs)
    return dict(record,status="SAT" if R else "EMPTY_INTERIOR",H=H,tait=tait,E=E,
                lists=[[c for c in range(4) if c!=x] for x in omit],R=sorted(R))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("graphs",nargs="*",default=["K4","K33","G8"])
    p.add_argument("--root",type=int)
    p.add_argument("--case",choices=["L","X"])
    p.add_argument("--cap",type=int,default=0,help="optional colouring clause cap, 0 = unlimited")
    a=p.parse_args()
    for name in a.graphs:
        for root in ([a.root] if a.root is not None else range(len(graph(name)))):
            for case in ([a.case] if a.case else ["L","X"]):
                r=run(name,root,case,a.cap)
                print(json.dumps(r),flush=True)
                if r["status"] in ("SAT","EMPTY_INTERIOR"): raise SystemExit
