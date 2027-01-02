"""Search for shores that trap every 212 starting solution. See report."""
import ctypes as ct
from itertools import combinations,chain
from pysat.solvers import Solver
from pathlib import Path
import sys,json,time
C=ct.CDLL(str(Path(__file__).resolve().with_name('oracle.dll')))
u=ct.c_uint
def seek(n,ends,q,cap=36,stop=0):
    m=len(ends)//2
    assert n<=31 and m==3*(n-1)//2 and 4<=q<=15
    C.init(n,(u*(2*m))(*ends))
    out=(u*(m*cap))()
    info=(u*2)()
    D=(u*m)()
    pf=(u*m)()
    colors=range(q)
    E=list(zip(ends[::2],ends[1::2]))
    inc=[[e for e,p in enumerate(E) if v in p] for v in range(n)]
    X=[[e*q+c+1 for c in colors] for e in range(m)]
    Y=[[e*q+c+1+m*q for c in colors] for e in range(m)]
    t=[1,0,1]
    trials=loose=tight=swaps=0
    with Solver(name='m22') as solver:
        add=solver.add_clause
        for e,(i,j) in enumerate(E):
            for s in combinations(X[e],q-2):add(list(s))
            for s in combinations(X[e],4):add([-a for a in s])
            add(Y[e])
            for r,s in combinations(Y[e],2):add([-r,-s])
            for c in colors:
                add([-Y[e][c],X[e][c]])
                if any(v<3 and (c>2 or c==t[v]) for v in (i,j)):add([-Y[e][c]])
                # Pick a 212 witness maximizing the number of external colors used.
                if c>=3:add([-X[e][c]]+Y[e][3:]+[Y[f][c] for f in inc[i]+inc[j] if f!=e])
                # External colors used on the witness appear first in index order.
                if c>3:add([-Y[e][c]]+[Y[f][c-1] for f in range(e)])
        for es in inc:
            for e,f in combinations(es,2):
                for c in colors:add([-Y[e][c],-Y[f][c]])
        # A port-path with no second edge cannot be swapped.
        for v in range(3):
            for e in inc[v]:
                w=sum(E[e])-v
                add([-X[e][t[v]]]+[Y[f][t[v]] for f in inc[w] if f!=e])
        lookup=[[[-X[e][c] for c in colors if z>>c&1] for z in range(1<<q)] for e in range(m)]
        while solver.solve():
            trials+=1
            mod=solver.get_model()
            for e in range(m):
                D[e]=sum(1<<c for c in colors if mod[X[e][c]-1]>0)
                pf[e]=next(1<<c for c in colors if mod[Y[e][c]-1]>0)
            rows=C.check(D,pf,out,cap,info)
            loose+=info[0];tight+=info[1];swaps+=rows-info[0]
            if not rows:
                return [trials,loose,tight,swaps],list(D)
            for k in range(rows):
                add(list(chain.from_iterable(lookup[e][out[k*m+e]] for e in range(m))))
            if stop and trials>=stop:
                return [trials,loose,tight,swaps],'timeout'
    return [trials,loose,tight,swaps],None
if __name__=='__main__':
    path,q,*rest=sys.argv[1:]
    start,end,step,stop,cap=map(int,(rest+['0','100000000','1','0','36'][len(rest):]))
    t0=time.perf_counter()
    for i,line in enumerate(open(path)):
        if i>=end:break
        if i<start or (i-start)%step:continue
        n,*ends=map(int,line.split())
        stats,w=seek(n,ends,int(q),cap,stop)
        print(json.dumps([i,stats,w,round(time.perf_counter()-t0,3)]),flush=True)
        if isinstance(w,list):break

