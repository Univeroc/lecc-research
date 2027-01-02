"""Unbounded palette search, 212 starts, P-P swaps and outer greedy extension."""
import ctypes as ct
from itertools import combinations,chain
from pysat.solvers import Solver
from pathlib import Path
import sys,json,time
from extend import improve
C=ct.CDLL(str(Path(__file__).resolve().with_name('peel.dll')))
u=ct.c_uint
def seek(n,ends,cap=30,stop=0):
    m=len(ends)//2
    assert n<=21 and m==3*(n-1)//2
    C.init(n,(u*(2*m))(*ends))
    out=(u*(m*cap))()
    info=(u*2)()
    D=(u*m)()
    pf=(u*m)()
    E=list(zip(ends[::2],ends[1::2]))
    inc=[[e for e,p in enumerate(E) if v in p] for v in range(n)]
    X=[[10*e+c+1 for c in range(3)] for e in range(m)]
    Y=[[10*e+c+4 for c in range(4)] for e in range(m)]
    U=[[10*e+c+8 for c in range(3)] for e in range(m)]
    t=[1,0,1]
    trials=loose=tight=swaps=0
    with Solver(name='m22') as solver:
        add=solver.add_clause
        lookup=[]
        for e,(i,j) in enumerate(E):
            add(Y[e])
            for r,s in combinations(Y[e],2):add([-r,-s])
            for c in range(4):
                add([-Y[e][c], X[e][c] if c<3 else U[e][0]])
                if any(v<3 and (c==3 or c==t[v]) for v in (i,j)):add([-Y[e][c]])
            neighbors=sorted(set(inc[i]+inc[j])-{e})
            for k in range(1,4):
                z=U[e][k-1]
                # z iff at least k of the three P colors are absent.
                for ss in combinations(X[e],k):add([z,*ss])
                for ss in combinations(X[e],4-k):add([-z]+[-r for r in ss])
                # If a P-colored witness edge could use a fresh external color, improve it.
                for ss in combinations(neighbors,max(0,len(neighbors)-k+1)):
                    add([-z,Y[e][3]]+[Y[f][3] for f in ss])
            lookup.append({**{z:[-X[e][c] for c in range(3) if z>>c&1] for z in range(1,8)},
                           8:[-U[e][0]],16:[-U[e][1]],32:[-U[e][2]],128:[-Y[e][3]]})
        for es in inc:
            for e,f in combinations(es,2):
                for c in range(3):add([-Y[e][c],-Y[f][c]])
        for v in range(3):
            for e in inc[v]:
                w=sum(E[e])-v
                add([-X[e][t[v]]]+[Y[f][t[v]] for f in inc[w] if f!=e])
        while solver.solve():
            trials+=1
            mod=solver.get_model()
            for e in range(m):
                D[e]=sum(1<<c for c in range(3) if mod[X[e][c]-1]>0)
                pf[e]=next(1<<c for c in range(4) if mod[Y[e][c]-1]>0)
            rows=C.check(D,pf,out,cap,info)
            loose+=info[0];tight+=info[1];swaps+=rows-info[0]
            if not rows:
                improved=False
                for clause in improve(E,D,pf,U,Y):
                    assert all(mod[abs(z)-1]!=z for z in clause)
                    add(clause)
                    improved=True
                if improved:continue
                return [trials,loose,tight,swaps],[list(D),list(pf)]
            for k in range(rows):
                add(list(chain.from_iterable(lookup[e][out[k*m+e]] for e in range(m))))
            if stop and trials>=stop:
                return [trials,loose,tight,swaps],'timeout'
    return [trials,loose,tight,swaps],None
if __name__=='__main__':
    path,*rest=sys.argv[1:]
    start,end,step,stop,cap=map(int,(rest+['0','100000000','1','0','30'][len(rest):]))
    t0=time.perf_counter()
    for i,line in enumerate(open(path)):
        if i>=end:break
        if i<start or (i-start)%step:continue
        n,*ends=map(int,line.split())
        stats,w=seek(n,ends,cap,stop)
        print(json.dumps([i,stats,w,round(time.perf_counter()-t0,3)]),flush=True)
