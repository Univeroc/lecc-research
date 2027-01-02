import pickle
from testH import *
D=pickle.load(open('united','rb'))
def find(C,rs):
 T=list(product(*C))
 def simple(t):
    return len(set(t)),sum(sum(c in L for L in C) for c in t)
 for scheme in [lambda t:len(set(t)),simple,lambda t:(len(set(t)),tuple(sorted(sum(c in L for L in C) for c in t))),lambda t:t]:
    tp=sorted(set(map(scheme,T)))
    groups=[[i for i,t in enumerate(T) if scheme(t)==k] for k in tp]
    x=[sum(1<<i for i in g) for g in groups]
    vecs=set(tuple(2*(m&w).bit_count()-w.bit_count() for w in x) for m in rs)
    from ortools.sat.python import cp_model as cp
    p=cp.CpModel();a=[p.new_int_var(1,16,'') for _ in tp]
    for v in vecs:p.add(sum(w*u for w,u in zip(a,v))>=1)
    p.minimize(sum(w*len(g) for w,g in zip(a,groups)))
    solver=cp.CpSolver();solver.parameters.num_workers=1
    if solver.solve(p) in (cp.OPTIMAL,cp.FEASIBLE):
      wts=[solver.value(w) for w in a]
      print(tp,wts,min(sum(w*u for w,u in zip(wts,v)) for v in vecs));break
for c,rs in D.items():
 if min(t.bit_count() for t in rs)<14:
    print(c,end=' ');find(c,rs)
