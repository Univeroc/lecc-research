from scores import *
from ortools.sat.python import cp_model as cp
for c in list(d)[::-1]:
    if list(c)!=sorted(c):continue
    allw=[weight(c,t) for t in product(*c)]
    vals=[]
    for w in [[1]*27,allw]:
        p=cp.CpModel();a=[p.new_bool_var('') for _ in range(27)]
        for m in d[c]:p.add_bool_or([a[i] for i in range(27) if m>>i&1])
        p.minimize(sum(x*y for x,y in zip(a,w)))
        s=cp.CpSolver();s.parameters.num_workers=1
        if s.solve(p)==cp.OPTIMAL:vals.append(round(s.objective_value))
    print(c,vals,sum(allw))
