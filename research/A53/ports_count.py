"""Necessary multiplicity tests for six ports. Rational Farkas witnesses checked separately."""
from ports_closure import Pole,bits,Counter
from itertools import combinations
import json
from pathlib import Path

def system(p,m):
    # Unknowns = weights of six-active switching cubes. For C words, free nonnegative counts.
    assert p.n==6
    A,B,C=[[i for i in bits(m) if len(set(p.words[i]))==j] for j in (1,2,3)]
    cubes=sorted({t for i in A+B for r in p.req[i] for t in r if t.bit_count()==4 and t&m==t})
    columns=cubes+[1<<i for i in C]
    rows=[]
    for i in bits(m):
        rows.append(([int((c>>i)&1) for c in columns],1))
    for e in combinations(range(6),2):
        present=[i for i in B+C if {j for j,col in enumerate(p.words[i]) if col==p.words[i][e[0]]}==set(e)]
        for i in present:
            rows.append(([sum(1 for k in present if (c>>k)&1)-2*((c>>i)&1) for c in columns],0))
    return rows

def screen(p,m):
    import numpy as np
    from scipy.optimize import linprog
    from fractions import Fraction
    from math import lcm
    rows=system(p,m)
    mat=np.array([r for r,b in rows])
    b=np.array([b for r,b in rows])
    res=linprog(np.ones(len(b)), A_ub=mat.T,b_ub=np.zeros(mat.shape[1]),A_eq=[b],b_eq=[1], method="highs")
    if res.status==2:return None
    assert res.success
    y=[Fraction(float(x)).limit_denominator(1000000) for x in res.x]
    d=lcm(*(t.denominator for t in y))
    w=[int(t*d) for t in y]
    verify(p,m,w)
    return w

def verify(p,m,w):
    rows=system(p,m)
    assert len(w)==len(rows) and all(isinstance(t,int) and t>=0 for t in w)
    assert sum(t*b for t,(r,b) in zip(w,rows))>0
    assert all(sum(t*k for t,k in zip(w,col))<=0 for col in zip(*(r for r,b in rows)))

if __name__=='__main__':
    src=Path(__file__).resolve().parent
    ms=json.loads((src/'ports_min.json').read_text())['6']
    p=Pole(6)
    bad={m:y for m in ms if (y:=screen(p,m)) is not None}
    print('excluded',len(bad),Counter(m.bit_count() for m in bad))
    print('other',len(ms)-len(bad),Counter(m.bit_count() for m in ms if m not in bad))
    (src/'ports_cert.json').write_text(json.dumps(bad))
