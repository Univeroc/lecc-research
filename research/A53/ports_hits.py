"""Necessary conditions for a minimal rooted obstruction. 0-based state ids."""
from ports_hits_core import Pole,bits,core,models
from pysat.solvers import Solver
from pysat.card import CardEnc

def clauses(p,R,i,bound,ext=True,ins=True):
    # index 1..31 external good, 32..62 exterior ordinary E, 63..93 internal S
    n=31
    c=[[32+i],[63+i]]
    for j in range(n):
        c.append([-1-j,-63-j])
    l=93
    for offset,on in [(32,ext),(63,ins)]:
        if not on:continue
        for j,req in enumerate(p.req):
            for r in req:
                a=[-offset-j]
                for m in r:
                    l+=1
                    a.append(l)
                    for k in bits(m):c.append([-l,offset+k])
                c.append(a)
    for m in sorted(R):
        l+=1
        c.append([-l]+[j+1 for j in bits(m)])
        for j in bits(m):c.append([l,-32-j])
    c+=CardEnc.atmost(list(range(1,32)),bound=bound,top_id=l).clauses
    return c

def run(p,R,i,ext=True,ins=True,upto=16):
    for b in range(1,upto+1):
        c=clauses(p,R,i,b,ext,ins)
        with Solver(name='g4',bootstrap_with=c) as s:
            if not s.solve():continue
            x=s.get_model()
            G,E,S=(sum(1<<j for j in range(31) if x[k+j]>0) for k in (0,31,62))
            assert (E&S)>>i&1 and not S&G and all(not (m&E) or m&G for m in R)
            assert (not ext or core(p,E)==E) and (not ins or core(p,S)==S)
            print(i,b,*(hex(y) for y in (G,E,S)),flush=True)
            return b,G,E,S
    print(i,'>',upto,flush=True)
if __name__=='__main__':
    p=Pole(6)
    for limit in [6,12]:
        R=models(p,limit)
        print(limit,len(R),flush=True)
        for i in [0,1,8]:run(p,R,i)
