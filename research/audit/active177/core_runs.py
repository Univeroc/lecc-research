"""Search for a universal split in which each monochromatic path is centered at a matching edge."""
from core_test import goel,stars,pref,check,checkgraph
from itertools import product,combinations
def cycles(E,r):
    st=stars(E); M={v:next(i for i in a if E[i][3]==r) for v,a in st.items()}
    F=[];seen=set()
    for v in st:
        if v in seen:continue
        u=v;seq=[];a=-1
        while u not in seen:
            seen.add(u)
            b=next(i for i in st[u] if i not in (M[u],a))
            seq.append((u,b))
            a=b
            u=E[b][0]+E[b][1]-u
        assert u==v and len(seq)%2==0
        F.append(seq)
    return M,F
def find(E,j,r,mode='free'):
    from pysat.solvers import Solver
    from pysat.formula import IDPool
    p=pref(E,j)
    M,F=cycles(E,r)
    ids=IDPool()
    g=lambda e:ids.id(('g',e))
    out=lambda v,e:ids.id(('o',v,e))
    start=lambda e,v:ids.id(('tail',e,v))
    s=Solver(name='g4')
    for v in M:
        if mode=='match':
            s.add_clause([(1 if p[M[v]] else -1)*g(M[v])])
    for c in F:
        for z,(v,e) in enumerate(c):
            d=c[z-1][1]
            for x in [1,-1]:
                s.add_clause([x*out(v,d),x*out(v,e)])
            for a in [e,d]:
                for x in [1,-1]:
                    s.add_clause([-out(v,a),x*g(a),x*g(M[v])])
                u=E[a][0]+E[a][1]-v
                for x in [1,-1]:
                    s.add_clause([x*out(v,a),x*out(u,a)])
    for v,ii in stars(E).items():
        for e in ii:
            u=E[e][0]+E[e][1]-v
            s.add_clause([start(e,v),start(e,u)])
            s.add_clause([start(e,v),(1 if p[e] else -1)*g(e)])
            for l in ii:
                if e>=l:continue
                for x in [1,-1]:
                    s.add_clause([x*g(e),x*g(l),-start(e,v),-start(l,v)])
    if s.solve():
        assign=set(s.get_model());t=[int(g(e) in assign) for e in range(len(E))]
        check(E,j,t)
        return ''.join(map(str,t))
    return None
if __name__=='__main__':
    for n in (42,92):
        E=goel(n)
        for j in (1,2,3):
            for r in (0,1,2):
                for mode in ['match','free']:
                    z=find(E,j,r,mode)
                    print(n,j,r,mode,z,flush=True)
                    if z:break
