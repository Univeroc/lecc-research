"""Construct Goel's 42/92-vertex examples. Work entirely with ordinary row labels,
genuine lists and group preferences. No precomputed list colouring is an input."""
from itertools import combinations
from collections import defaultdict
from pathlib import Path
import json
from pysat.solvers import Solver
import networkx as nx

def goel(n):
    assert n in [42,92]
    edges=[]; rings={j:[[] for _ in range(6)] for j in range(1,4)}
    def ad(x,y,d,r):
        edges.append((x,y,d,r%3))
    def port(j,b,row):
        a=rings[j][b]; v=f'R{j}.{b}.{len(a)}'
        a.append((v,row%3)); return v
    def triangle(t,d,rows):
        for r in range(3): ad(t[(r+1)%3],t[(r+2)%3],d,rows[r])
    for i,j,k in [(1,2,3),(2,3,1),(3,1,2)]:
        x=[f'x{i}.{t}' for t in range(3)]
        triangle(x,j,[0,1,2])
        for t in range(3):
            w=f'w{i}.{t}'
            ad(x[t],w,j,t)
            d=i if t else 0
            ad(w,port(j,1,t+1),d,t+1)
            ad(w,port(k,0,t+2),d,t+2)
        # Unrestricted ring attachment first: D_i uses colour k.
        ad(port(j,5,0),port(k,4,0),j,0)
    if n==92:
        for c,i,j,k in [(1,1,2,3),(2,2,3,1),(3,3,1,2),(0,1,2,3)]:
            y=f'y{c}'; group=2 if c==0 else 3
            for t in (1,2):
                a,b,z=(f'{r}{c}.{t}' for r in 'abz')
                triangle([a,b,z],j,[3-t,0,t])
                ad(z,y,j,t)
                ad(a,port(k,group,3-t),c,3-t)
                ad(b,port(k,group,0),c,0)
            ad(y,port(j,group,0),j,0)
            if not c: ad(port(j,group,0),port(k,group,0),j,0)
    for h,blocks in rings.items():
        seq=[]
        for b,A in enumerate(blocks):
            if b<2:
                A.sort(key=lambda e:e[1]); assert [r for v,r in A]==[0,1,2]
            elif b in (2,3) and A:
                rows=[0,0] if len(A)==2 else [0,1,2,0,0]
                st=A[:]; A=[]
                for row in rows:
                    e=next(e for e in st if e[1]==row); st.remove(e); A.append(e)
                assert not st
            seq.extend(A)
        prev=1
        for ix,(v,s) in enumerate(seq):
            assert prev!=s
            nxt=3-s-prev
            ad(v,seq[(ix+1)%len(seq)][0],h,nxt)
            prev=nxt
        assert prev==1
    inc=defaultdict(list)
    for e,(u,v,d,r) in enumerate(edges): inc[u].append(e); inc[v].append(e)
    assert len(edges)*2==n*3 and len(inc)==n
    g=nx.Graph((u,v) for u,v,d,r in edges)
    assert nx.is_connected(g) and len(g.edges)==len(edges)
    for v,es in inc.items():
        es.sort(key=lambda e:edges[e][3])
        assert [edges[e][3] for e in es]==[0,1,2]
    for c in range(4):
        h=nx.Graph((u,v) for u,v,d,r in edges if d!=c)
        assert nx.is_connected(h) and sum(nx.triangles(h).values())>0
    return edges,inc

def shell(n,P,mode='cyclic',full=False):
    edges,inc=goel(n)
    m=len(edges); groups=[set(P),set(range(4))-set(P)]
    L={(e,b):groups[b]-{r[2]} for e,r in enumerate(edges) for b in (0,1)}
    def x(e,b): return e+1 if b else -e-1
    clauses=[]; nv=m; pairs={}; out=defaultdict(list)
    def var():
        nonlocal nv
        nv+=1; return nv
    for v,es in inc.items():
        s=var()
        if mode=='fixed': clauses.append([s])
        for i,e in enumerate(es):
            f=es[(i+1)%3]
            a=s if mode in ['cyclic','fixed'] else var()
            pairs[v,e,f]=a; pairs[v,f,e]=-a
            out[e].append((f,a)); out[f].append((e,-a))
        if mode=='linear':
            signs=[pairs[v,es[i],es[(i+1)%3]] for i in range(3)]
            clauses.extend((signs,[-a for a in signs]))
    for e in range(m):
        assert len(out[e])==4
        for trip in combinations(out[e],3):
            clauses.append([-a for f,a in trip])
        for b in (0,1):
            li=L[e,b]
            for used in combinations([(f,a) for f,a in out[e] if full or li & L[f,b]],len(li)):
                clauses.append([-x(e,b)]+[-x(f,b) for f,a in used]+[-a for f,a in used])
    # First try only preserving the child overlap bound.
    with Solver(name='g3',bootstrap_with=clauses) as sol:
        if not sol.solve(): return 'no split',None
        if min(map(len,groups))!=2: return 'split',None
        for v,es in inc.items():
            for b in (0,1):
                sol.add_clause([-x(e,b) for e in es])
        cuts=0
        while sol.solve():
            model=set(sol.get_model()); branch=[int(e+1 in model) for e in range(m)]
            bad=[]; coloring={}
            # Child conflict graph uses selected lists. Connected components
            # are paths with <=1 singleton, or cycles with only full pairs.
            H=nx.Graph(); H.add_nodes_from(range(m))
            for v,es in inc.items():
                for e,f in combinations(es,2):
                    if branch[e]==branch[f] and (full or L[e,branch[e]] & L[f,branch[f]]): H.add_edge(e,f)
            for comp in nx.connected_components(H):
                h=H.subgraph(comp); assert max(dict(h.degree()).values())<=2
                singles=[e for e in comp if len(L[e,branch[e]])==1]
                assert len(singles)<=1
                if not nx.is_bipartite(h):
                    assert not singles and len(comp)%2
                    bad.append([-x(e,branch[e]) for e in comp]); continue
                start=singles[0] if singles else min(comp)
                coloring[start]=min(L[start,branch[start]])
                for e,f in nx.bfs_edges(h,start):
                    coloring[f]=min(L[f,branch[f]]-{coloring[e]})
            if bad:
                for c in bad: sol.add_clause(c); cuts+=1
                continue
            charges={v:[sum(pairs[v,e,f] in model for f in es if f!=e) for e in es] for v,es in inc.items()}
            signs={v:[int(pairs[v,es[i],es[(i+1)%3]] in model) for i in range(3)] for v,es in inc.items()}
            assert all(sum(a in model for f,a in out[e])==2 for e in range(m))
            assert all(sum(a in model and branch[e]==branch[f] and (full or bool(L[e,branch[e]] & L[f,branch[f]])) for f,a in out[e])<len(L[e,branch[e]]) for e in range(m))
            for v,es in inc.items():
                assert len({coloring[e] for e in es})==3
                assert all(coloring[e] in L[e,branch[e]] for e in es)
            return ('solved',sum(a==[1,1,1] for a in charges.values()),cuts),dict(edges=edges,group0=P,branch=branch,signs=signs,color=[coloring[e] for e in range(m)])
        return 'split only',None

if __name__=='__main__':
    data={}
    for n in (42,92):
        for mode in ('linear','fixed','cyclic','any'):
            for i in (1,2,3):
                outcome,result=shell(n,[0,i],mode)
                print(n,mode,i,outcome,flush=True)
                if mode=='cyclic':
                    strong,certificate=shell(n,[0,i],mode,True)
                    assert certificate and result
                    data[n,i]=certificate
                    print(n,'cyclic full',i,strong,flush=True)
        for c in range(4):
            print(n,'linear singleton',c,shell(n,[c],'linear')[0],flush=True)
    Path(__file__).with_name('pref_goel_witness.json').write_text(json.dumps({str(key):value for key,value in data.items()},separators=(',',':')))

