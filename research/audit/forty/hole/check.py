import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
import check_hole_50 as D
E=D.G
Q=[D.near]
A={D.near:{}}
for s in Q:
    h=s.index(-1)
    for a in E[h][2]:
        Z=[i for i in D.adj[h] if s[i]==a]
        assert Z
        if len(Z)==1:
            j=Z[0]
            t=list(s)
            t[h],t[j]=a,-1
            t=tuple(t)
            A[s][t]=a
            if t not in A:
                A[t]={}
                Q.append(t)
F={s:{} for s in Q if len(A[s])==3}
def tag(s,t):
    i,j=s.index(-1),t.index(-1)
    v,=set(E[i][:2])&set(E[j][:2])
    f,=D.inc[v]-{i,j}
    return s[f]
for s in F:
    for t in A[s]:
        p,q=s,t
        w=tag(p,q)
        H=[s.index(-1),q.index(-1)]
        while q not in F:
            u,=set(A[q])-{p}
            p,q=q,u
            assert tag(p,q)==w
            H.append(q.index(-1))
        assert s!=q and q not in F[s]
        assert set(H)=={i for i in range(len(s)) if s[i]!=q[i]}
        assert len(set(H))==len(H)
        assert all((a==w)==(b==w) for a,b in zip(s,q))
        F[s][q]=(w,H)
    assert len(set(x[0] for x in F[s].values()))==3
T=0
for s in F:
    for q in F[s]:
        for r in F[s].keys()&F[q].keys():
            assert r.index(-1) in F[s][q][1][1:-1]
            T+=1
print(len(A),len(F),sum(map(len,F.values()))//2,T//6)
print(Counter(len(H)-1 for s in F for w,H in F[s].values()))
print(Counter(next(iter(set(range(4))-{w for w,H in F[s].values()})) for s in F))
