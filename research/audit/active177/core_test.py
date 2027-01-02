"""Four-colour tests. Graphs from Goel, Preference splits v1, §§allranksfour,allparts."""
from itertools import product,combinations
from collections import defaultdict
from pathlib import Path
import json
def goel(n):
    assert n in (42,92)
    E=[]
    sites=defaultdict(list)
    def edge(u,v,h,r):
        E.append([u,v,h,r]);return len(E)-1
    def att(k,b,e): sites[k,b].append(e)
    def tri(a,b,c,h,i,j,k):
        edge(a,b,h,k);edge(a,c,h,j);edge(b,c,h,i)
    for i in (1,2,3):
        j,k=i%3+1,(i+1)%3+1
        x=[f'X{i}{t}' for t in range(3)]
        tri(*x,j,0,1,2)
        for t in range(3):
            w=f'W{i}{t}'
            edge(x[t],w,j,t)
            h=0 if t==0 else i
            att(j,1,edge(w,None,h,(t+1)%3))
            att(k,0,edge(w,None,h,(t+2)%3))
        d=edge(None,None,j,0)
        att(j,6,d);att(k,7,d)
    if n==92:
        for c in (1,2,3,0):
            i=c or 1
            j,k=i%3+1,(i+1)%3+1
            y=f'Y{c}'
            b=4 if c else 2
            for t in [1,2]:
                a,bb,z=[f'{ch}{c}{t}' for ch in 'ABZ']
                tri(a,bb,z,j,3-t,0,t)
                edge(z,y,j,t)
                att(k,b,edge(a,None,c,3-t))
                att(k,b,edge(bb,None,c,0))
            att(j,b+1,edge(y,None,j,0))
            if not c:
                e=edge(None,None,j,0)
                att(j,3,e);att(k,3,e)
    for h in [1,2,3]:
        q=[]
        for b in range(8):
            s=sorted(sites[h,b],key=lambda e:E[e][3])
            if len(s)==4:s=[s[0],s[2],s[3],s[1]]
            q+=s
        r=1
        for z,e in enumerate(q):
            v=f'R{h}.{z}'
            E[e][E[e][:2].index(None)]=v
            r=3-r-E[e][3]
            assert r in [0,1,2]
            edge(v,f'R{h}.{(z+1)%len(q)}',h,r)
        assert r==1
    labels={}
    for e in E:
        for j in range(2):
            assert e[j] is not None
            e[j]=labels.setdefault(e[j],len(labels))
    assert len(labels)==n
    checkgraph(E)
    return E
def stars(E):
    st=defaultdict(list)
    for i,(a,b,_,_) in enumerate(E):
        st[a].append(i);st[b].append(i)
    return st
def checkgraph(E):
    st=stars(E)
    for v,a in st.items():
        assert len(a)==3 and {E[i][3] for i in a}==set(range(3))
    assert all(a!=b and h in range(4) for a,b,h,r in E)
def pref(E,j):return [int(h in (0,j)) for a,b,h,r in E] # 0 = use {0,j}
def check(E,j,g):
    checkgraph(E)
    p=pref(E,j);st=stars(E);t=[-1]*len(E)
    assert len(g)==len(E) and set(g)<={0,1}
    for u,a in st.items():assert {g[i] for i in a}=={0,1}
    components=[]
    for i in range(len(E)):
        if t[i]>=0:continue
        t[i]=0;comp=[i]
        for k in comp:
            for v in E[k][:2]:
                for l in st[v]:
                    if k==l or g[k]!=g[l]: continue
                    if t[l]==-1:t[l]=1-t[k];comp.append(l)
                    else:assert t[l]!=t[k]
        changed=[l for l in comp if p[l]!=g[l]]
        assert len(changed)<=1
        col=[c for c in range(4) if int(c not in (0,j))==g[i]]
        if changed:
            x=changed[0]
            if col[t[x]]==E[x][2]:col.reverse()
        for l in comp:t[l]=col[t[l]]
        components.append((len(comp),len(changed)))
    assert all(t[i]!=e[2] for i,e in enumerate(E))
    assert all(len({t[i] for i in a})==3 for a in st.values())
    return t,components
def solver(E,j,mode='orient'):
    from pysat.solvers import Solver
    from pysat.formula import IDPool
    p=pref(E,j); st=stars(E)
    pool=IDPool();var=lambda *a:pool.id(a)
    s=Solver(name='g4')
    for k in range(len(E)):
        if mode=='orient':
            s.add_clause([var(k,0),var(k,1),var(k,2)])
            for x,y in combinations(range(3),2):s.add_clause([-var(k,x),-var(k,y)])
        b=var(k,'g')
        a=var(k,2)
        for x in [0,1]:
            s.add_clause([b if p[k]^x else -b,a if not x else -a])
    for v,ii in st.items():
        for x in [1,-1]:s.add_clause([x*var(k,'g') for k in ii])
        for k,l in combinations(ii,2):
            for x in [1,-1]:
                dg=[x*var(k,'g'),x*var(l,'g')]
                for y in [1,-1]:
                    s.add_clause(dg+[y*var(k,'bit'),y*var(l,'bit')])
                if mode=='orient':
                    for aa in [E[k][:2].index(v),2]:
                        for bb in [E[l][:2].index(v),2]:
                            s.add_clause(dg+[-var(k,aa),-var(l,bb)])
    while s.solve():
        m=set(s.get_model()); g=[int(var(k,'g') in m) for k in range(len(E))]
        bad=0
        for i in range(len(E)):
            if p[i]==g[i]:continue
            for v in E[i][:2]:
                a=i;path=[i]
                while True:
                    opts=[k for k in st[v] if k!=a and g[k]==g[i]]
                    if not opts or opts[0]==i:break
                    a=opts[0];path.append(a)
                    if g[a]!=p[a]:
                        bad+=1
                        s.add_clause([(-1 if g[i] else 1)*var(k,'g') for k in path])
                        break
                    v=E[a][0]+E[a][1]-v
        if not bad:
            check(E,j,g);s.delete();return g
        assert mode!='orient'
    s.delete()
    return None
if __name__=='__main__':
    for n in [42,92]:
        E=goel(n)
        for j in [1,2,3]:
            for mode in ['orient','any']:
                g=solver(E,j,mode)
                print(n,j,mode,''.join(map(str,g)) if g else 'none',flush=True)
                if g:break
