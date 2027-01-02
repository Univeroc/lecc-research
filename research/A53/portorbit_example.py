"""Tait orbit and pairing tests. Edge (u,v,row,missing), symbols 0=x,1=y,2=z,3=a, root=-1."""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
from functools import lru_cache
from pathlib import Path
from random import Random
from sys import argv
I=range(3)
K=tuple(combinations(I,2))
N=range(4)
def DS(cols,absent):
    return tuple(tuple(sum(r==i and c==s for r,c in zip(cols,absent)) for s in N) for i in I)
def paths(E,sub):
    at=defaultdict(list)
    for e in sub:
        u,v=E[e][:2]
        at[u].append(e);at[v].append(e)
    done=set()
    for u in sorted(at,key=lambda v:len(at[v])):
        for e in at[u]:
            if e in done:continue
            seq=[];v=u
            while e not in done:
                done.add(e);seq.append(e)
                v=v^E[e][0]^E[e][1]
                if len(at[v])==1:break
                e=at[v][0]^at[v][1]^e
            yield seq,u,v
def canon(c):
    z=c[0];i=next(x for x in c if x!=z)
    return tuple(0 if x==z else 1 if x==i else 2 for x in c)
def orbit(E,check=True):
    c=[e[2] for e in E];missing=[e[3] for e in E]
    work=[canon(c)];seen=set()
    while work:
        r=work.pop()
        if r in seen:continue
        D=DS(r,missing)
        if check and (min(*D[0][:2],*D[1],*D[2])==0):return None
        seen.add(r)
        for ij in K:
            order=False;have=False
            for seq,u,v in paths(E,[e for e in range(len(E)) if r[e] in ij]):
                assert u==v and len(seq)%2==0
                if 0 in seq:
                    t=seq.index(0)
                    z=[r[e] for e in seq[t+1:]+seq[:t] if missing[e]==0]
                    order=len([i for i,j in zip(z,z[1:]) if i!=j])>=2
                else:
                    if len({r[e] for e in seq if missing[e]==0})==2:have=True
                    w=list(r)
                    for e in seq:w[e]=sum(ij)-r[e]
                    work.append(canon(w))
            if check and 0 in ij and not(order or have):return None
    return seen
def terminals(T,ij):
    vs=sorted({v for e in T for v in e[:2]})
    return tuple(v for v in vs if sum(v in e[:2] and e[2] in ij for e in T)==1)
def pairings(points):
    if not points:yield ();return
    for i in range(1,len(points)):
        for m in pairings(points[1:i]+points[i+1:]):yield ((points[0],points[i]),)+m
def tester(E):
    T=[e for e in E if e[3] in I]
    V=sorted({v for e in E for v in e[:2]})
    occ=[set(I)-{e[2] for e in T if v in e[:2]} for v in V]
    @lru_cache(None)
    def valid(ij,toggled,rootrow):
        for perm in permutations(I):
            if perm[rootrow]==2:continue
            used=[sum(1<<perm[c] for c in (occ[v]^set(ij) if v in toggled else occ[v])) for v in V]
            def rec(todo):
                if not todo:return []
                def dom(e):
                    u,v,_,d=e
                    return 15&~(used[u]|used[v]|(1<<d))
                e=min(todo,key=lambda e:dom(e).bit_count())
                u,v,_,d=e;sm=dom(e)
                if not sm:return
                rest=todo.copy();rest.remove(e)
                while sm:
                    t=sm&-sm;sm-=t;used[u]|=t;used[v]|=t
                    q=rec(rest)
                    if q is not None:return [(e,t.bit_length()-1)]+q
                    used[u]^=t;used[v]^=t
            w=rec(T)
            if w is not None:return perm,w
    def trial(ij,pairs,root):
        options=len(pairs)+int(root==-1)
        for m in range(1<<options):
            toggled=frozenset(v for s,p in enumerate(pairs) if (m>>s)&1 for v in p)
            r=(sum(ij) if root is not None and ((m>>(root%options))&1) else 0)
            ok=valid(ij,toggled,r)
            if ok:return m,ok
    return T,valid,trial
def compare(E,verbose=False):
    T,valid,trial=tester(E)
    if valid((0,1),frozenset(),0):return
    bad=[];good=[]
    for ij in K:
        ts=terminals(T,ij)
        ps=[];root=None
        for seq,u,v in paths(E,[e for e in range(len(E)) if E[e][2] in ij and E[e][3] not in I]):
            if 0 in seq:root=len(ps) if u!=v else -1
            if u!=v:ps.append((u,v))
        assert sorted(sum((list(p) for p in ps),[]))==list(ts)
        t=trial(ij,ps,root)
        if t:good.append((ij,ps,root,t))
    if not good:return
    for ij in K:
        ts=terminals(T,ij)
        fail=next(((m,r) for m in pairings(ts) for r in (range(-1,len(m)) if 0 in ij else [None]) if not trial(ij,m,r)),None)
        if fail is None:return
        bad.append((ij,fail))
    return good,bad
def mk(rng,B):
    src=Path(__file__).with_name('p0_b9_marked.out')
    cases=[]
    for s in src.read_text().splitlines():
        if not s.startswith('T '):continue
        _,info,k,*masks=s.split()
        if '0:14,0:14,' not in info:continue
        T=[]
        for i,e in enumerate(info.strip(',').split(',')):
            r,lab=map(int,e.split(':'))
            T.append((*[j for j,m in enumerate(masks) if int(m)&(1<<i)],r,{14:0,13:1,11:2}[lab]))
        cases.append((int(k),T))
    while True:
        k,T=rng.choice(cases)
        n=max(10,k+k%2)+rng.choice([0,2,2,4])
        E=list(T)
        for ix in range(B-9):
            r=rng.choice([0,1,2])
            V=[v for v in range(n) if not any(v in e[:2] and r==e[2] for e in E)]
            if len(V)<2:break
            u,v=rng.sample(V,2)
            E.append((u,v,r,rng.choice([2,2,0,1])))
        if len(E)!=B:continue
        for r in range(3):
            V=[v for v in range(n) if not any(v in e[:2] and r==e[2] for e in E)]
            if r==0 and len(V)<2:break
            rng.shuffle(V)
            if r==0:E.insert(0,(V.pop(),V.pop(),0,-1))
            E.extend((u,v,r,3) for u,v in zip(V[::2],V[1::2]))
        if len(E)!=3*n//2:continue
        def connected(T,n):
            seen={T[0][0]}
            while True:
                l=len(seen)
                for u,v,*_ in T:
                    if u in seen or v in seen:seen.update([u,v])
                if len(seen)==l:return l==n
        if not connected(E,n):continue
        if not connected(E[1:B+1],len({v for e in E[1:B+1] for v in e[:2]})):continue
        yield E
def search(B):
    rng=Random(3367+B)
    cnt=0
    for i,E in enumerate(mk(rng,B)):
        if i%5000==0:print('at',i,cnt,flush=True)
        if i>=100000:break
        o=orbit(E)
        if o:
            cnt+=1
            found=compare(E)
            if found and allrows(E)==o:
                print('FOUND',B,i,cnt,len(o),flush=True)
                print(E)
                print(*found,sep='\n')
                return

def allrows(E):
    used=[set() for v in range(max(max(x[:2]) for x in E)+1)]
    def walk(s,r):
        if s==len(E):
            yield tuple(r)
            return
        u,v,*_=E[s]
        for i in set(range(min(3,max(r,default=-1)+2)))-used[u]-used[v]:
            used[u].add(i);used[v].add(i)
            yield from walk(s+1,r+[i])
            used[u].remove(i);used[v].remove(i)
    return set(walk(0,[]))

ex10=[(6,8,0,-1),(0,1,0,1),(2,3,0,0),(4,5,0,0),(0,6,1,2),(7,8,1,1),(2,9,1,0),(2,6,2,2),(0,1,2,1),(4,7,2,0),(5,3,1,0),(7,9,0,3),(4,1,1,3),(8,3,2,3),(9,5,2,3)]
ex11=[(11,7,0,-1),(0,1,0,1),(2,3,0,0),(4,5,0,0),(0,6,1,2),(4,7,1,1),(2,8,1,0),(2,6,2,2),(0,1,2,1),(4,5,2,0),(10,7,2,1),(10,8,0,0),(9,6,0,3),(3,9,1,3),(11,10,1,3),(1,5,1,3),(9,11,2,3),(3,8,2,3)]
def extend(E):
    u,v,_,_=E[0]
    n=max(max(e[:2]) for e in E)+1
    a,b,c,d=range(n,n+4)
    return [(c,d,0,-1)]+E[1:]+[(u,a,0,3),(v,b,0,3),(a,c,1,3),(b,d,1,3),(a,d,2,3),(b,c,2,3)]
def sat(E,blocked):
    from pysat.solvers import Solver
    occur=defaultdict(list)
    with Solver(name='g3') as g:
        for i,(u,v,row,missing) in enumerate(E):
            cs=({0,1} if missing==-1 else set(N)-{missing})-blocked[u]-blocked[v]
            options=[1+4*i+c for c in cs]
            g.add_clause(options)
            for p,q in combinations(options,2):g.add_clause([-p,-q])
            for c in cs:
                for w in (u,v):occur[w,c].append(1+4*i+c)
        for vals in occur.values():
            for p,q in combinations(vals,2):g.add_clause([-p,-q])
        if not g.solve():return None
        model=set(g.get_model())
        return [next(c for c in N if 1+4*i+c in model) for i in range(len(E))]
def checksat(E,result):
    T=[e for e in E if e[3] in I]
    w=sat(E,defaultdict(set))
    assert w is not None and w[0] in (0,1)
    used=defaultdict(set)
    for (u,v,row,miss),c in zip(E,w):
        assert c!=miss and u!=v
        for p in (u,v):
            assert c not in used[p]
            used[p].add(c)
    good,bad=result
    nchecks=0
    for ij,(pairs,root) in bad:
        for flips in product([False,True],repeat=len(pairs)+int(root==-1)):
            switch={v for active,p in zip(flips,pairs) if active for v in p}
            for perm in permutations(I):
                if perm[ij[1] if root is not None and flips[root] else 0]==2:continue
                blocked=defaultdict(set)
                for u,v,row,miss in E:
                    if miss in I:continue
                    for a in (u,v):
                        z=ij[1-ij.index(row)] if a in switch and row in ij else row
                        blocked[a].add(perm[z])
                assert sat(T,blocked) is None
                nchecks+=1
    return w,nchecks
def check():
    for B,E,expected in [(10,ex10,6),(11,ex11,4)]:
        for k in range(3):
            assert all(sorted(e[2] for e in E if v in e[:2])==[0,1,2] for v in range(2*len(E)//3))
            assert sum(e[3] in I for e in E)==B
            o=orbit(E)
            assert o and len(o)==expected*(2**k) and o==allrows(E)
            result=compare(E)
            assert result
            good,bad=result
            if k==0:signature=([x[0] for x in good],bad)
            assert signature==([x[0] for x in good],bad)
            Ds={DS(c,[e[3] for e in E]) for c in o}
            print('B, expansions, ordinary rows, D count:',B,k,len(o),len(Ds))
            w,count=checksat(E,result)
            if k==0:
                print('D:',sorted(Ds))
                print('good row pairs, bad inputs:',signature)
                print('SAT solution:',w,'UNSAT bad cases:',count)
            E=extend(E)
if __name__=='__main__':search(int(argv[1])) if len(argv)>1 else check()
