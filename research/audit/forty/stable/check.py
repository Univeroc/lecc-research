"""Python 3 + z3-solver. Run with -B. No random seed needed."""
import sys,re
from pathlib import Path
from itertools import product,permutations
from collections import Counter
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base))
from verify_threshold_split import exact

def largest(E,R,forbidden=()):
    V=set(R)
    active=V-set(forbidden)
    history=[]
    while active:
        # Each crossing edge gets a new private leaf.
        ids=[i for i,(u,v) in enumerate(E) if u in active or v in active]
        pos={e:i for i,e in enumerate(ids)}
        G=[]; P={v:[pos[e] for e in R[v]] for v in active}
        for i in ids:
            ends=[]
            for v in E[i]:
                if v in active: ends.append(v)
                else:
                    leaf=len(V)+i
                    P[leaf]=[pos[i]]
                    ends.append(leaf)
            G.append(tuple(ends))
        ans,bad=exact(G,P,[1]*len(G))
        if bad is not None:
            v=bad[0][0]
            assert v in active
            history.append(('half',v))
            active.remove(v)
        else:
            M={ids[i] for i,x in enumerate(ans) if x and set(G[i])<=active}
            gone=active-{v for i in M for v in E[i]}
            if not gone:
                return M,history
            history.append(('free/leaf',tuple(sorted(gone))))
            active-=gone
    return set(),history

def check(E,R,forbidden=()):
    M,tr=largest(E,R,forbidden)
    cov=lambda I:{v for i in I for v in E[i]}
    sol=[]
    def enum(i,I,U):
        if i==len(E):
            for j,(a,b) in enumerate(E):
                if j not in I and (a in U or b in U):
                    if not any(I.intersection(R[v][:R[v].index(j)]) for v in (a,b)):return
            sol.append(I)
            return
        enum(i+1,I,U)
        if not U.intersection(E[i]) and not set(forbidden).intersection(E[i]):
            enum(i+1,I|{i},U.union(E[i]))
    enum(0,set(),set())
    assert M in sol and cov(M)==set().union(*(cov(I) for I in sol)),(E,R,sol,M,tr)
    return len(sol)-1,len(M),tr

def run():
    ncase=0
    for complete,n in [([(i,j) for i in range(4) for j in range(i)],4), ([(0,1)]*2+[(0,2),(1,2)],3)]:
        for mask in range(1<<len(complete)):
            E=[e for i,e in enumerate(complete) if mask>>i&1]
            for rr in product(*(permutations(i for i,e in enumerate(E) if v in e) for v in range(n))):
                R=dict(enumerate(rr))
                check(E,R)
                ncase+=1
    print('small',ncase)
    E=[(0,1),(0,1),(0,2),(1,2)]
    n=0
    for rr in product(*(permutations(i for i,e in enumerate(E) if v in e) for v in range(3))):
        for mask in range(8):
            check(E,dict(enumerate(rr)),[v for v in range(3) if mask>>v&1])
            n+=1
    print('forbidden',n)
    s=(base.parent/'STRIKE_TASK_02_RESULT.md').read_text(encoding='utf-8-sig')
    t=re.findall(r'^\| \d+ \| ([0-9a-d]{2}) \| (\d{3}) \| \d{3} \|',s,re.M)
    rings=re.findall(r'^\| [A-F] \| `([0-9a-d]{14})` \|',s,re.M)
    assert len(t)==21 and len(rings)==6
    for q in rings:
        for ring in (q,q[::-1]):
            row=[]
            for c in '1234':
                E=[tuple(int(x,16) for x in pair) for pair,L in t if c in L]
                def order(v):
                    j=ring.index(format(v,'x'))
                    def rank(i):
                        w=sum(E[i])-v
                        return 0 if w==int(ring[(j+1)%14],16) else 2 if w==int(ring[j-1],16) else 1
                    return sorted((i for i,e in enumerate(E) if v in e),key=rank)
                R={v:order(v) for v in range(14)}
                count,m,tr=check(E,R)
                if ring==rings[0] and c in '12': print(c,tr)
                row.append((count,m))
            print(ring,row)
    for n in (3,5,11,21):
        # 0,1,2 make a cyclic triangle. A single path leaves vertex 0.
        E=[(0,1),(1,2),(2,0)]+[(0 if i==3 else i-1,i) for i in range(3,n)]
        R={0:[0,2]+([3] if n>3 else []),1:[1,0],2:[2,1]}
        R.update({i:[i]+([i+1] if i+1<n else []) for i in range(3,n)})
        mm,hist=largest(E,R)
        assert not mm
        print('tail',n,len(hist))
if __name__=='__main__':run()
