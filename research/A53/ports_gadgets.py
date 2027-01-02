"""Generate actual six-port witnesses. Read graph6 from nauty geng for optional expansion."""
from ports_closure import Pole, Counter, bits, permutations, product, norm
from functools import lru_cache
from pathlib import Path
import json
import sys

base=Path(__file__).resolve().parent
# A graph is [n, list of internal edge pairs, list of boundary endpoints].
# A negative boundary vertex stands for a free edge appearing twice.
def counts(p,g):
    n,edges,ports=g
    assert len(ports)==p.n
    assert all(0<=v<n and 0<=u<n and v!=u for u,v in edges)
    assert all(x<n for x in ports)
    assert all(c==2 for x,c in Counter(ports).items() if x<0)
    used=[0]*n
    deg=Counter(ports)
    for u,v in edges:deg.update((u,v))
    assert all(deg[v]==3 for v in range(n))
    out=[0]*len(p.words)
    for k,word in enumerate(p.words):
        fixed={}
        used[:]=[0]*n
        for v,c in zip(ports,word):
            if v<0:
                if fixed.setdefault(v,c)!=c: break
            else:
                if used[v]&(1<<c):break
                used[v]|=1<<c
        else:
            def visit(idx):
                if idx==len(edges):return 1
                key=None
                for j in range(idx,len(edges)):
                    u,v=edges[j]
                    d=7&~(used[u]|used[v])
                    if d==0:return 0
                    if key is None or d.bit_count()<key[0]:key=(d.bit_count(),j,d)
                    if key[0]==1:break
                _,j,d=key
                u,v=edges[j]
                edges[idx],edges[j]=edges[j],edges[idx]
                total=0
                for c in bits(d):
                    used[u]|=1<<c
                    used[v]|=1<<c
                    total+=visit(idx+1)
                    used[u]^=1<<c
                    used[v]^=1<<c
                edges[idx],edges[j]=edges[j],edges[idx]
                return total
            out[k]=visit(0)
    return out

def rel(p,g):
    return sum(1<<i for i,c in enumerate(counts(p,g)) if c)

def small(n):
    if n==2:yield [0,[],[-1,-1]]
    if n==3:yield [1,[],[0,0,0]]
    if n==4:
        yield [0,[],[-1,-1,-2,-2]]
        yield [2,[[0,1]],[0,0,1,1]]
    if n==5:
        yield [1,[],[0,0,0,-1,-1]]
        yield [3,[[0,1],[1,2]],[0,0,1,2,2]]
        yield [5,[[i,(i+1)%5] for i in range(5)],list(range(5))]
    if n==6:
        yield [0,[],[-1,-1,-2,-2,-3,-3]]
        yield [2,[[0,1]],[0,0,1,1,-1,-1]]
        yield [2,[],[0,0,0,1,1,1]]

def canonical(p,g):
    r=rel(p,g)
    m,j=min((p.act(r,a),j) for j,a in enumerate(p.sym))
    perm=list(permutations(range(p.n)))[j]
    return m,[g[0],g[1],[g[2][i] for i in perm]]

def readgraph(line):
    n=ord(line[0])-63
    assert n<=62
    pairs=[(i,j) for j in range(n) for i in range(j)]
    seq=''.join(format(ord(c)-63,'06b') for c in line[1:].strip())
    edges=[list(e) for e,b in zip(pairs,seq) if b=='1']
    deg=Counter(v for e in edges for v in e)
    return [n,edges,[i for i in range(n) for j in range(3-deg[i])]]

def generate():
    p=Pole(6)
    wanted=set(json.loads((base/'ports_min.json').read_text())['6'])
    reps={}
    for m in wanted:
        for i,a in enumerate(p.sym):
            reps.setdefault(p.act(m,a),(m,i))
    perms=list(permutations(range(6)))
    found={}
    def add(g):
        r=rel(p,g)
        if r not in reps:return
        m,j=reps[r]
        if m in found and found[m][0]<=g[0]:return
        perm=perms[j]
        gc=[g[0],g[1],[g[2][perm.index(i)] for i in range(6)]]
        assert rel(p,gc)==m
        found[m]=gc
        print('witness',len(found),hex(m),m.bit_count(),g[0],flush=True)
    for g in small(6):add(g)
    for line in sys.stdin:
        if line.strip():add(readgraph(line))
    (base/'ports_graphs.json').write_text(json.dumps(found))
if __name__=='__main__':generate()
