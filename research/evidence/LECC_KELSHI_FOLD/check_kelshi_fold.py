"""Python 3.11 standard library, run without -O. '4' is the reserved colour."""
from itertools import product, combinations
from collections import Counter, defaultdict

def label(b,c):
    return '*' if c in b else c

def turn(dom,ports):
    # e[i] goes from v[i] to v[i+1]. Cut just before v[0].
    reach={(c,c) for c in dom[-1]}
    for row,b in zip(dom,ports):
        reach={(s,c) for s,x in reach for c in row if label(b,x)!=label(b,c)}
    return reach

def diagonal_cost(dom,ports):
    # Nonnegative costs on a single traversal, keeping the cut colour.
    cost={(c,c):0 for c in dom[-1]+'-'}
    for row,b in zip(dom,ports):
        nxt={}
        for (s,x),old in cost.items():
            for y in row+'-':
                if x==y!='-':
                    continue
                val=old+int(y=='-')+int(bool(b) and set(b)=={x,y})
                if (s,y) not in nxt or nxt[s,y]>val:
                    nxt[s,y]=val
        cost=nxt
    return min(v for (s,x),v in cost.items() if s==x)

def supported(dom,ports):
    for i,b in enumerate(ports):
        X={label(b,c) for c in dom[i-1]}
        Y={label(b,c) for c in dom[i]}
        if any(not (Y-{x}) for x in X) or any(not (X-{y}) for y in Y):
            return False
    return True

def classification(dom,ports):
    # Assumes nonempty domains and both projections full.
    # Return 'open' if the two-class obstruction conditions fail.
    parts=[]
    for i,b in enumerate(ports):
        X={label(b,x) for x in dom[i-1]}
        Y={label(b,y) for y in dom[i]}
        if len(X)!=2 or X!=Y:
            return 'open'
        parts.append(X)
    for i,S in enumerate(dom):
        c,d=ports[i],ports[(i+1)%len(dom)]
        if any((label(c,x)==label(c,y)) != (label(d,x)==label(d,y))
               for x,y in combinations(S,2)):
            return 'open'
    x=label(ports[0],dom[-1][0])
    start=x
    for i,S in enumerate(dom):
        b=ports[i]
        other,=parts[i]-{x}
        choice=next(c for c in S if label(b,c)==other)
        x=label(ports[(i+1)%len(dom)],choice)
    return 'identity' if x==start else 'flip'

def all_cycle_costs(dom,ports):
    # Direct enumeration with blank cycle edges. At a blocked contact
    # choose a blank port. Trial data have no repeated vertex on a cycle.
    best=len(dom)*2
    witnesses=[]
    for z in product(*(s+'-' for s in dom)):
        cost=z.count('-')
        if cost>best:
            continue
        ends=[]
        for i,b in enumerate(ports):
            x,y=z[i-1],z[i]
            if x==y!='-':
                break
            if b:
                choices=''.join(c for c in b if c!=x and c!=y)
                ends.append(choices or '-')
                cost+=int(not choices)
            else:
                ends.append('4')
        else:
            if cost<best:
                best,witnesses=cost,[]
            if cost==best:
                witnesses.append((''.join(z),ends))
    return best,witnesses

def small_checks():
    cnt=Counter()
    raw=['12','13','23','123']
    Bs=['','12','13','23']
    for n in (2,4):
        for dom in product(raw, repeat=n):
            for ports in product(Bs, repeat=n):
                if not supported(dom,ports):
                    continue
                cls=classification(dom,ports)
                R=turn(dom,ports)
                assert any(x==y for x,y in R)==(cls!='flip')
                cnt[cls]+=1
    print('full projections:',dict(cnt))

# W has 8 vertices. Only e[0] lacks 4.
W=['123','134','134','234','234','124','124','124']
P=['234','234','124','124','124','134','134','134']
critical=[0,1,3,5]
others=[2,4,6,7]
C6=['124','124','134','134','124','124']
def graph():
    E,L,G=[],[],[]
    def add(u,v,l,g):
        E.append((u,v)); L.append(l); G.append(g)
    for side in range(2):
        for t,l in enumerate(W):
            add(8*side+t,8*side+(t+1)%8,l,1+(t+side)%2)
    for i,(p,q) in enumerate(zip(critical,others)):
        k=16+6*i
        for j,l in enumerate(C6):
            add(k+j,k+(j+1)%6,l,1+j%2)
        add(k,k+3,'123',0)
        for v,w in [(1,p),(4,p+8),(2,q),(5,q+8)]:
            add(k+v,w,P[w%8],0)
    return E,L,G

def normal(E,L,z):
    use=defaultdict(set)
    assert len(z)==len(E)==len(L)
    for (u,v),l,c in zip(E,L,z):
        assert c in l
        for w in (u,v):
            assert c not in use[w]
            use[w].add(c)

def three_connected_edges(E):
    for i,j in combinations(range(len(E)),2):
        adj=defaultdict(list)
        for k,(u,v) in enumerate(E):
            if k not in (i,j):
                adj[u].append(v);adj[v].append(u)
        seen={0}
        stack=[0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v);stack.append(v)
        assert len(seen)==40

def inside(i,mode):
    # Boundary colours on the two copies of W. Verify every pair.
    E,L,_=graph()
    ids=slice(16+11*i,27+11*i)
    Es,Ls=E[ids],L[ids]
    # Order inside one block: six cycle edges, d, 1p 4p' 2q 5q'.
    pins=(0,3,9,10) if mode==0 else (2,5,7,8)
    free=(7,8) if mode==0 else (9,10)
    out={}
    rows=[('4' if j in pins else l.replace('4','')) for j,l in enumerate(Ls)]
    for z in product(*rows):
        if len({(v,c) for f,c in zip(Es,z) for v in f}) != 2*len(Es):
            continue
        key=tuple(z[k] for k in free)
        out[key]=''.join(z)
    assert len(out)==4 and set(out)==set(product(*(rows[k] for k in free)))
    return out

def run():
    small_checks()
    E,L,G=graph()
    assert len(E)==60 and len(set(map(frozenset,E)))==60
    assert set(Counter(v for f in E for v in f).values())=={3}
    normal(E,['012']*60,''.join(map(str,G)))
    three_connected_edges(E)
    assert [k for k,g in enumerate(G) if g==0 and '4' not in L[k]]==[22,33,44,55]
    assert all(l not in (W[i-1],W[i]) for i,l in enumerate(P))
    assert [i for i,l in enumerate(W) if l!=W[i-1] or '4' not in l]==critical
    internal={(i,j):inside(i,j) for i in range(4) for j in (0,1)}
    modes=list(product((0,1),repeat=4))
    nsol=0
    for m in modes:
        active=[(p,q)[b] for p,q,b in zip(critical,others,m)]
        ports=[s.replace('4','') if i in active else '' for i,s in enumerate(P)]
        # For exact regret, allow 4 on an edge between activated vertices.
        dom=[l if i in active and (i+1)%8 in active else l.replace('4','')
             for i,l in enumerate(W)]
        short=[l.replace('4','') for l in W]
        assert supported(short,ports)
        assert supported(dom,ports)
        R=turn(dom,ports)
        cost,records=all_cycle_costs(dom,ports)
        assert cost==diagonal_cost(dom,ports)
        if m==(0,0,0,0):
            assert R=={('1','2'),('2','1')}
        if m==(1,0,0,0):
            assert R==set(product('12',repeat=2))
        assert any(x==y for x,y in R)==(cost==0)
        assert (classification(dom,ports)=='flip')==(cost==1)
        assert (classification(short,ports)=='flip')==(not any(m))
        assert cost==int(not any(m))
        if m in [(0,0,0,0),(1,0,0,0)]:
            print('modes',m,'turn',sorted(R),'total regret',cost*2)
        if cost:
            # Each copy needs one blank. With blank e0 only, no port is blank.
            assert any(z[0]=='-' and '-' not in eps for z,eps in records)
            continue
        nsol+=1
        z,ends=records[0]
        answer=z+z+''.join(internal[i,b][(ends[p][0],ends[p][0])]
                           for i,(b,p) in enumerate(zip(m,active)))
        normal(E,L,answer)
        if m==(1,0,0,0):
            print('witness',answer[:8],answer[8:16],*[answer[i:i+11] for i in range(16,60,11)])
    assert nsol==15
    print(nsol,'of 16 choices extend; OK')

if __name__=='__main__':
    run()
