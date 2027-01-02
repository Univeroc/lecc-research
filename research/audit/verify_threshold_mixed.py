"""Mixed preferences on ordinary three-row graphs. Independent edge identities."""
from itertools import product
from random import Random
from verify_threshold_cuts import incidence, pieces, verify, random_graph


def plan(G, F, D, reverse=False):
    S=incidence(G)
    E=set(range(len(G)))
    assert all(len(s)==3 and len(D.intersection(s))==1 and 0<len(F.intersection(s))<3 for s in S.values())
    # The side with two incident edges owns the vertex. m is its minority link.
    minor={}
    for v,s in S.items():
        side=F if len(F.intersection(s))==1 else E-F
        minor[v]=next(iter(side.intersection(s)))
    families=[F,E-F]
    circles=[]
    paths=[]
    odd=set()
    for H in families:
        for V,C,ring in pieces(G,H):
            if ring:
                if len(C)%2:
                    circles.append(C)
                    odd.update(V)
            else:
                ends=[v for v in V if minor[v] in C]
                assert len(ends)==2
                paths.append((ends,C))
    mate={v:sum(G[minor[v]])-v for v in odd if minor[v] in D}
    U=set(mate)
    I=odd-U
    # Variable v in I represents an endpoint enabled at its own vertex.
    # Variable v in W represents the immediate neighbour of a U vertex.
    W={w for v,w in mate.items() if minor[w]!=minor[v]}
    assert W.isdisjoint(odd)
    nodes=I|W
    adj={v:[] for v in nodes}
    tags=set()
    def tie(a,sgn,b,sgn2):
        # (a,sgn) is z_a for + and 1-z_a for -.
        # Here both literals are required to sum to one.
        assert (a,sgn) not in tags and (b,sgn2) not in tags
        assert a!=b
        tags.update(((a,sgn),(b,sgn2)))
        diff=int(sgn==sgn2)
        adj[a].append((b,diff))
        adj[b].append((a,diff))
    for C in circles:
        assert D.intersection(C)
        for f in D.intersection(C):
            x,y=G[f]
            tie(x,False,y,False)
    def literal(v):
        if v in nodes:return (v,True)
        if v in U and mate[v] in W:return (mate[v],False)
    for ends,C in paths:
        a,b=map(literal,ends)
        if a and b:tie(*a,*b)
    z={}
    for v in sorted(nodes):
        if v in z:continue
        z[v]=int(reverse)
        queue=[v]
        for x in queue:
            for w,d in adj[x]:
                if w not in z:
                    z[w]=z[x]^d
                    queue.append(w)
                assert z[w]==(z[x]^d)
    cut=set()
    for C in circles:
        allowed=[]
        for f in C:
            x,y=G[f]
            if (z.get(x)==1 and (y in U or z.get(y)==1)) or (z.get(y)==1 and x in U):
                allowed.append(f)
        assert allowed
        cut.add(allowed[-1 if reverse else 0])
    marked={x for f in cut for x in G[f]}
    ret=set()
    for v in marked&U:
        w=mate[v]
        if w in marked or (w in W and z[w]==1):
            ret.add(minor[v])
    assert all(len(ret.intersection(C))<=1 for ends,C in paths)
    assert not cut&ret
    assert ret<=D
    assert all(len(ret.intersection(s))<=1 for s in S.values())
    X=F^cut^ret
    verify(G,F,X)
    desc=(len(cut),len(ret),int(any(len(C)>1 and any(f in ret for f in C) for ends,C in paths)),
          int(any(len(C)>1 and len(ret.intersection(C))==2 for ends,C in paths)),
          int(bool(F&ret and ret-F)),int(bool(F&cut and cut-F)))
    return desc,X


def mixed(G,F):
    return all(0<len(F.intersection(s))<3 for s in incidence(G).values())


def generate(G):
    # Enumerate the preferences by the edges of the first two rows,
    # using the two endpoint constraints to complete the third.
    S=incidence(G)
    n=len(G)*2//3
    for bits in product((0,1),repeat=n):
        L=[e for e in range(n) if bits[e]]
        opts=[]
        for e in range(n,len(G)):
            good=[]
            for x in (0,1):
                if all(0 < x+sum(bits[i] for i in S[v] if i<n)<3 for v in G[e]):
                    good.append(x)
            if not good:
                break
            opts.append(good)
        else:
            for R in product(*opts):
                yield set(L)|{n+i for i,j in enumerate(R) if j}


def test():
    rng=Random(12345)
    samples=[
        [(0,1)]*3,
        [(0,1),(2,3),(0,1),(2,3),(0,2),(1,3)],
        [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)],
        [(2,4),(0,3),(1,5),(2,5),(0,1),(3,4),(0,5),(2,3),(1,4)],
        [(0,3),(1,4),(2,5),(0,4),(1,5),(2,3),(0,5),(1,3),(2,4)],
    ]
    for G in samples:
        n=len(G)//3
        count=0
        used=0
        allsets=set()
        for F in generate(G):
            assert mixed(G,F)
            allsets.add(frozenset(F))
            for i in range(3):
                D=set(range(n*i,n*(i+1)))
                for r in (False,True):
                    out,X=plan(G,F,D,r)
                    count+=1
                    used+=int(out[0]>0)
        assert allsets=={frozenset(F) for mask in range(1<<len(G))
                         if mixed(G,F:={j for j in range(len(G)) if mask>>j & 1})}
        print("example",G,"mixed tables",len(allsets),"calls",count,"with cuts",used,flush=True)
    total=[0]*6
    count=0
    records={}
    for n in (6,8,10,12,14,16,18,20,24,30):
        for _ in range(300):
            G=random_graph(rng,n)
            S=incidence(G)
            # Start with a perfect matching and locally exchange valid bits.
            F=set(range(n))
            for _ in range(rng.randint(1,n*3)):
                f=rng.randrange(len(G))
                Z=F^{f}
                if all(0<len(Z.intersection(S[v]))<3 for v in G[f]):
                    F=Z
            if rng.randrange(2):
                F=set(range(len(G)))-F
            for j in range(3):
                D=set(range(j*(n//2),(j+1)*(n//2)))
                for r in (False,True):
                    out,X=plan(G,F,D,r)
                    for i,a in enumerate(out):
                        if a and i not in records:
                            records[i]=[G,sorted(F),sorted(D),r,sorted(X)]
                        total[i]+=int(bool(a))
                    count+=1
    print("seed",12345,"runs",count,"features",total,flush=True)
    for i in [2,3,4,5]:
        print("example",i,records.get(i),flush=True)



def expand(G, pref, i):
    """Replace each monochromatic vertex by a triangle of the other preference."""
    S=incidence(G)
    n=len(G)//3
    H=[]
    addr={}
    F=set()
    D=set()
    L=0
    for x,row in S.items():
        if len({pref[e] for e in row})==1:
            for a,e in enumerate(row):
                addr[x,e]=L+a
            for a,e in enumerate(row):
                if not pref[e]:
                    F.add(len(H))
                if e//n==i:
                    D.add(len(H))
                H.append((L+(a+1)%3,L+(a+2)%3))
            L+=3
        else:
            for e in row:
                addr[x,e]=L
            L+=1
    for e,(x,y) in enumerate(G):
        if pref[e]:
            F.add(len(H))
        if e//n==i:
            D.add(len(H))
        H.append((addr[x,e],addr[y,e]))
    return H,F,D


def purposeful():
    rng=Random(973)
    runs=0
    record={}
    counts=[0]*6
    for n in [6,8,10,12,16,24,36]:
        for _ in range(80):
            G=random_graph(rng,n)
            p=[rng.randrange(2) for e in G]
            for i in range(3):
                H,F,D=expand(G,p,i)
                for r in (False, True):
                    flags,X=plan(H,F,D,r)
                    for j,a in enumerate(flags):
                        if a:
                            counts[j]+=1
                            if j>=3 and j not in record:
                                record[j]=(G,p,i,r,sorted(F),sorted(X))
                    runs+=1
    print("triangle targets",runs,counts,record,flush=True)
    assert counts[3]==0 and all(counts[:3]+counts[4:])

if __name__=='__main__':
    test()
    purposeful()
