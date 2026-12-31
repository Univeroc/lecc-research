from itertools import product,combinations
from collections import Counter
P={1,2,3}
base=[(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(5,7),(8,0),(9,3)]
def shape(split):
    global E,N
    E=([base[i] for i in (0,0,3,3,4,4,6,6,8,9,10,11)] if split else base)
    N=[{j for j,g in enumerate(E) if i!=j and set(g)&set(t)} for i,t in enumerate(E)]
def solutions(h):
    w=[0]*12
    def dfs(i):
        if i==12:
            yield tuple(w)
        elif i==h:
            yield from dfs(i+1)
        else:
            for c in P-{w[j] for j in N[i]}:
                w[i]=c
                yield from dfs(i+1)
                w[i]=0
    return set(dfs(0))
def moves(w):
    h=w.index(0)
    counts=Counter(w[j] for j in N[h])
    for j in N[h]:
        if counts[w[j]]==1:
            z=list(w);z[h],z[j]=z[j],0
            yield tuple(z)
def cross():
    # Independent enumeration by perfecting three matchings on the edge set.
    ms=[]
    for bits in range(1<<12):
        m={i for i in range(12) if bits>>i&1}
        if len(set().union(*(set(E[i]) for i in m)))==2*len(m):
            ms.append(bits)
    by_size={b.bit_count() for b in ms}
    buckets={n:[b for b in ms if b.bit_count()==n] for n in by_size}
    data={h:set() for h in range(-1,12)}
    for a,b in product(ms,repeat=2):
        if a&b:continue
        rem=4095^(a|b)
        for n in (rem.bit_count(),rem.bit_count()-1):
            for c in buckets.get(n,[]):
                if c&~rem:continue
                h=(rem^c).bit_length()-1
                data[h].add(tuple(sum(j for j,q in enumerate((a,b,c),1) if q>>i&1) for i in range(12)))
    return data
def partition(D,slow):
    def follow(w):
        if not slow:
            yield from moves(w);return
        h=w.index(0)
        for z in D:
            j=z.index(0)
            if j!=h and set(E[h])&set(E[j]) and z[h]==w[j] and all(
                    z[i]==w[i] for i in range(12) if i not in (h,j)):yield z
    left=D.copy(); out=set()
    while left:
        q=[left.pop()]
        for w in q:
            for t in follow(w):
                if t in left:q.append(t);left.remove(t)
        out.add(frozenset(q))
    return out
def checks(split):
    shape(split)
    W={h:solutions(h) for h in range(-1,12)}
    assert W==cross()
    assert Counter(w[-2:] for w in W[-1])==Counter({(a,a):48 if split else 6 for a in P})
    print('static',len(W[-1]))
    Z=set().union(*(W[h] for h in range(12)))
    types={}
    for A,B in product([set(t) for n in (1,2) for t in combinations(P,n)],repeat=2):
        if A&B:continue
        D={w for w in Z if w[10] in A|{0} and w[11] in B|{0}}
        cc=partition(D,False)
        assert cc==partition(D,True)
        assert {w.index(0) for w in D}==({0,1,6,7,8,10,11} if split else set(range(12)))
        sizes=tuple(sorted(map(len,cc)))
        for C in cc:
            assert {(0,b) for b in B}|{(a,0) for a in A} <= {w[-2:] for w in C}
            S={w.index(0) for w in C}
            if S&{2,3,4,5}:assert len(S)==12
            if split:assert S=={0,1,6,7,8,10,11}
        key=(len(A),len(B))
        x=(len(D),sizes,tuple(sorted(len({w.index(0) for w in C}) for C in cc)))
        assert types.setdefault(key,x)==x
    for key,(n,s,t) in sorted(types.items()):
        print(key,n,dict(Counter(s)),dict(Counter(t)))
    print('fixed pair', [sum(w[-2:]==(1,2) for w in W[h]) for h in range(10)])
if __name__=='__main__':
    assert __debug__
    print('matchings',[m for m in combinations(range(10),4)
          if len(set().union(*(set(base[i]) for i in m)))==8])
    checks(False)
    checks(True)
    shape(False)
    cert={
      '230112133212':([2,0,10],[2,3,9,4,5,6,11]),
      '230312311212':([2,3,7,6,8,2,0,10],[2,0,1,9,3,7,11]),
      '320212311312':([2,8,5,4,1,10],[2,3,7,11])
    }
    assert {tuple(map(int,w)) for w in cert}=={w for w in solutions(2) if w[-2:]==(1,2)}
    for word,paths in cert.items():
        for target,path in enumerate(paths,10):
            w=tuple(map(int,word))
            assert path[0]==w.index(0) and path[-1]==target
            for j in path[1:]:
                w,=[z for z in moves(w) if z[j]==0]
            assert w[21-target]==(2 if target==10 else 1)
    print('six paths OK')
