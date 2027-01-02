"""All extreme supports of the lifted six-port disk cone, via exact nonnegative elimination."""
from ports_gadgets import *
from math import gcd
from itertools import combinations

def nc(t):
    if not t:yield ()
    for i in range(1,len(t),2):
        for l in nc(t[1:i]):
            for r in nc(t[i+1:]):
                yield ((t[0],t[i]),)+l+r

def setup(p):
    cubes=set()
    for mat in nc(tuple(range(6))):
        for fix in product(range(2),repeat=3):
            if sum(fix)%2:continue
            mask=0
            for s in product(range(2),repeat=3):
                w=[0]*6
                for k,(i,j) in enumerate(mat):w[i]=s[k];w[j]=s[k]^fix[k]
                mask|=1<<p.index(w)
            assert mask.bit_count()==4
            cubes.add(mask)
    cols=sorted(cubes)+[1<<i for i,w in enumerate(p.words) if len(set(w))==3]
    assert len(cols)==35
    eqs=[]
    for e in combinations(range(6),2):
        t=[i for i in range(6) if i not in e]
        def sign(w):
            if {i for i in range(6) if w[i]==w[e[0]]}!=set(e):return 0
            return 1 if w[t[0]]==w[t[2]] else -1
        eqs.append([sum(sign(p.words[i]) for i in bits(m)) for m in cols])
    return cols,eqs

def eliminate(cols,eqs):
    n=len(cols)
    rays={1<<i:tuple(int(i==j) for j in range(n)) for i in range(n)}
    for row in eqs:
        fav={};neg={};zero={}
        for m,v in rays.items():
            d=sum(a*b for a,b in zip(row,v))
            if d==0:zero[m]=v
            elif d>0:fav[m]=(v,d)
            else:neg[m]=(v,-d)
        pool={}
        for m,r in fav.items():
            for u,t in neg.items():pool.setdefault(m|u,(r,t))
        for m in sorted(pool,key=int.bit_count):
            if any(l&m==l for l in zero):continue
            (a,b),(c,d)=pool[m]
            h=[x*d+y*b for x,y in zip(a,c)]
            g=gcd(*h)
            zero[m]=tuple(x//g for x in h)
        rays=zero
        print(len(pool),'pairs reduced to',len(rays),'rays',flush=True)
    X=set()
    for y in rays.values():
        assert all(sum(a*b for a,b in zip(row,y))==0 for row in eqs)
        x=[sum(y[i] for i,m in enumerate(cols) if m&(1<<k)) for k in range(31)]
        g=gcd(*x)
        X.add(tuple(z//g for z in x))
    return X

if __name__=='__main__':
    p=Pole(6)
    X=eliminate(*setup(p))
    ms={sum(1<<i for i,c in enumerate(x) if c) for x in X}
    print('distinct count vectors',len(X),'supports',len(ms),Counter(m.bit_count() for m in ms))
    graphs=json.loads((base/'ports_graphs.json').read_text())
    graphs.update(json.loads((base/'ports_extra.json').read_text()))
    cc={}
    for m,g in graphs.items():
        assert rel(p,g)==int(m)
        cost=g[0]+sum(i<0 for i in g[2])
        for a in p.sym:cc[p.act(int(m),a)]=cost
    gaps=set()
    keep=0
    assert len(X)==len(ms)==329
    for m in ms:
        small=m.bit_count()<=12
        done=0
        for b,cost in cc.items():
            if b&m==b and (not small or cost<=6):done|=b
        if small:assert done==m
        left=m
        for u in ms:
            if u!=m and m&u==u:left&=~u
        if left:
            keep+=1
            if done!=m:gaps.add(p.canonical(m))
    print('essential supports',keep,'remaining shapes',len(gaps),Counter(m.bit_count() for m in gaps))
    assert keep==208 and len(gaps)==22
    assert [m for m in gaps if m.bit_count()<=13]==[0x20abe27]
    print("PASS disk supports of size <=12 covered for all anchors, <=6 internal points")
    (base/'ports_disk_vectors.json').write_text(json.dumps(sorted(X)))
