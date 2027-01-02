from mm import *
from functools import lru_cache
import json
tab={tuple(map(tuple,c)):v for c,v in json.load(open('init.json'))}
def qmask(C):return sum(1<<i for i,t in enumerate(product(*C)) if len(set(t))==3)
def key(C):
 return tuple([len(set.intersection(*map(set,C)))]+[len(set(x)&set(y)) for x,y in combinations(C,2)])
canon={key(C):C for C in tab}
@lru_cache(None)
def sig(C):
 return [tuple(sorted(x,key=lambda c:tuple(i for i in range(3) if c in C[i]))) for x in C]
def order(C):
 D=canon[key(C)]
 # map from C to canon D
 p={a:b for x,y in zip(sig(C),sig(D)) for a,b in zip(x,y)}
 return D,tuple(tuple(D[i].index(p[a]) for a in C[i]) for i in range(3))
@lru_cache(None)
def maps(i,j):
 return tuple(sum(1<<(3*b+c) for b in range(3) for c in range(3) if t>>(3*i[b]+j[c])&1) for t in range(512))
@lru_cache(None)
def trans(A,B):
 # rows in A cols in B
 rr=set()
 for l in combinations(set(A+B),3):
    rr.add(sum(1<<(3*i+j) for i,a in enumerate(A) for j,b in enumerate(B) if a==b or a not in l or b not in l))
 return mins(rr)
def rules(C):
 A,Y,Z=C
 n=max(map(max,C))+1
 R=set()
 for k in range(4):
    for sub in combinations(range(n),3-k):
        B=sub+tuple(range(n,n+k))
        if B==A:continue
        D,(p,j,h)=order((B,Y,Z))
        for t in trans(A,B):
          x=tuple(sum(1<<p[b] for b in range(3) if t>>(3*a+b)&1) for a in range(3))
          R.add((D,j,h,x))
 return R
def produce(C,tab):
 for d,j,h,(a,b,c) in rules(C):
    conv=maps(j,h)
    for r in tab[d]:
        x=conv[r&511];y=conv[r>>9&511];z=conv[r>>18];w=(0,x,y,x|y,z,x|z,y|z,x|y|z)
        yield w[a]|w[b]<<9|w[c]<<18
def score(r,q):return 2*(r.bit_count()+4*(r&q).bit_count())-27-4*q.bit_count()
if __name__=='__main__':
 for C in reversed(tab):
    q=qmask(C)
    pool=set(produce(C,tab))
    s=min((score(r,q),r.bit_count(),(r&q).bit_count(),r) for r in pool)
    print(C,len(pool),s,flush=True)
    if s[0]<=0:break
