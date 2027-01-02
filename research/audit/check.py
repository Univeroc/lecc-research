from itertools import product,permutations,combinations_with_replacement as comb
from functools import lru_cache
from collections import Counter,defaultdict
from pathlib import Path
import re,ast
def sides():
    L=['124','124','234','236','136','136']
    ans=set()
    for a,b,c in product('123',repeat=3):
        for i,j,k,l,m,n in product(*L):
            if all(len(set(t))==3 for t in [(i,j,a),(i,j,k),(k,l,m),(l,n,b),(m,n,c)]):
                ans.add(a+b+c);break
    alt={w.translate(str.maketrans('12','21')) for w in ans}
    print('A',len(ans),len(alt),'common',sorted(ans&alt))
    for s in (ans,alt):print(sorted(w for w in s if len(set(w))==3))
    assert ans&alt and not any(len(set(w))==3 for w in ans&alt)
def engine(E,n):
    m=len(E)
    order=[];todo=set(range(n))
    while todo:
        v=max(sorted(todo),key=lambda v:sum(v in e and not set(e)<=todo for e in E))
        order.append(v);todo.remove(v)
    stars=[tuple(i for i,e in enumerate(E) if v in e) for v in order]
    assert all(len(s)==3 for s in stars)
    close=[tuple(order.index(E[i][0])+order.index(E[i][1])<2*k for i in s) for k,s in enumerate(stars)]
    perms=[(p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))) for p in permutations(range(3))]
    @lru_cache(180000)
    def c(k,r):
        if k==n:return 1
        s=stars[k];cl=close[k]
        z=0
        for p,w in perms:
            if all(r[i]==x if end else x<=r[i]<=x+2 for i,x,end in zip(s,p,cl)):
                a=bytearray(r)
                for i,x in zip(s,p):a[i]-=x
                z+=w*c(k+1,bytes(a))
        return z
    def coef(d=(),j=()):
        a=bytearray([2]*m)
        for i in d:a[i]-=1
        for i in j:a[i]+=1
        return c(0,bytes(a))
    return coef
E=[(0,4),(0,6),(0,8),(1,5),(1,6),(1,12),(2,7),(2,8),(2,10),(3,7),(3,10),(3,12),(4,5),(4,13),(5,9),(6,7),(8,9),(9,11),(10,11),(11,13),(12,13)]
def first(E,c):
    m=len(E)
    col=[tuple(c((i,),(j,)) for i in range(m)) for j in range(m)]
    def sums(lo,hi):
        A={0:(0,)*m}
        for i in range(lo,hi): A.update({s|1<<i:tuple(x+y for x,y in zip(v,col[i])) for s,v in A.items()})
        return A
    D=defaultdict(list)
    for s,a in sums(0,m//2).items():D[a].append(s)
    return [s+t for t,a in sums(m//2,m).items() for s in D[tuple(-x for x in a)] if s+t]
def check14():
    assert all(len(set(sum([E[i] for i in row],())))==14 for row in [[0,3,7,10,15,17,20],[1,5,8,9,12,16,19],[2,4,6,11,13,14,18]])
    assert min(sum(((s>>i)^(s>>j))&1 for i,j in E) for s in range(1,2**13) if 2<=s.bit_count()<=12)>=4
    c=engine(E,14)
    assert not c()
    S=(0,13)
    # Top moments after setting only one global color to one. Each exponent <=4.
    for a,b in product(range(3),repeat=2):
        # exact reduction: output S exponent 2 collects 2,3,4. other exponents fixed
        for r in range(5):
            for d in comb([i for i in range(21) if i not in S],r):
                if any(d.count(i)>2 for i in d):continue
                if r+4-a-b>2*((a==2)+(b==2)):continue
                vals=[range(2,5) if x==2 else [x] for x in (a,b)]
                z=sum(c(d+(0,)*(2-a)+(13,)*(2-b),(0,)*(u-a)+(13,)*(v-b)) for u,v in product(*vals) if u+v==4+r)
                assert z==0,(d,a,b,z)
    print('B4 direct remainder zero',flush=True)
    for s,d in [(7,(2,8)),(8193,(4,6)),(12289,(0,7)),(1581056,(8,13))]:
        print('mixed',s,sum(c(d,(i,j)) for i in S for j in range(21) if s>>j&1),flush=True)
    B=first(E,c);print('first',len(B),flush=True)
    return B
if __name__=='__main__':
    sides();check14()
