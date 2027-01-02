"""Exact checks for the signed pair formula. Python 3.10+, no dependencies."""
from itertools import combinations, permutations, product
from collections import defaultdict,Counter
from math import factorial,prod
from functools import lru_cache
from math import comb
import sys, json

def check(b):
    if not b: raise ArithmeticError("certificate mismatch")

def inv(a):
    return (-1)**sum(i>j for i,j in combinations(a,2))

def graphs():
    yield 'parallel',[(0,1)]*3
    yield 'double4',[(0,1),(0,1),(1,2),(1,2),(2,3),(2,3),(0,3),(0,3)]
    yield 'K4',list(combinations(range(4),2))
    yield 'K33',list(product(range(3),range(3,6)))
    yield 'G8',[tuple(map(int,z)) for z in '01 02 03 12 14 25 36 37 46 47 56 57'.split()]
    yield 'N10',[tuple(map(int,z)) for z in '01 02 03 12 14 25 34 36 47 58 59 68 69 78 79'.split()]
    F='102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728'.split()
    yield 'G16',[(i,j) for i,j in combinations(range(16),2) if len(set(F[i])&set(F[j]))==2]

def stars(E):
    return [tuple(i for i,e in enumerate(E) if v in e) for v in range(1+max(map(max,E)))]

def counts(E):
    S=stars(E); k=len(S[0]); m=len(E)
    check(all(len(s)==k for s in S) and len(S)%2==0)
    A=[[0]*m for _ in E]; N=Counter(); x=[-1]*m
    for c,i in enumerate(S[0]): x[i]=c
    def rec():
        if -1 not in x:
            z=prod(inv([x[i] for i in s]) for s in S)
            N[z]+=1
            for i,a in enumerate(x):
                for j,b in enumerate(x):
                    if a==b:A[i][j]+=z
            return
        def allowed(i):
            return set(range(k))-{x[j] for v in E[i] for j in S[v]}
        B,i=min(( (allowed(i),i) for i,t in enumerate(x) if t<0),key=lambda p:len(p[0]))
        for a in B:
            x[i]=a;rec()
        x[i]=-1
    rec()
    return N,A

@lru_cache(None)
def table(n):
    return [(a,inv(a)) for a in permutations(range(n))]

def coeff(E,skip,order):
    S=stars(E)
    T=[tuple(i for i in S[v] if i!=skip) for v in order]
    def get(b):
        states={():1}
        for s in T:
            after=defaultdict(int)
            for key,value in states.items():
                if not value:continue
                for perm,sign in table(len(s)):
                    need=dict(key)
                    for j,x in zip(s,perm):
                        if j in need:
                            if x!=need.pop(j):break
                        elif x<=b[j]:need[j]=b[j]-x
                        else:break
                    else:after[tuple(sorted(need.items()))]+=sign*value
            states=after
        return states.get((),0)
    return get

def reduce3(A):
    R={}
    for j,a in enumerate(A):
        v=[x%3 for x in a]+[int(i==j) for i in range(len(A))]
        for i,b in sorted(R.items()):
            if v[i]:v=[(x-v[i]*y)%3 for x,y in zip(v,b)]
        if any(v[:len(a)]):
            j0=next(j for j,x in enumerate(v) if x)
            v=[x*v[j0]%3 for x in v]
            for i,b in list(R.items()):
                if b[j0]:R[i]=[(x-b[j0]*y)%3 for x,y in zip(b,v)]
            R[j0]=v
    return R

def matcher(E):
    def rec(i,O,M):
        yield M
        for j in range(i,len(E)):
            if not O.intersection(E[j]):yield from rec(j+1,O|set(E[j]),M+(j,))
    return rec(0,set(),())

def witness(A,M):
    # Leave all columns in place. Both the rows used and the final
    # nonzero coordinate(s) have to avoid M.
    rows=[i for i in range(len(A)) if i not in M]
    R=reduce3([A[i] for i in rows])
    H=sorted(set(R)-set(M))
    m=len(A)
    def attempt(idx):
        b=[sum(R[i][q] for i in idx)%3 for q in range(m+len(rows))]
        P=[j for j in range(m) if b[j]]
        if len(P)>2 or not P or any(j in M or b[j]!=1 for j in P):return
        L=[(i,x if x==1 else -1) for i,x in zip(rows,b[m:]) if x]
        check(all(sum(t*A[i][j] for i,t in L)%3==int(j in P) for j in range(m)))
        return L,P
    for i in H:
        if sum(R[i][:m])==1:
            v=attempt([i])
            if v:return v
    for i in H:
        v=attempt([i])
        if v:return v
    for i,j in combinations(H,2):
        if all((x+y)%3==int(l in (i,j)) for l,(x,y) in enumerate(zip(R[i][:m],R[j][:m]))):
            v=attempt([i,j])
            if v:return v

def grid_column(E,e,b,j):
    # Interpolate (X_i - t_i) P simultaneously for every row i.
    J=[l for l in range(len(E)) if l!=e]
    adj={l:[q for q in J if q!=l and set(E[q]).intersection(E[l])] for l in J}
    t=b[:];t[j]+=1
    check(sum(t[l] for l in J)==1+sum(map(len,adj.values()))//2)
    den=prod(factorial(t[l]) for l in J)
    D={l:{*range(t[l]+1)} for l in J}
    z={};num=[0]*len(E)
    def rec(w):
        if not D:
            for i in J:num[i]+=w*(z[i]-t[i])
            return
        l=min(D,key=lambda a:len(D[a]))
        V=D.pop(l)
        for x in V:
            z[l]=x
            m=comb(t[l],x)*(-1)**(t[l]-x)*w
            change=[]
            for q in adj[l]:
                if q in D:
                    if x in D[q]:
                        D[q].remove(x)
                        change.append(q)
                else:m*=x-z[q] if q<l else z[q]-x
            rec(m)
            for q in change:D[q].add(x)
            del z[l]
        D[l]=V
    rec(1)
    check(all(n%den==0 for n in num))
    return [n//den for n in num]

def diamond():
    for j in range(-1,7):
        Z=Counter()
        for states in product(table(3),repeat=4):
            t=[0]*7
            for (perm,sg),star in zip(states,[(0,2,3),(1,4,5),(2,4,6),(3,5,6)]):
                for i,x in zip(star,perm):t[i]+=x
            if all(t[i]==2+(i==j) for i in range(2,7)):
                a=2+(j==0)-t[0];b=2+(j==1)-t[1]
                if 0<=a<=2 and 0<=b<=2:Z[a,b]+=prod(q for p,q in states)
        check(all(Z[a,b]==((2 if j in (-1,0,1,6) else -1) if a+b==2+(j>=0) else 0)
                  for a,b in product(range(3),repeat=2)))
    print('diamond OK')

def certify(name,E):
    S=stars(E); k=len(S[0]); m=len(E); n=len(S)
    seed=name in ('G8','G16','N10')
    N,F=counts(E); s=N[1]-N[-1]
    print(name,'signs',dict(N),'nonzero columns',sum(any(r) for r in F),flush=True)
    if seed:check(s==0 and len(set(E))==m)
    order=(0,7,6,8,1,12,13,9,11,5,14,15,2,3,4,10) if name=='G16' else tuple(range(n))
    full=coeff(E,None,order)
    sign=(-1)**((n//2)*(k*(k-1)//2))
    check(full([k-1]*m)==sign*factorial(k)*s)
    mats={}; total=0
    for e in range(m):
        J=[i for i in range(m) if i!=e]
        get=coeff(E,e,order)
        for i in J:
            b=[k-1]*m;b[i]-=1;b[e]+=1
            check(full(b)==sign*factorial(k-1)*(k*F[i][e]-s))
        for w in E[e]:
            U=set(S[w])-{e}
            b=[k-1-(i in U) for i in range(m)]
            d=sign*(-1)**(sum(S[v].index(e) for v in E[e])+k-1)
            check(get(b)==d*factorial(k-1)*s)
            A=[[0]*m for _ in E]
            for h in (J if seed else U):
                g=grid_column(E,e,b,h) if seed else None
                for i in J:
                    c=b[:];c[i]-=1;c[h]+=1
                    A[i][h]=get(c)
                    if h in U and i!=h:check(A[i][h]==d*factorial(k-2)*(k*F[i][h]-s))
                    if seed:
                        check(A[i][h]==g[i]);total+=1
            if seed:mats[e,w]=A
    if not seed:return
    how=Counter(); cert=[]; sizes=Counter()
    for M in sorted(matcher(E),key=len):
        if not M:continue
        sizes[len(M)]+=1
        for e in M:
            codes=[witness(mats[e,w],M) for w in E[e]]
            if all(codes):
                cert.append([M,e,codes])
                if len(M)==1:
                    for w,(L,P) in zip(E[e],codes):
                        how[len(P)]+=1
                        if len(P)==2:print('pair',e,w,L,P)
                break
        else:raise ArithmeticError(('no removable edge',name,M))
    # Independent count of matchings via the first remaining vertex.
    @lru_cache(None)
    def count(t):
        if not t:return 1
        a=min(t);rest=t-{a}
        return count(rest)+sum(count(rest-{b}) for b in rest if (a,b) in E or (b,a) in E)
    check(len(cert)==len({M for M,_,_ in cert})==count(frozenset(range(n)))-1)
    print(name,'entries',total,'H2 support sizes',dict(how),'nonempty matchings',len(cert),dict(sizes),flush=True)
    if '--export' in sys.argv:
        with open(name+'_witness.json','x',encoding='utf8') as f:json.dump(cert,f)

if __name__=='__main__':
    diamond()
    for name,E in graphs():certify(name,E)
    print('PASS')
