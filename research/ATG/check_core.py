"""Standard library only. Positive assertions stay active under python -O."""
from itertools import combinations, product, combinations_with_replacement, permutations
from collections import Counter, deque
Q=set(range(1,5))
def check(p):
    if not p:raise AssertionError('failed certificate')
def incidence(E,n):
    I=[[] for _ in range(n)]
    for j,(x,y) in enumerate(E):
        I[x].append(j);I[y].append(j)
    return I
def verify(E,R,F,n,C=None):
    check(len(set(tuple(sorted(e)) for e in E))==len(E)==len(R)==len(F)==3*n//2)
    check(all(x!=y for x,y in E) and set(F)<=Q)
    for P in incidence(E,n):
        check(len(P)==3 and {R[j] for j in P}==set(range(3)))
        if C:check(len({C[j] for j in P})==3)
    if C:check(len(C)==len(E) and all(c in Q and c!=w for c,w in zip(C,F)))
def triple(E,R,F,n):
    # A row edge at each vertex and its two neighbours in C.
    I=incidence(E,n)
    T=[[next(j for j in P if R[j]==r) for P in I] for r in range(3)]
    return {j:[[(h,T[R[j]][E[h][0]^E[h][1]^v]) for h in I[v] if h!=j]
                for v in e] for j,e in enumerate(E)}
def move(T,F,a,J,S,j):
    return any(all((F[h]==a or t in J) and t not in S for h,t in side) for side in T[j])
def closure(T,F,a,M):
    B=set()
    while True:
        C={j for j in M-B if any(all(F[h]==a or t in B for h,t in side) for side in T[j])}
        if not C:return B
        B.update(C)
def exact(T,F,a,M,Z):
    # Branch only on optional row edges that touch an originally a-free arm.
    W=sorted({t for j in M for side in T[j] for h,t in side if F[h]==a and t not in Z})
    for bits in product((False,True),repeat=len(W)):
        Y={i for i,b in zip(W,bits) if b}
        D=set(W)-Y;B=set()
        while True:
            C={j for j in M-B-D if any(all(t in B or (t in D and F[h]==a)
                                                for h,t in side) for side in T[j])}
            if not C:break
            B.update(C)
        if (Z|Y)<=B:return True
    return False
def small():
    # Every binary missing pattern on the three examples. Compare closure
    # with all retained subsets and all forward elimination sequences.
    for n in (4,6,8):
        E=[(i,(i+1)%n) for i in range(n)]+[(i,i+n//2) for i in range(n//2)]
        R=[i%2 for i in range(n)]+[2]*(n//2)
        T=triple(E,R,None,n);count=loose=0
        for pat in product((False,True),repeat=len(E)):
            F=[1 if b else 2 for b in pat]
            for r in range(3):
                M={i for i,x in enumerate(R) if x==r}
                Z={i for i in M if F[i]==1}
                B=closure(T,F,1,M)
                ok=False
                for bits in product((False,True),repeat=len(M)):
                    J={i for i,b in zip(sorted(M),bits) if b}
                    if not Z<=J:continue
                    def forward(S):
                        if not S:return True
                        return any(move(T,F,1,J,J-S,j) and forward(S-{j}) for j in S)
                    if forward(J):ok=True
                check(ok==exact(T,F,1,M,Z))
                check(not ok or Z<=B)
                count+=1;loose+=int(Z<=B and not ok)
        print('exact vs all withdrawals and orders',n,'patterns',count,'loose false positives',loose)

def example50():
    M=[(0,25),(5,40),(10,30),(15,45),(20,35),(19,47),(31,23),(2,41),
       (39,42),(4,22),(7,37),(36,8),(17,32),(13,21),(34,12),(3,44),(33,18),
       (38,46),(1,26),(49,16),(9,27),(11,24),(29,43),(28,14),(48,6)]
    F=list(map(int,'214321433122311223112431121322123112231122311223114444421323212122112333121'))
    E=[(i,(i+1)%50) for i in range(50)]+M
    R=[i%2 for i in range(50)]+[2]*25
    verify(E,R,F,50);T=triple(E,R,F,50)
    check(any((x-y)%2==0 for x,y in M))
    for i in range(50):
        for p in range(2,26):
            U={(i+j)%50 for j in range(p)}
            check(sum((x in U)!=(y in U) for x,y in M)>=2)
    for k in (2,3,4):
        check(any(not ({F[i] for i in P}&{1,k}) or {F[i] for i in P}<={1,k}
                  for P in incidence(E,50)))
    for r in range(3):
        M={i for i,j in enumerate(R) if r==j}
        for a in sorted(Q):
            Z={i for i in M if F[i]==a}
            check(Z and not any(move(T,F,a,Z,set(),i) for i in Z))
            check(not any(move(T,F,a,{j}|Z,{j}|Z,j) for j in M))
    print('50 vertices, all 12 frozen, row2 arm checks')
    tour=[0,1,2,3,4,0,2,4,1,3];D={1,2,3}
    paths=[];relations=[];conflict=[]
    hlist=[]
    for t in range(10):
        W=F[t*5:t*5+5]
        P={};cnt=Counter()
        for x in product(D,repeat=5):
            if all(x[j]!=W[j] for j in range(5)) and all(x[j]!=x[j+1] for j in range(4)):
                P[x[0],x[-1]]=x;cnt[x[0],x[-1]]+=1
        H=set(product(D-{W[0]},D-{W[-1]}))-set(P)
        check(H==(set() if t in (0,1,4) else {(3,3)}))
        paths.append(P);relations.append(cnt)
        if H:conflict.append((tour[t],tour[(t+1)%10]))
    check(len(set(tuple(sorted(e)) for e in conflict))==len(conflict)==7)
    for p in range(6):
        for S in combinations(range(5),p):
            check(sum(x in S and y in S for x,y in conflict)<=2*p)
    for i in range(10):
        u=i*5
        check({F[(u-1)%50],F[u]}=={1,2} and E[50+tour[i]].count(u)==1)
        H={}
        for x,y in product(D-{F[(u-1)%50]},D-{F[u]}):
            if x==y:continue
            k,=D-{x,y};H[k]=(x,y)
        check(set(H)==D and sum(3 in h for h in H.values())==2)
        hlist.append(H)
    passed=total=0;witness=None
    for z in product(D,repeat=5):
        A=[hlist[i][z[tour[i]]] for i in range(10)]
        B=[(A[i][1],A[(i+1)%10][0]) for i in range(10)]
        N=1
        for i,b in enumerate(B):N*=relations[i][b]
        if N==0:continue
        C=[x for i,b in enumerate(B) for x in paths[i][b]]+list(z)+[4]*20
        verify(E,R,F,50,C);passed+=1;total+=N
        if witness is None:witness=''.join(map(str,C))
    print('conflicts',conflict,'passing labels',passed,'true solutions',total,'first',witness)
    check(passed>0)
    # Seek a perfect matching with even complement and a common colour.
    I=incidence(E,50)
    def rec(U,M):
        if not U:
            W=set(range(50));rr=[2 if i in M else -1 for i in range(75)]
            while W:
                v=min(W);p=v;b=0
                while True:
                    W.remove(v);j=next(i for i in I[v] if rr[i]<0)
                    rr[j]=b;b^=1;v=E[j][0]^E[j][1]^v
                    if v==p:break
                if b:return
            yield rr
            return
        v=min(U)
        for i in I[v]:
            w=E[i][0]^E[i][1]^v
            if w in U:yield from rec(U-{v,w},M|{i})
    for rr in rec(set(range(50)),set()):
        M={i for i,r in enumerate(rr) if r==2}
        T=triple(E,rr,F,50);verify(E,rr,F,50)
        for a in sorted(Q):
            Z={i for i in M if F[i]==a}
            if not Z:
                print('50 alternative row 2 succeeds',a,sorted(M));return
    raise AssertionError('expected another row with a common colour')

def family(m):
    E=[];R=[];F=[];C=[]
    def add(x,y,r,w,c):
        E.append((x,y));R.append(r);F.append(w);C.append(c)
    n=120*m
    for i in range(4*m):
        a,b,c,d=[1+(i+j)%4 for j in range(4)]
        s=30*i
        for offset,size,word,miss in [(0,5,'01012',[d]+[b,c]*2),
                (5,13,'2121010201010',[d]+[b,c]*6),(18,12,'212102102101',[b,c,b]*4)]:
            # Internal edges at a port of T are filled later.
            col=([c]+[a,d]*((size-1)//2)) if size!=12 else [None]*12
            # d misses edge 0; b,c edges take a,d.
            for j,r in enumerate(word):
                add(s+offset+j,s+offset+(j+1)%size,int(r),miss[j],col[j])
        for j,h in enumerate([0,4,5,6,1]):add(s+j,s+5+h,[1,2,2,2,0][j],a,b)
        for j,h,r in [(1,2,0),(2,3,0),(4,9,2),(5,7,1),(7,10,2),(8,8,1),(10,11,2),(11,12,2)]:
            add(s+18+j,s+5+h,r,d,b)
        for k,w in enumerate([a,d]):
            # next b equals current c
            add(s+18+3*k,(s+30)%n+18+3*(k+2),0,w,min(Q-{w}))
    verify(E,R,F,n)
    I=incidence(E,n);T=triple(E,R,F,n)
    for i in range(4*m):
        a,b,c,d=[1+(i+j)%4 for j in range(4)]
        s=30*i
        B=list(range(s,s+30));U={s+18+3*j for j in range(4)}
        cross=[j for j,(x,y) in enumerate(E) if (x in B)!=(y in B)]
        check(len(cross)==4)
        check(all(sum(F[j]!=a and E[j][0]^E[j][1]^v in set(B)-U for j in I[v])>=2 for v in B))
        A=set(range(s,s+5))
        check(all(F[j]==a for j,(x,y) in enumerate(E) if (x in A)!=(y in A)))
        for v in B:
            if v not in U:check(len({F[j] for j in I[v]})==3)
            else:
                j,=[k for k in I[v] if k in cross];w=E[j][0]^E[j][1]^v
                check(F[j]!=b and all(F[k]!=b for k in I[w]))
        order=[next(k for k in I[s+18+3*j] if k in cross) for j in range(4)]
        original=[C[k] for k in order]
        for X in list(product(range(1,5),repeat=4))+[tuple(original)]:
            for k,x in zip(order,X):C[k]=x
            for j in range(4):
                C[i*45+18+3*j+1]=[a,d][j%2]
            for j,x in enumerate(X):
                p=i*45+18+(3*j-1)%12;q=i*45+18+3*j
                left=Q-{b,x,C[p-1]};right=Q-{b,x,C[q+1]}
                C[p],C[q]=next((y,z) for y,z in product(left,right) if y!=z)
            for v in B:
                check(len({C[j] for j in I[v]})==3)
                check(all(C[j]!=F[j] for j in I[v] if j not in cross))
    verify(E,R,F,n,C)
    for r,a in product(range(3),sorted(Q)):
        M={i for i,x in enumerate(R) if x==r}
        Z={i for i in M if F[i]==a}
        check(Z)
        check(len(Z-closure(T,F,a,M))>=m)
    for y in (2,3,4):
        check(any({F[j] for j in P} in ({1,y},Q-{1,y}) for P in I))
    print('family',n,'vertices, all internal port tuples checked',4*m*256,'ordinary and actual witness verified')

def star_checks():
    # A colour is encoded by the nonempty mask of the lists containing it.
    # Relabelling any 3-list by another order is an affine map over F_3.
    for arity in (2,3):
        ts=0;cnt=0
        types=Counter()
        vec=list(product(range(3),repeat=2))[1:]
        for u in range(3,3*arity+1):
            for mask in combinations_with_replacement(range(1,1<<arity),u):
                L=[[i for i,M in enumerate(mask) if M>>j&1] for j in range(arity)]
                if not all(len(x)==3 for x in L):continue
                if arity==3 and u==3:continue
                ts+=1
                W=[z for z in product(range(3),repeat=arity)
                    if len({l[i] for l,i in zip(L,z)})==arity]
                check(len(W)>=(6 if arity==2 else 10))
                for coeff in product((1,2),repeat=arity):
                    size=len({sum(i*j for i,j in zip(coeff,z))%3 for z in W})
                    check(size>=(2 if arity==2 else 3))
                for cols in product(vec,repeat=arity):
                    if all((a*cols[0][1]-b*cols[0][0])%3==0 for a,b in cols):continue
                    image={tuple(sum(t*col[j] for t,col in zip(z,cols))%3 for j in range(2)) for z in W}
                    f=tuple(sorted(sum(y==j for x,y in image) for j in range(3)))
                    check(sum(f)>=(6 if arity==2 else 5))
                    check(f[0]>0 or f==(0,3,3))
                    types[f]+=1;cnt+=1
        print('stars',arity,'incidence types',ts,'rank-2 checks',cnt,'profiles',sorted(types))
    for t in ((1,1,2),(1,2,3)):
        L=[sorted(Q-{b}) for b in t]
        W=[z for z in product(range(3),repeat=3) if len({l[i] for l,i in zip(L,z)})==3]
        for w in (2,3):
            S=set()
            for k in product(range(3),repeat=3):
                if sum(x!=0 for x in k)!=w:continue
                I={min(tuple((x+a*y)%3 for x,y in zip(z,k)) for a in range(3)) for z in W}
                S.add(len(I))
            print('four colour',t,'kernel weight',w,'sizes',sorted(S))
    ff=[(1,1,3),(1,2,2)]
    print('transverse sums', [sum(min(3,x+y-1) for x in a for y in b)
                               for a,b in combinations_with_replacement(ff,2)])
def shifted_ends():
    # Two degree-three centres. Any partial matching of forbidden pairs
    # through a degree-two vertex extends to a permutation on three labels.
    sets=[]
    for t in ((1,1,2),(1,2,1),(2,1,1),(1,2,3)):
        L=[sorted(Q-{b}) for b in t]
        sets.append([g for g in product(range(3),repeat=3)
                     if len({l[i] for l,i in zip(L,g)})==3])
    for central in (False,True):
        n=0;least=1000
        for X,Y in product(sets,repeat=2):
            for p,q,r in product(permutations(range(3)),repeat=3):
                h=sum(((p[u]==a)==central and q[v]!=b and r[w]!=c)
                      for u,v,w in X for a,b,c in Y)
                check(h>0);least=min(least,h);n+=1
        print('central edge',central,'endpoint cases',n,'minimum pairs',least)
if __name__=='__main__':
    small()
    star_checks()
    shifted_ends()
    example50()
    for m in (1,2,5):family(m)
    print('OK')
