"""Python 3.10+ standard library. Reads no external datasets.
A record (u,v,r,w) has endpoints u,v, ordinary row r, missing colour w.
"""
from itertools import combinations, product, permutations
from collections import Counter, defaultdict

def check(ok):
    if not ok: raise AssertionError('certificate mismatch')

def make(t=1):
    T=[]
    for b in range(4*t):
        for j in range(6):
            T.append((6*b+j,6*b+(j+1)%6,3-j%3-(j+1)%3,b%4+1))
    for b in range(4*t):
        c=(b+1)%(4*t)
        for r in range(3):
            u=6*b+r+3*int(r==0 and b%4==0)
            v=6*c+r+3*int(not (r==0 and c%4==0))
            T.append((u,v,r,(b-1)%4+1))
    return T

def adj(T):
    inc=defaultdict(list)
    for i,(u,v,_,_) in enumerate(T):
        inc[u].append(i);inc[v].append(i)
    return inc

def verify(T,col=None):
    check(len({tuple(sorted((u,v))) for u,v,r,w in T})==len(T))
    check(all(u!=v and 1<=w<=4 and r in range(3) for u,v,r,w in T))
    for C in adj(T).values():
        check(len(C)==3 and {T[i][2] for i in C}=={0,1,2})
        if col is not None:
            check(len({col[i] for i in C})==3)
    if col is not None:
        check(len(col)==len(T) and all(1<=col[i]<=4 and col[i]!=w for i,(_,_,_,w) in enumerate(T)))

def connectivity(T):
    inc=adj(T)
    def component(s,cut):
        dist={s:0};q=[s];bip=True
        for u in q:
            for e in inc[u]:
                if e in cut:continue
                x,y=T[e][:2];v=x^y^u
                if v not in dist:dist[v]=dist[u]^1;q.append(v)
                if dist[v]==dist[u]:bip=False
        return set(q),bip
    W,bip=component(0,())
    check(len(W)==len(inc) and not bip)
    cases=0
    for k in range(1,4):
        for cut in combinations(range(len(T)),k):
            A,_=component(0,cut);cases+=1
            if len(A)==len(inc):continue
            B,_=component(min(W-A),cut)
            check(k==3 and min(len(A),len(B))==1 and A|B==W)
    return cases

def fix(T,r,a):
    return {i for i,(_,_,s,w) in enumerate(T) if s==r and w!=a}

def solve(T,F=(),a=0,exact_class=False):
    domains=[]
    for i,(_,_,r,w) in enumerate(T):
        options={1,2,3,4}-{w}
        if i in F:options&={a}
        elif exact_class:options.discard(a)
        domains.append(options)
    inc=adj(T);used={u:set() for u in inc};z=[0]*len(T)
    def rec(left):
        if not left:return tuple(z)
        best=5
        for e in sorted(left):
            x,y=T[e][:2];d=domains[e]-used[x]-used[y]
            if not d:return None
            if len(d)<best:i,D,best=e,d,len(d)
        u,v=T[i][:2]
        for c in sorted(D):
            z[i]=c;used[u].add(c);used[v].add(c)
            w=rec(left-{i})
            used[u].remove(c);used[v].remove(c)
            if w:return w
    ans=rec(set(range(len(T))))
    if ans:
        verify(T,ans)
        check(all(ans[i]==a for i in F))
        if exact_class:check({i for i,c in enumerate(ans) if c==a}==F)
    return ans

def budget(T,F,a,orient=False):
    R=set(range(len(T)))-F
    used={v for i in F for v in T[i][:2]}
    inc=adj(T)
    U=set(inc)-used
    cap={i:1+int(w==a or {x,y}<=U) for i,(x,y,r,w) in enumerate(T) if i in R}
    pairs=[p for C in inc.values() for p in combinations(sorted(set(C)&R),2)]
    # Only used on simple graphs.
    check(len(pairs)==len(set(pairs)))
    ext=sum(w==a and not {x,y}<=U for x,y,r,w in T)
    cut=sum((x in U)!=(y in U) for x,y,r,w in T)
    net=sum(cap.values())-len(pairs)
    check(2*net==2*ext-cut)
    if orient:
        # Hall matching from each adjacency to a slot at its tail.
        owner={}
        def augment(p,seen):
            for i in p:
                for k in range(cap[i]):
                    s=i,k
                    if s in seen:continue
                    seen.add(s)
                    if s not in owner or augment(owner[s],seen):
                        owner[s]=p;return True
            return False
        check(all(augment(p,set()) for p in pairs))
        check(set(owner.values())==set(pairs))
        check(all(i in p and k<cap[i] for (i,k),p in owner.items()))
    return net,len(U),cut,ext,len(pairs)

def four(T,r,a):
    # Find an edge missing a whose other two incident edges on each side
    # miss the same b or c. Identify actual fixed edges blocking the arms.
    inc=adj(T);out=[]
    F=fix(T,r,a)
    for i,(x,y,s,w) in enumerate(T):
        if (s,w)!=(r,a):continue
        left={T[j][3] for j in inc[x] if j!=i}
        right={T[j][3] for j in inc[y] if j!=i}
        if len(left)!=1 or len(right)!=1 or len(left|right|{a})!=3:continue
        H=[]
        for v in (x,y):
            for j in inc[v]:
                if i==j:continue
                h=T[j][0]^T[j][1]^v
                H.append(next(k for k in inc[h] if T[k][2]==r))
        if set(H)<=F:out.append((i,H))
    return out

def local(T,r,a,b,skip):
    # Six-cycle plus its six half-edges. Direct proper-colouring search.
    F=fix(T,r,a)-{skip}
    S=[(u%6,v%6,i) for i,(u,v,_,_) in enumerate(T[:24]) if u//6==b]
    for i,(u,v,t,f) in enumerate(T[24:],24):
        if u//6==b:S.append((u%6,6+t,i))
        if v//6==b:S.append((v%6,9+t,i))
    check(len(S)==12)
    vals=defaultdict(set);col=[0]*12
    def rec(i):
        if i==len(S):
            vals[tuple(n.bit_length() for n in col[9:])].add(tuple(n.bit_length() for n in col[6:9]))
            return
        u,v,j=S[i]
        for z in ((a,) if j in F else range(1,5)):
            bit=1<<(z-1)
            if T[j][3]==z or (col[u]|col[v])&bit:continue
            col[u]|=bit;col[v]|=bit;rec(i+1);col[u]^=bit;col[v]^=bit
    rec(0)
    return vals

def ports(T,r,a,H):
    def mul(L,R):
        return {x:{v for w in y for v in R.get(w,())} for x,y in L.items()}
    common=None;A=[]
    for k in H:
        Y=local(T,r,a,a%4,k)
        for i in (1,2,3):Y=mul(Y,local(T,r,a,(a+i)%4,k))
        Y={x:y for x,y in Y.items() if y}
        check(Y)
        if common is None:common=next(iter(Y.values()))
        check(common and all(y==common for y in Y.values()))
        A.append(set(Y)&common)
    check(all(A))
    W=sorted(set.union(*A))
    for size in range(min(map(len,A)),0,-1):
        for p in product(range(size),repeat=len(W)-1):
            tag=dict(zip(W,(0,)+p))
            if all(len({tag[w] for w in B})==size for B in A):
                return common,A,tag,size

def check24():
    T=make();verify(T)
    print("24 vertex cut checks",connectivity(T))
    sol=solve(T);print("unrestricted",''.join(map(str,sol)))
    degrees=Counter();withdraw=Counter()
    for r,a in product(range(3),range(1,5)):
        F=fix(T,r,a)
        check(len(F)==9 and not solve(T,F,a))
        check(budget(T,F,a,True)==(0,6,12,6,36))
        W=four(T,r,a)
        check(len(W)==1)
        i,H=W[0]
        H=sorted(H,key=lambda k:((k//6-a)%4,k%6))
        check(len(set(H))==4 and H==[j for b in (a%4,(a+1)%4) for j in sorted(F) if j//6==b])
        ok={j for j in F if solve(T,F-{j},a)}
        check(ok==set(H))
        check(all(not solve(T,F-{j},a,True) for j in ok))
        nets=[budget(T,F-{k},a)[0] for k in H]
        withdraw.update(nets)
        C,A,tag,d=ports(T,r,a,H)
        s=list(map(len,A));degrees[sum(s)]+=1
        print("row colour",r,a,"trap",i,"releases",H,"net",nets,"|B|",len(C),
              "compatible",s,"tag sizes",d,"port map",','.join(''.join(map(str,k))+'='+str(v) for k,v in tag.items()))
    print("single releases",sorted(withdraw.items()),"label counts",sorted(degrees.items()))
    alt=[(x,y,(i%2 if i<24 else 2),w) for i,(x,y,r,w) in enumerate(T)]
    verify(alt)
    sol=solve(alt,fix(alt,0,1),1);check(sol)
    print("different factorization, escape",''.join(map(str,sol)))
    for t in (2,3,5):
        G=make(t);verify(G)
        for r,a in product(range(3),range(1,5)):
            F=fix(G,r,a);Q=four(G,r,a)
            check(len(Q)==t and len({j for _,H in Q for j in H})==4*t)
            check(budget(G,F,a,True)==(0,6*t,12*t,6*t,36*t))
        print("larger",24*t,"12 orientations and distinct obstructions OK")

def triangle_step(B,n):
    return ([(3*x+r,3*y+r,r) for x,y,r in B]+
            [(3*x+(r+1)%3,3*x+(r+2)%3,r) for x in range(n) for r in range(3)])

def mother():
    # K4, all four vertices expanded to triangles -> 12 old vertices.
    B=triangle_step([(0,1,0),(2,3,0),(0,2,1),(1,3,1),(0,3,2),(1,2,2)],4)
    B=triangle_step(B,12)
    targets={18+3*i+i%3:i//3+1 for i in range(12)}
    who={v:(j,a,k) for j,a in targets.items() for k,v in enumerate(B[j][:2])}
    check(len(who)==24)
    def port(v,r):return 3*v+r if v in who else 3*v
    T=[];sol=[];Q={1,2,3,4}
    for i,(u,v,r) in enumerate(B):
        a=targets.get(i,4)
        T.append((port(u,r),port(v,r),r,a));sol.append(4 if r+1==a else r+1)
    for v,(j,a,k) in sorted(who.items()):
        r=B[j][2];p,q=sorted({0,1,2}-{r})
        x,y,z=[port(v,i) for i in (r,p,q)]
        c=sol[j];b=sorted(Q-{a})[k]
        l,h=next((l,h) for l,h in permutations(Q-{b,c},2) if l!=p+1 and h!=q+1)
        T.extend([(x,y,q,b),(x,z,p,b),(y,z,r,min(Q-{a,c}))])
        sol.extend([l,h,c])
    verify(T,sol)
    check(len(adj(T))==84)
    for r,a in product(range(3),range(1,5)):
        check(any(i in targets and len(set(H))==2 for i,H in four(T,r,a)))
    print("mother",len(adj(T)),len(T),"12 triangle pairs OK; full lists",''.join(map(str,sol)))
    # Exhaust all assignments at the four dangling lines of one Petersen gadget.
    edges=[(0,1),(1,2),(2,3),(5,7),(7,4),(4,6)]+[(i,i+4) for i in range(4)]
    edges+=[(0,8),(3,9),(5,10),(6,11)]
    def exists(g):
        U=[0]*12
        for (x,y),a in zip(edges[10:],g):U[x]=1<<a
        def rec(i):
            if i==10:return True
            x,y=edges[i]
            for c in (1,2,4):
                if c&(U[x]|U[y]):continue
                U[x]|=c;U[y]|=c
                b=rec(i+1);U[x]^=c;U[y]^=c
                if b:return True
            return False
        return rec(0)
    for g in product(range(3),repeat=4):
        check(exists(g)==(g[0]==g[1] and g[2]==g[3]))
    print("Petersen ports 81 checked, 9 accepted")

def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

def link(p,i,j,m):
    # Coefficient after contributing i,j at the two degree-three ends.
    w=1
    for u in range(p-1):
        r=1+int(u in m)-i
        if not 0<=r<=1:return 0
        if not r:w=-w
        i=1-r
    return w if i+j==1+int(p-1 in m) else 0

def poly(p,q,m,l,same):
    x=0
    for a,b in product(permutations(range(3)),repeat=2):
        i,j,u=a;k,t,v=b
        if u+v==2:
            x+=sign(a)*sign(b)*(link(p,i,k,m)*link(q,j,t,l) if same else link(p,i,j,m)*link(q,k,t,l))
    return x

def direct(p,q,m,l,same):
    # Separate multiplication of the line-graph factors with truncation.
    lim=tuple([1+int(i in m) for i in range(p)]+[1+int(i in l) for i in range(q)]+[2])
    pairs=[(i,i+1) for i in range(p+q-1) if i!=p-1]
    ends=((0,p),(p-1,p+q-1)) if same else ((0,p-1),(p,p+q-1))
    for s,t in ends:pairs+=list(combinations((s,t,p+q),2))
    return multiply(lim,pairs)

def multiply(lim,pairs):
    D={(0,)*len(lim):1}
    for i,j in pairs:
        W=defaultdict(int)
        for z,c in D.items():
            if c==0:continue
            for v,k in ((i,1),(j,-1)):
                if z[v]<lim[v]:
                    y=list(z);y[v]+=1;W[tuple(y)]+=c*k
        D=W
    return D.get(lim,0)

def check_poly():
    total=small=0
    for same in (False,True):
        for p,q in product(range(2,13),repeat=2):
            if same and (p+q)%2:continue
            if not same and (p<4 or p%2 or q<4 or q%2):continue
            for i,j in combinations(range(p+q),2):
                m={z for z in (i,j) if z<p};l={z-p for z in (i,j) if z>=p}
                x=poly(p,q,m,l,same)
                a=bool(m&{0,p-1});b=bool(l&{0,q-1})
                e=len(m&{0,p-1})+len(l&{0,q-1})
                if not same:expected=(2*e if not (m and l) else int(a and b))
                elif not (m and l) or e<2:expected=e
                elif (0 in m)==(0 in l):expected=2
                else:expected=3 if p%2 else 1
                check(abs(x)==expected)
                if p+q<=12:
                    check(direct(p,q,m,l,same)==x);small+=1
                total+=1
    print("AT two marked positions",total,"direct polynomial products",small)

def check_steps():
    # Select a side at each chord. Directly multiply all adjacency factors
    # for each distinct approved exponent vector on the 6- and 8-cycles.
    for n in (6,8):
        E=[(i,(i+1)%n) for i in range(n)]
        S=[e for e in combinations(range(n),2) if e not in E and e[::-1] not in E]
        def arms(v):return {(v-1)%n,v}
        total=touch=0
        for h in (2,3):
            for M in combinations(S,h):
                if len(set.union(*map(set,M)))!=2*h:continue
                inc=adj([(*e,0,1) for e in E+list(M)])
                pairs=[z for v in inc.values() for z in combinations(v,2)]
                seen=set()
                for bits in product(range(2),repeat=h):
                    A=[arms(e[b]) for e,b in zip(M,bits)]
                    B=[arms(e[1-b]) for e,b in zip(M,bits)]
                    marks=frozenset().union(*A)
                    if len(marks)!=2*h or marks in seen:continue
                    if not any(all(not (B[i]&A[j]) for i,j in combinations(order,2))
                               for order in permutations(range(h))):continue
                    seen.add(marks)
                    lim=tuple(1+int(i in marks or i>=n) for i in range(n+h))
                    check(abs(multiply(lim,pairs))==2)
                    total+=1
                    touch+=int(any(Z&marks for Z in B))
        print('ordered reductions on',n,'cycle:',total,'including touching',touch)

def check_price_gap():
    for s in (1,2,5):
        n=12*s
        miss=[1,1,3,4,4,2,2,4,4,3,3,3]
        row=[(1,6,4),(4,0,3),(8,2,3),(3,7,3),(5,10,3),(9,11,3)]
        T=[(i,(i+1)%n,i%2,miss[i%12]) for i in range(n)]
        T+=[(i+x,i+y,2,w) for i in range(0,n,12) for x,y,w in row]
        F=fix(T,2,4)
        C=list(map(int,'431231313212'*s+'214444'*s))
        verify(T,C)
        check({e for e in F if C[e]!=4}==set(range(n+1,n+6*s,6)))
        check(budget(T,F,4)[0]==2*s)
        D=set(range(n+1,n+6*s,6))|set(range(n+2,n+6*s,6))
        check(budget(T,F-D,4)[0]==0)
        if s==1:
            check(not solve(T,F,4))
            check({j for j in F if solve(T,F-{j},4)}=={13,14,15})
        print('price example',n,'witness',s,'ordered certificate',2*s)

def check16():
    s='O???C@_cN?H_I_B_Ag?e?'
    R='012120201201012201021102';W='141344141311343442111434'
    bits=''.join(format(ord(x)-63,'06b') for x in s[1:])
    L=[(i,j) for j in range(16) for i in range(j)]
    T=[(u,v,int(R[i]),int(W[i])) for i,(u,v) in enumerate(e for e,b in zip(L,bits) if b=='1')]
    verify(T);print("16 vertex cuts",connectivity(T))
    sols=[(r,a) for r,a in product(range(3),range(1,5)) if solve(T,fix(T,r,a),a)]
    check(sols==[(0,2),(2,2)])
    print("16 successes",sols)

if __name__=='__main__':
    check24()
    mother()
    check_poly()
    check_steps()
    check_price_gap()
    check16()
    print("OK")
