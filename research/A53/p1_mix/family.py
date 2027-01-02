"""A three-state core with six-color arms. Ports 0,1,2. Edge IDs start at 0."""
from itertools import product,combinations
import sys,json
P=(1,2,3)
def legal(E,L,A):
    used=set()
    for (a,b),l,c in zip(E,L,A,strict=True):
        assert a!=b and c in l and len(set(l))==3
        for v in a,b:
            assert (v,c) not in used
            used.add((v,c))
def boxes(E,A):
    return {''.join(map(str,w)) for w in product(*(set(P)-{c for e,c in zip(E,A) if v in e} for v in range(3)))}
def triangle(w):
    for a,b,c in product((1,2,4),(1,2,4),(1,3,4)):
        if len({a,b,c})==3 and all(int(x) not in F for x,F in zip(w,((a,c),(a,b),(b,c)))):return (a,b,c)
def solutions(E,L,n,init=()):
    A=[0]*len(E)
    used=[set() for i in range(n)]
    for i,c in init:used[i].add(c)
    def rec(k):
        if k==len(E):
            yield tuple(A)
            return
        a,b=E[k]
        for c in L[k]:
            if c in used[a] or c in used[b]:continue
            used[a].add(c);used[b].add(c);A[k]=c
            yield from rec(k+1)
            used[a].remove(c);used[b].remove(c)
    yield from rec(0)
def core():
    E=[]
    G=[(1,3),(8,1),(8,4),(9,1),(9,4)]
    n=10
    for a,b,l,missing in [(3,0,3,3),(3,2,2,1),(3,4,2,2),(4,6,3,3),(4,8,2,1),
                           (5,0,3,1),(5,2,2,3),(5,6,2,2),(6,7,1,0),(7,1,1,3),(7,9,1,1)]:
        path=[a]+list(range(n,n+l-1))+[b]
        E.extend(zip(path,path[1:]))
        G.extend((i,missing) for i in path[1:-1])
        n+=l-1
    assert n==21 and len(E)==22 and len(G)==16
    A=list(solutions(E,[P]*len(E),n,G))
    assert len(A)==3
    S={next(iter(boxes(E+[(v,21+i) for i,(v,c) in enumerate(G)],z+tuple(c for v,c in G)))):z for z in A}
    assert set(S)=={'212','123','321'}
    return E,G,S
def matching(E,G):
    # Append the three root edges, labeled 1,2,3. Pair the vacant slots by color.
    T=next(solutions(E,[P]*len(E),21,enumerate(P)))
    free=[set(P) for v in range(21)]
    for v,c in enumerate(P):free[v].remove(c)
    for (a,b),c in zip(E,T):
        free[a].remove(c);free[b].remove(c)
    slots=[min(free[v]) if len(free[v])==1 else None for v,c in G]
    for i,(v,c) in enumerate(G):
        slots[i]=min(free[v]);free[v].remove(slots[i])
    pairs=[]
    for c in P:
        I=[i for i,z in enumerate(slots) if z==c]
        assert len(I)%2==0
        pairs.extend(zip(I[::2],I[1::2]))
    return T,slots,pairs
def wire(j,guard):
    if j==0:return guard,(1,2,3) if guard!=4 else (2,3,4)
    if j%2:return 5,(4,5,6)
    return 1,P
def build(k):
    assert k>=1
    E,G,S=core()
    T,slots,pairs=matching(E,G)
    E=E.copy(); L=[P]*len(E);T=list(T); S={t:list(z) for t,z in S.items()}
    n=21;chains={}
    def add(a,b,l,d,t):
        i=len(E)
        E.append((a,b));L.append(tuple(l));T.append(t)
        for z in S.values():z.append(d)
        return i
    for i,h in pairs:
        c=slots[i]
        assert c==slots[h]
        ends=[]
        for r in i,h:
            v,guard=G[r]
            chain=[]
            for j in range(k):
                d,l=wire(j,guard); other=sorted(set(l)-{d})
                u,w=n,n+1;n+=2
                e=add(v,u,l,d,c)
                par=other+[wire(j+1,guard)[0]]
                F=[add(u,w,par,x,y) for x,y in zip(other,sorted(set(P)-{c}))]
                chain.append((e,*F))
                v=w
            ends.append(v);chains[r]=chain
        d,l=wire(k,G[i][1]);z=add(*ends,l,d,c)
        chains[i].append((z,));chains[h].append((z,))
    assert n==21+32*k and len(E)==30+48*k
    H=E+[(a,n) for a in range(3)]
    legal(H,[P]*len(H),T+list(P))
    assert all(sum(v in e for e in H)==3 for v in range(n+1))
    for name,A in S.items():
        legal(E,L,A);assert boxes(E,A)=={name}
    # Free a 1 for the guard at port 1. Only single-edge components are used.
    Z=S["212"].copy()
    ch=chains[0]
    walk=[]
    def change(e,c):
        old=Z[e]
        assert old!=c and all(Z[f] not in (old,c) for f,F in enumerate(E) if f!=e and set(E[e])&set(F))
        Z[e]=c
        legal(E,L,Z)
        walk.append((e,old,c))
    for j in range(k,0,-1):
        e=ch[j][0]
        old=Z[e]
        change(e,min(set(L[e])-{old}))
        change(ch[j-1][1],old)
    assert boxes(E,Z)=={'212'}
    prepared=Z.copy()
    change(ch[0][0],1)
    assert boxes(E,Z)=={'232'} and triangle('232')
    return dict(k=k,n=n,E=E,L=L,T=T,starts=S,walk=walk,prepared=prepared,escape=Z,triangle=triangle('232'))
def show(z):
    return ''.join(map(str,z))
if __name__=='__main__':
    E,G,S=core();T,slots,pairs=matching(E,G)
    print('core',E,'guards',G,'T',show(T),'slots',show(slots),'pairs',pairs)
    print('core states',{s:show(z) for s,z in S.items()})
    for k in [1,2,3,8,25]:
        d=build(k)
        print('k, |W|, m, depth, starts per string',k,d['n'],len(d['E']),len(d['walk']),2**(16*k))
        if k==1:
            print('T',show(d['T']))
            for s,z in d['starts'].items():print('start',s,show(z))
            print('walk',d['walk'],'prepared',show(d['prepared']),'escape',show(d['escape']),'triangle',d['triangle'])
    if len(sys.argv)>1:
        k=int(sys.argv[1])
        with open(f'family{k}.json','w') as f:json.dump(build(k),f,indent=1)
