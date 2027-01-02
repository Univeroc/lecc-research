"""Exact list colouring by eliminating edge variables. Edges have distinct IDs."""
from itertools import product
from random import Random
H=[tuple(map(int,e)) for e in '01 02 03 14 15 24 26 37 38 45 57 68 69 79 89'.split()]
def build(m,ops):
    assert m>=3
    V={v:[] for v in range(2*m)}
    order=[]
    for i in range(m):
        for d in range(3):
            e=len(order)
            order.append(e)
            V[i].append(e)
            V[m+(i+d)%m].append(e)
    nxt=2*m
    for v,cut,perm in ops:
        ext=V.pop(v)
        nodes={i:nxt+j for j,i in enumerate(x for x in range(10) if x!=cut)}
        nxt+=9
        V.update({x:[] for x in nodes.values()})
        links=iter(ext[j] for j in perm)
        for a,b in H:
            if cut in (a,b):
                V[nodes[b if a==cut else a]].append(next(links))
            else:
                e=len(order)
                order.append(e)
                V[nodes[a]].append(e)
                V[nodes[b]].append(e)
    return V,order[:3*m-1:-1]+order[:3*m]
def solve(V,order,L):
    buckets={e:[] for e in order}
    pos={e:i for i,e in enumerate(order)}
    def put(S,R):
        if S:buckets[min(S,key=pos.get)].append((S,R))
    for row in V.values():
        S=tuple(row)
        put(S,{t for t in product(*(L[e] for e in S)) if len(set(t))==len(t)})
    stack=[]
    width=0
    for e in order:
        F=buckets.pop(e)
        B=tuple(sorted(set().union(*(S for S,R in F))-{e}))
        width=max(width,len(B))
        T={}
        for t in product(*(L[j] for j in B)):
            a=dict(zip(B,t))
            for x in L[e]:
                a[e]=x
                if all(tuple(a[j] for j in S) in R for S,R in F):
                    T[t]=x
                    break
        if not T:return None,width
        stack.append((e,B,T))
        put(B,set(T))
    a={}
    for e,B,T in reversed(stack):a[e]=T[tuple(a[j] for j in B)]
    return a,width
if __name__=='__main__':
    rng=Random(177)
    for m,n in [(3,0),(3,2),(4,1),(30,0),(100,0)]:
        ops=[(0 if not j else 2*m+9*(j-1),j%10,(2,0,1)) for j in range(n)]
        V,O=build(m,ops)
        assert sorted(e for R in V.values() for e in R)==sorted(O*2)
        for q in (3,5):
            L={e:rng.sample(range(q),3) for e in O}
            a,w=solve(V,O,L)
            assert a and all(a[e] in L[e] for e in O)
            assert all(len({a[e] for e in R})==3 for R in V.values())
            print(m,n,q,len(a),w,flush=True)
def width(V,O):
    G={e:set() for e in O}
    for R in V.values():
        for e in R:G[e].update(set(R)-{e})
    w=0
    for e in O:
        B=G.pop(e)
        w=max(w,len(B))
        for j in B:
            G[j].remove(e)
            G[j].update(B-{j})
    return w
if __name__=='__main__':
    from itertools import permutations
    print('widths',sorted({width(*build(8,[(0,i,p)])) for i in range(10) for p in permutations(range(3))}))
