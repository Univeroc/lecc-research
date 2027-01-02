"""Construct and verify simultaneous transfers on prescribed disjoint cycles.
Only the ordinary row and the cycle/matching partition enter the construction.
The checker recomputes components from edge identities without using signs.
"""
from itertools import combinations, product
from random import Random

def incidence(G):
    star = {}
    for e,(u,v) in enumerate(G):
        assert u != v
        for x in (u,v):
            star.setdefault(x,[]).append(e)
    return star

def pieces(G,F):
    # Return the component vertices, edges, and whether this is a cycle.
    star = incidence(G)
    left = set(F)
    while left:
        e = min(left)
        left.remove(e)
        stack = [e]
        V = set()
        for f in stack:
            for x in G[f]:
                V.add(x)
                for i in star[x]:
                    if i in left:
                        left.remove(i)
                        stack.append(i)
        assert all(sum(e in F for e in star[x]) <= 2 for x in V)
        assert len(stack) in (len(V),len(V)-1)
        yield V,stack,len(V)==len(stack)

def verify(G,F,X):
    E = set(range(len(G)))
    dest = F ^ X
    for H in [X,E-X]:
        for v,C,ring in pieces(G,H):
            assert len(dest.intersection(C)) <= 1
            if ring:
                assert len(C)%2==0 and not dest.intersection(C)

def transfer(G,M,D):
    I = incidence(G)
    E = set(range(len(G)))
    F = E - M
    mate = {}
    for v,row in I.items():
        assert len(row)==3 and len(M.intersection(row))==1 and len(D.intersection(row))==1
        mate[v] = next(iter(M.intersection(row)))
    sign = {v:'U' for v,e in mate.items() if e in D}
    diff = M ^ D
    while diff:
        e = min(diff)
        x = G[e][0]
        while e in diff:
            y = sum(G[e])-x
            if e in M:
                sign[x],sign[y]='O','I'
            diff.remove(e)
            x = y
            e = next((i for i in I[x] if i in diff),None)
    cuts = set()
    for V,C,ring in pieces(G,F):
        assert ring
        if len(C)%2==0:
            continue
        assert D.intersection(C)
        assert sum(sign[x]=='O' for x in V)==sum(sign[x]=='I' for x in V)>0
        suitable = [i for i in C if {sign[x] for x in G[i]} in ({'O'}, {'O','U'})]
        assert suitable
        cuts.add(suitable[0])
    ends = {v for e in cuts for v in G[e]}
    back = {e for e in M if set(G[e])<=ends}
    assert back<=D
    X=(F-cuts)|back
    verify(G,F,X)
    return X,cuts,back

def perfect(G):
    I=incidence(G)
    def visit(left,M):
        if not left:
            yield M
            return
        x=min(left)
        for e in I[x]:
            y=sum(G[e])-x
            if y in left:
                yield from visit(left-{x,y},M|{e})
    yield from visit(set(I),set())

def random_graph(rng,n):
    V=list(range(n))
    G=[]
    for i in range(3):
        rng.shuffle(V)
        G.extend(tuple(sorted(V[j:j+2])) for j in range(0,n,2))
    return G

def triangle_expansion(G):
    I=incidence(G)
    J={(e,x):3*x+k for x,es in I.items() for k,e in enumerate(es)}
    R=[(J[e,x],J[e,y]) for e,(x,y) in enumerate(G)]
    M=set(range(len(G)))
    D=set(range(len(G)//3))
    for v,row in I.items():
        for e in row:
            if e in D:
                D.add(len(R))
            R.append(tuple(J[i,v] for i in row if i!=e))
    return R,M,D

def enumerate_small(n):
    def visit(V):
        if not V:
            yield []
            return
        x=min(V)
        for y in sorted(V-{x}):
            for rest in visit(V-{x,y}):
                yield [(x,y),*rest]
    rows=list(visit(set(range(n))))
    runs=odd=reversed_count=0
    for R in product(rows,repeat=3):
        G=sum(R,[])
        for M in perfect(G):
            for j in range(3):
                D=set(range(j*n//2,(j+1)*n//2))
                _,cuts,back=transfer(G,M,D)
                runs+=1
                odd+=int(bool(cuts))
                reversed_count+=int(bool(back))
    print("ordered ordinary triples",n,len(rows)**3,"runs, odd, transfers",runs,odd,reversed_count,flush=True)

if __name__=="__main__":
    for n in (2,4,6):
        enumerate_small(n)
    rng=Random(173)
    for n in (4,8,14,20,32,50):
        for _ in range(40):
            G=random_graph(rng,n)
            H,M,D=triangle_expansion(G)
            X,C,B=transfer(H,M,D)
            assert len(C)==n and len(B)==n//2
        print("triangle expansion",3*n,"vertices",len(C),"cuts",len(B),"returns",flush=True)
