"""Python 3.10+, standard library. Tests for crossed anchors. Ports indexed 0..2."""
from itertools import product,combinations
from verify import direct
def solve(E,V,L,C):
    n=max(max(e) for e in E)+1
    D={}
    for i,p in enumerate(V):
        for J in combinations(range(len(E)),(n-1)//2):
            if len({p}|{x for e in J for x in E[e]})!=n:continue
            adj=[[] for _ in range(n+3)]
            edges=E+[(u,n+k) for k,u in enumerate(V)]
            rest=set(range(len(edges)))-set(J)-{len(E)+i}
            for e in rest:
                for x in edges[e]:adj[x].append(e)
            j,k=[r for r in range(3) if r!=i]
            def walk(x):
                path=[]
                while True:
                    f=next((e for e in adj[x] if e in rest),None)
                    if f is None:return path
                    rest.remove(f);path.append(f)
                    x=sum(edges[f])-x
            path=walk(n+j)
            cycles=[]
            while rest:cycles.append(walk(edges[next(iter(rest))][0]))
            if any(len(c)%2 for c in cycles):continue
            assert len(path)%2==0
            for a in C[i]:
                for cols in product(*(L[e] for e in J)):
                    h={p:a}
                    for e,b in zip(J,cols):
                        for x in E[e]:h[x]=b
                    lists=L+C
                    A=[set(s)-{h.get(x) for x in uv} for s,uv in zip(lists,edges)]
                    def run(chain,b):
                        S={b}
                        for e in chain[1:]:
                            if not S:break
                            S=A[e]-S if len(S)==1 else A[e]
                        return S
                    if any(not any(run(c,b)-{b} for b in A[c[0]]) for c in cycles):continue
                    T={(b,d) for b in A[path[0]] for d in run(path,b)}
                    if not T:continue
                    cost=sum(len(A[e])==1 for e in path)
                    if cost:
                        assert len(T)==len({b for b,d in T})*len({d for b,d in T})
                    else:
                        missing=set(product(A[path[0]],A[path[-1]]))-T
                        if len(missing)>1:
                            assert len(missing)<=3 and all(b==d for b,d in missing)
                    for b,d in T:
                        t=['']*3;t[i]=a;t[j]=b;t[k]=d
                        t=''.join(t)
                        v=(cost,J,cols,tuple(''.join(sorted(A[e])) for e in path))
                        if (i,t) not in D or v<D[i,t]:D[i,t]=v
    return D
def test(name,E,V,s):
    L=s.split();C=['123']*3
    d=solve(E,V,L,C)
    R={''.join(t) for t in direct(E,V,L,C)}
    for i in range(3):
        assert R=={t for j,t in d if i==j}
    print(name,len(R),[len({t for (i,t),v in d.items() if v[0]<=b}) for b in (0,1,2)])
    return d
if __name__=='__main__':
    H=[(0,1),(0,1),(1,2),(2,3),(2,4),(3,4)]
    X=[(0,4),(0,5),(1,3),(2,3),(1,4),(1,4),(2,5),(2,5),(0,6)]
    U=test('H',H,[0,3,4],'124 124 234 236 136 136')
    W=test('cyclic',H,[0,3,4],'234 234 134 136 126 126')
    test('H*',H,[0,3,4],'124 124 234 124 234 234')
    test('A1',[(0,1),(1,2),(2,0)],[0,1,2],'124 124 134')
    test('seven',X,[6,6,3],'123 124 124 123 134 134 234 234 123')
    cross={(t,i,j) for (i,t),v in U.items() for j in range(3)
           if i!=j and (j,t) in W and v[0]==W[j,t][0]==0}
    print('cross states',sorted({t for t,i,j in cross}))
    for t,i,j in sorted(cross):
        if t in ['213','111','112']:print(t,i,j,U[i,t],W[j,t])

    gap=test('gap',[(0,1),(1,2),(2,0)],[0,1,2],'134 123 124')
    assert {t for i,t in gap}-{t for (i,t),v in gap.items() if not v[0]}=={'111'}
    assert len({t for t,i,j in cross})==16
