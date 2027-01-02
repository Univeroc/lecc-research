from itertools import combinations,product
from random import Random
import networkx as nx
rng=Random(177)
F=list(map(set,combinations(range(5),3)))
def graph(n):
    G=nx.complete_graph(4)
    for j in range(4,n,2):
        v=rng.choice(list(G))
        a,b,c=G[v]
        G.remove_edges_from([(v,b),(v,c)])
        G.add_edges_from([(j,b),(j+1,c),(j,v),(j+1,v),(j,j+1)])
    return G
def rows(G):
    def rec(V,M):
        if not V:
            H=G.copy()
            H.remove_edges_from(M)
            if nx.is_bipartite(H):yield M
            return
        v=min(V)
        for w in set(G[v])&V:yield from rec(V-{v,w},M+[(v,w)])
    return list(rec(set(G),[]))
def data(E,M):
    I=[E.index(tuple(sorted(e))) for e in M]
    d={v:i for i,j in enumerate(I) for v in E[j]}
    return I,[(d[v],d[w],j) for j,(v,w) in enumerate(E) if j not in I]
def score(L,D):
    I,R=D
    return sum(all(a==b or a not in L[j] or b not in L[j] for x,y,j in R for a,b in [(c[x],c[y])]) for c in product(*(L[i] for i in I)))
if __name__=='__main__':
    for k in range(20):
        G=graph(10)
        E=sorted(tuple(sorted(e)) for e in G.edges)
        D=[data(E,M) for M in rows(G)]
        assert len(D)==3
        L=rng.choices(F,k=len(E))
        def val():return [score(L,d) for d in D]
        s=val()
        for _ in range(600):
            i=rng.randrange(len(E))
            old=L[i];L[i]=rng.choice(F)
            t=val()
            if sum(t)<=sum(s) or rng.random()<.035:s=t
            else:L[i]=old
            if not sum(s):
                print(E,L,s);quit()
        print(k,s,flush=True)
