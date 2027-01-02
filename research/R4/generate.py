from itertools import combinations
import igraph as ig,networkx as nx
def key(n,es):
    g=ig.Graph(n,es)
    q=g.canonical_permutation();p=[q.index(i) for i in range(n)]
    return tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in es))
by={}
G={tuple(combinations(range(4),2))}
for n,target in zip(range(4,17,2),[1,2,5,19,85,509,4060]):
    print(n,len(G),flush=True)
    if len(G)>target:break
    with open('cubic%d.g6'%n,'wb') as f:
        for edges in sorted(G):
            g=nx.Graph()
            g.add_nodes_from(range(n));g.add_edges_from(edges)
            assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
            f.write(nx.to_graph6_bytes(g,header=False))
    if n==16:break
    by[n]=G
    H=set()
    # replace one edge by a diamond
    for r in (n-2,n-4):
        for es in by.get(r,[]):
            for x in es:
                a,b=x
                extra=[(r,r+2),(r,r+3),(r+1,r+2),(r+1,r+3),(r+2,r+3)]
                if n==r+2:extra.extend([(a,r),(b,r+1)])
                else:extra.extend([(r,r+4),(r+1,r+4),(r+4,r+5),(a,r+5),(b,r+5)])
                H.add(key(n+2,list(set(es)-{x})+extra))
    for e in G:
        for x,y in combinations(e,2):
            a,b=x;c,d=y
            H.add(key(n+2,list(set(e)-{x,y})+[(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)]))
    G=H
