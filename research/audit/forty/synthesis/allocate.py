import networkx as nx
# blocks C_i and B_i, i mod n, two parallel links to B_i, one each to B_(i+-1)
for n in [3,4,6,9,23]:
 E=[(i,(i+j)%n,j) for i in range(n) for j in (0,0,1,-1)]
 G=nx.Graph()
 for r,(i,j,k) in enumerate(E):
  for s in (0,1):G.add_edge(('b',j),('c',i,s),weight=1)
 M=nx.max_weight_matching(G,maxcardinality=True)
 assert len(M)==n
 print(n,len(M))
