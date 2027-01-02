from rel import *
from itertools import combinations
import networkx as nx
L=['123', '012', '123', '012', '023', '012', '023', '123', '123', '013', '023', '023', '123', '013', '012', '012']
R=calc(B,[0,1,2,3],L,['01234']*4)
assert set(product('01234',repeat=4))-R=={tuple('0101'),tuple('0110')}
print('forbidden',set(product('01234',repeat=4))-R)
T=list(combinations('0123',3))
m=9
for a,b,c,d in product(T,repeat=4):
 G=nx.Graph()
 U=list(product(a,b))
 G.add_nodes_from(U)
 for x,y in U:
  for z,w in product(c,d):
   if (x,y,z,w) in R:G.add_edge((x,y),(z,w,1))
 m=min(m,sum(all((x,y,z,w) in R for z,w in product(c,d)) for x,y in U))
 assert len(nx.bipartite.hopcroft_karp_matching(G,top_nodes=U))==18
print('min full rows',m)
