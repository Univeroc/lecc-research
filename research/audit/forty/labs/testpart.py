from itertools import product, combinations
from pysat.solvers import Solver
import networkx as nx
def partitions(es):
 n=max(max(e) for e in es)+1
 ds=[[0]*n,[0]*n]
 sets=[[],[]]
 def go(i):
  if i==len(es):
   comps=[]
   for p in (0,1):
    g=nx.MultiGraph()
    for j in sets[p]:
     g.add_edge(*es[j],idx=j+1)
    if not nx.is_bipartite(g):return
    for vs in nx.connected_components(g):
     comps.append(tuple((1 if p else -1)*d['idx'] for _,_,d in g.subgraph(vs).edges(data=True)))
   yield comps
   return
  a,b=es[i]
  for p in range(2):
   if ds[p][a]>=2 or ds[p][b]>=2:continue
   ds[p][a]+=1;ds[p][b]+=1;sets[p].append(i)
   yield from go(i+1)
   sets[p].pop();ds[p][a]-=1;ds[p][b]-=1
 yield from go(0)
def check(es):
 m=len(es);s=Solver(name='g4');s.add_clause([1]);z=m
 for t,comps in enumerate(partitions(es)):
  c=[]
  for vs in comps:
   for x,y in combinations(vs,2):
    z+=1;c.append(z);s.add_clause([-z,-x]);s.add_clause([-z,-y])
  s.add_clause(c)
  if t%100==0 and not s.solve():return 'OK',t
 if s.solve():
  return 'obstruct',t,[int(a>0) for a in s.get_model()[:m]],es
 return 'OK',t
if __name__=='__main__':
 for g in [nx.complete_graph(4),nx.complete_bipartite_graph(3,3),nx.circular_ladder_graph(3),nx.circular_ladder_graph(4),nx.circular_ladder_graph(5),nx.circular_ladder_graph(6)]:
  print(len(g),check(list(g.edges())),flush=True)
