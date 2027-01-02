from itertools import combinations
from pysat.solvers import Solver
import random, networkx as nx
def check(G,S):
 E=list(G.edges()); Y=set(E)-set(S);s=Solver(name='g4')
 st={v:[e for e in Y if v in e] for v in G}
 l=lambda e,c:E.index(e)*3+c+1
 for e in Y:s.add_clause([l(e,c) for c in range(3)])
 for v,ii in st.items():
  for e,f in combinations(ii,2):
   for c in range(3):s.add_clause([-l(e,c),-l(f,c)])
 for u,v in S:
  for e in st[u]:
   for f in st[v]:s.add_clause([-l(e,0),-l(f,0)])
 ok=s.solve();s.delete();return ok
def gen(n):
 G=nx.cycle_graph(n); V=list(G)
 while True:
  random.shuffle(V);R=list(zip(V[::2],V[1::2]))
  if all(not G.has_edge(u,v) for u,v in R):
   G.add_edges_from(R);return G
if __name__=='__main__':
 random.seed(4)
 for n in range(4,52,2):
  for i in range(900):
   G=gen(n)
   S=list(G.edges());random.shuffle(S);taken=set();A=[]
   for u,v in S:
    if u not in taken and v not in taken and random.random()<.7:
     A.append((u,v));taken.update([u,v])
   if not check(G,A):
    print('fail',n, list(G.edges()),A);quit()
  print(n,flush=True)
