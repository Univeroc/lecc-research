from itertools import combinations,product
from block import B,P
from pysat.solvers import Glucose42
def static(q,targets,cap=50000):
 m=len(B)
 def v(i,c):return i*q+c+1
 pal=range(q)
 # solver1 list membership variables. each list contains 3 colors
 with Glucose42() as l,Glucose42() as r:
  for i in range(m):
   for cs in combinations(pal,q-2):l.add_clause([v(i,c) for c in cs])
   for cs in combinations(pal,4):l.add_clause([-v(i,c) for c in cs])
  for i,e in enumerate(B+P):
   r.add_clause([v(i,c) for c in pal])
   for a,b in combinations(pal,2):r.add_clause([-v(i,a),-v(i,b)])
   for j,f in enumerate((B+P)[:i]):
    if set(e)&set(f):
     for c in pal:r.add_clause([-v(i,c),-v(j,c)])
  for cnt in range(cap):
   if not l.solve():return ('UNSAT',cnt)
   L=l.get_model()
   neg=[i for i in L if i<0]
   for target in targets:
    if r.solve(assumptions=neg+[v(m+i,c) for i,c in enumerate(target)]):
     X=[i for i in r.get_model() if i>0 and i<=m*q]
     l.add_clause([-i for i in X])
     break
   else:
    return ('SAT',cnt,[''.join(str(c) for c in pal if L[v(i,c)-1]>0) for i in range(m)])
  return ('limit',cap)
if __name__=='__main__':
 for q in [4,5]:
  for t in [[(0,0,1,1)],[(0,1,0,1)],[(0,1,0,1),(0,1,1,0)],[(0,0,1,1),(0,0,2,2)],[(0,0,1,1),(0,0,2,2),(0,0,0,0)]]:
   print(q,t,static(q,t,10000),flush=True)
