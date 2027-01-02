from probe2 import pairing
from itertools import product
import numpy as np
from scipy.optimize import linprog
def solve(n):
 b=(0,0,1,1,2,2)
 def typ(w):
  if any(w.count(i)%2 for i in range(3)):return -1
  d=sorted([sorted(b[j] for j in range(n) if w[j]==i) for i in range(3)],key=len)
  if len(d[-1])==6:return 0
  if len(d[-1])==4 and len(set(d[1]))==2:return 1
  if d[0]==d[1] and len(set(d[0]))==2 or d[1]==d[2] and len(set(d[1]))==2 or d[0]==d[2] and len(set(d[0]))==2:return 2
  return -1
 eq=[]
 for Z in product([0,1],repeat=n):
  if sum(Z)%2:continue
  W=[w for w in product(range(3),repeat=n) if all((z==1)==(a==2) for a,z in zip(w,Z)) and typ(w)!=-1]
  if not W:continue
  q=[]
  for p in pairing([i for i,z in enumerate(Z) if not z]):
   for w in W:
    G={w}
    for i,j in p:
     G|={tuple(a^(k==i or k==j) for k,a in enumerate(u)) for u in G}
    if G<=set(W) and G not in q:q.append(G)
  eq.append((W,q))
 l=3+sum(len(q) for W,q in eq)
 M=[];o=3
 for W,q in eq:
  for w in W:
   v=np.zeros(l);v[typ(w)]=-1
   for i,G in enumerate(q):v[o+i]=int(w in G)
   M.append(v)
  o+=len(q)
 r=linprog(np.ones(l),A_eq=M,b_eq=np.zeros(len(M)),bounds=[(1,1)]+[(0,None)]*(l-1),options={'threads':1})
 print(r.success,r.x[:3] if r.success else '',len(M))
solve(6)
