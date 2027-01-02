from itertools import product,combinations
from collections import Counter
A=(0,1,2)
def calc(B):
 sol=[]
 for f in product(B,*([A]*8)):
  s=1
  for r in [f[i::3] for i in range(3)]+[f[i:i+3] for i in (0,3,6)]:
   if len(set(r))<3:
    s=0
    break
   s*=(-1)**sum(r[i]>r[j] for i,j in combinations(range(3),2))
  if s:sol.append((f,s))
 def coeff(E):
  d=Counter()
  for f,s in sol:d[tuple(f[i] for i in E)]+=s
  return d
 assert sum(s for f,s in sol)==0
 single=[i for i in range(9) if any(coeff((i,)).values())]
 r=len(set(A)&set(B))
 assert len(sol)==36-8*r
 assert single==([4,5,7,8] if r in (1,2) else [])
 for i in (4,5,7,8):
  for x in A:assert coeff((i,))[(x,)]==(-1)**(i//3+i%3)*(r-3*(x in B))
 assert any(coeff((4,8)).values())
for B in combinations(range(6),3):calc(B)


