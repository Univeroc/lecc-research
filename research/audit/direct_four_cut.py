from itertools import permutations,product,combinations
from collections import Counter
p=list(permutations(range(3)))
def sign(x):
 return (-1)**sum(x[i]>x[j] for i,j in combinations(range(3),2))
edges=[(i,j) for i in range(6) for j in range(i//3*3,i//3*3+3) if (i,j) not in [(0,0),(3,3)]]+[(0,0),(3,3)]
L=[[a for a,(i,j) in enumerate(edges) if i==v] for v in range(6)]
R=[[a for a,(i,j) in enumerate(edges) if j==v] for v in range(6)]
def coeff(shift):
 total=0
 for rows in product(p,repeat=6):
  x=dict(t for a,b in zip(L,rows) for t in zip(a,b))
  y=[tuple(2+shift.get(a,0)-x[a] for a in b) for b in R]
  if all(t in p for t in y):
   from math import prod
   total+=prod(sign(t) for t in list(rows)+y)
 return total

from math import prod
sol=[]
for rows in product(p,repeat=6):
 x=dict(t for a,b in zip(L,rows) for t in zip(a,b))
 y=[tuple(x[a] for a in b) for b in R]
 if all(t in p for t in y):
  sol.append((x,prod(sign(t) for t in list(rows)+y)))
print(len(sol))
for n in range(4):
 vals=[]
 for subset in combinations(range(18),n):
  counts=Counter()
  for x,s in sol:
   counts[tuple(x[i] for i in subset)]+=s
  vals.extend(counts.values())
 print(n,max(map(abs,vals)))
 assert not any(vals)
print(coeff({0:-1,2:1,8:-1,10:1}))



