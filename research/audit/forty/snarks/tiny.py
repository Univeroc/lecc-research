from itertools import product
from random import Random
from explore import E
def solve(L):
 A=[0]*10
 def go(K):
  if not K:return True
  n=99
  for i in K:
   x,y=E[i]
   o=L[i]-listused[x]-listused[y]
   if not o:return False
   if len(o)<n:n=len(o);j=i;O=o
  a,b=E[j]
  for z in O:
   listused[a].add(z);listused[b].add(z)
   if go(K-{j}):return True
   listused[a].remove(z);listused[b].remove(z)
  return False
 listused=[set() for _ in range(10)]
 return go(set(range(4,14)))
r=Random(1)
for p in [[4,8],[4,11],[10,8],[10,11],[4,10],[4,10,8],[4,10,8,11]]:
 long=set(p+[5,9])
 for c in product(range(3),repeat=10-len(long)):
  it=iter(c);L=[None]*4+[set(range(3))- (set() if i in long else {next(it)}) for i in range(4,14)]
  if not solve(L):print(p,'fails',c);break
 else:print(p,'q3 ok')
