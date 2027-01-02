from direct_palette_map import *
from itertools import product
for k in (2,3):
 B=list(range(k))
 count=0
 for L in product(list(map(set,combinations(range(k+2),k))),repeat=k):
  n,out=construct([(0,1)]*k,B,L,B)
  if n<k*(k-1):
   assert out
   count+=1
  sols=set()
  for p in permutations(B):
   c=tuple(a if a in l else sorted(l-set(B))[sorted(set(B)-l).index(a)] for a,l in zip(p,L))
   if len(set(c))==k:sols.add(c)
  assert out is None or tuple(out) in sols
 print(k,count)
