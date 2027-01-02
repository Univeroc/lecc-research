from itertools import combinations
from functools import lru_cache
for k in range(3,9):
 T=frozenset(range(k-1))
 @lru_cache(None)
 def fill(A,B,S):
  if not S:return True
  h=min(S)
  return any((x==h or y==h or x==y) and fill(A-{x},B-{y},S-{h}) for x in A for y in B)
 for r in range(2,k):
  S=frozenset(range(r,k-1))
  i=0
  M=(T-{i})|{k,k+1}
  bad=set()
  for j in T:
   A=(T-{j})|{k}
   B=(T-{j})|{k+1}
   if not any(len(M-set(x)-set(y))>=k-r and fill(A-set(x),B-set(y),S) for x in combinations(A,r) for y in combinations(B,r)):
    bad.add(j)
  assert bad=={i},(k,r,bad)
 print(k,'ok')
