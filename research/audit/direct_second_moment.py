from fractions import Fraction as Q
from itertools import combinations
from math import prod
for k in range(3,9):
 A=tuple(2**i for i in range(k))
 def h(S):return (sum(S)**2+sum(x*x for x in S))//2
 for B in combinations(A+(2**k,2**(k+1)),k):
  w={t:sum(Q(prod((x-y)**2 for y in A if y!=t),prod(t-y for y in A if y!=t)*prod(x-y for y in B if y!=x)) for x in B) for t in A}
  for j,target in enumerate((0,(k-1)*(sum(B)-sum(A)),(k-2)*(h(B)-h(A))+(3-k)*sum(A)*(sum(B)-sum(A)))):
   assert sum((w[t]-1)*t**j for t in A)==target,(k,B,j)
  z=0
  for t in A:
   C=set(A)-{t}
   z+=(w[t]-1)*(Q(t*t)-Q(sum(x*x+2*t*x for x in C),k-1)+Q(2*sum(x*y for x in C for y in C if x!=y),(k-1)*(k-2)))/k
  assert z==Q(k*(h(B)-h(A))-(k+1)*sum(A)*(sum(B)-sum(A)),k-1)
 print(k,'ok')

