from dvorak import matrix,E
A=matrix(E)
B=[s for s in range(1,4096) if all(sum(x for j,x in enumerate(row) if s>>j&1)==0 for row in A)]
def cover(r,choices):
 if not any(r):
  yield ()
  return
 k=next(i for i,x in enumerate(r) if x)
 for s in choices:
  if not s>>k&1:continue
  left=[x-(s>>i&1) for i,x in enumerate(r)]
  if min(left)<0:continue
  for tail in cover(left,[t for t in choices if s&t and (t>=s or not t>>k&1) and all(x or not t>>i&1 for i,x in enumerate(left))]):
   yield (s,)+tail
from collections import Counter
print(Counter(map(len,cover([3]*12,B))))
exceptions=[7,56,73,146,292,1792,2688,3136,3584,4032]
assert not list(cover([3]*12,exceptions))
print('Pairwise intersecting covers after both filters: 0')
