from itertools import permutations, combinations, combinations_with_replacement
from collections import defaultdict
for k in (3,):
 for t in range(k+1):
  A=tuple(range(k));B=tuple(range(k-t,2*k-t))
  L=list(combinations(range(2*k-t),k))
  masks=[]
  for i in range(k):
   masks.append([sum(1<<j for j,(a,b) in enumerate((a,b) for a in permutations(A) for b in permutations(B)) if set(l)-(set(A)-{a[i]})-(set(B)-{b[i]})) for l in L])
  def groups(i,n):
   D=defaultdict(dict)
   for w in combinations_with_replacement(range(len(L)),n):
    count=tuple(2*sum(c in L[j] for j in w)-n*((c in A)+(c in B)) for c in range(2*k-t))
    m=(1<<36)-1
    for j in w:m&=masks[i][j]
    D[count][m]=w
   return D
  for sizes in [(2,2,2),(4,2,0),(6,0,0),(3,3,1),(5,1,1)]:
   D,E,F=[groups(i,n) for i,n in enumerate(sizes)]
   bad=[(D[c][x],E[c][y],F[c][z]) for c in D.keys()&E.keys()&F.keys() for x in D[c] for y in E[c] for z in F[c] if not x&y&z]
   print(t,sizes,len(bad),[[L[j] for j in row] for row in bad[0]] if bad else '')
