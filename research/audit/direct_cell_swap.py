from itertools import combinations,permutations
def repair(p,F):
 p=list(p)
 cells=set().union(*F)
 def hits():
  return [f for f in F if all(p[i]==a for i,a in f)]
 while (bad:=hits()):
  i,a=next((i,a) for i,a in bad[0] if sum(j==i or b==a for j,b in cells)<len(p))
  j=next(j for j,b in enumerate(p) if (i,b) not in cells and (j,a) not in cells)
  p[i],p[j]=p[j],p[i]
  assert len(hits())<len(bad)
 return p
k=6
B=set(range(k))
F=[]
for i,j in combinations(range(k),2):
 for d in (0,1):
  for e in (0,1):
   a,b=(i+d)%k,(j+e)%k
   if a!=b:F.append({(i,a),(j,b)})
assert len(F)==54
for p in permutations(range(k)):
 q=repair(p,F)
 for f in F:
  colors=[q[i] if q[i] in B-{a} else k for i,a in f]
  assert len(set(colors))==2
print(len(F),720)
