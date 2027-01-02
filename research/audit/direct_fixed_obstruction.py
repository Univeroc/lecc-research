from itertools import permutations
def instance(k):
 B=set(range(k))
 path=[]
 for a,b in permutations(range(k),2):
  path.extend([(0,B-{a}|{k}),(1,B-{b}|{k}),(2,B)])
 # attach k-star at last vertex, counting last edge as one spoke
 star=[(i,B) for i in range(k) if i!=2]
 return path,star
for k in range(3,9):
 path,star=instance(k)
 for p in permutations(range(k)):
  def color(edge):
   i,L=edge
   return p[i] if p[i] in L else k
  assert sum(color(path[j])==color(path[j+1]) for j in range(0,len(path),3))==1
 prev=-1
 for i,L in path:
  c=min(L-{prev})
  assert c in L and c!=prev
  prev=c
 used={prev}
 for i,L in star:
  used.add(min(L-used))
 assert len(used)==k
 print(k,len(path)+len(star))
for k in range(3,7):
 U=set(range(k+1))
 path=[]
 for t in sorted(U):
  B=U-{t}
  for a,b in permutations(sorted(B),2):
   path.extend([(0,U-{a}),(1,U-{b}),(2,B)])
 for t in sorted(U):
  for p in permutations(sorted(U-{t})):
   def mapped(e):
    i,L=e
    return p[i] if p[i] in L else t
   assert any(mapped(path[j])==mapped(path[j+1]) for j in range(0,len(path),3))
 print('all boards',k)
