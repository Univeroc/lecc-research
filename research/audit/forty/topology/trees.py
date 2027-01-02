from horizontal import *
trees=[[(0,1),(1,2),(2,3),(3,4),(4,5)],[(0,1),(0,2),(0,3),(3,4),(4,5)],[(0,1),(0,2),(2,3),(0,4),(4,5)],[(0,1),(0,2),(0,3),(1,4),(1,5)]]
for t in trees:
 h=Instance(t,[set(range(3))]*5)
 def b(x):return len(h.H(x).get(1,([],))[0])
 from collections import Counter
 z=Counter()
 for a in product(range(4),repeat=5):
  if a[0] or len(set(a))<2:continue
  dims=tuple(sum(1<<i for i,x in enumerate(a) if x!=j) for j in range(4))
  if all(map(b,dims)):
   z[tuple(sorted(map(a.count,range(4))))]+=1
   if not any(all(b(s^((s>>i&1)<<i)) for s in dims) for i in range(5)): print("hard",a)
 print(t,z)
