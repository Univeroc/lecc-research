from itertools import product
count=0
for n in range(1,10):
 for x in product((0,1),repeat=n):
  for l,r in product((0,1),repeat=2):
   choices=[(2,) if a else (0,1) for a in x]
   ok=any(not(l and v[0]==0 or r and v[-1]==1) and (1,0) not in zip(v,v[1:]) for v in product(*choices))
   assert ok==bool(any(x) or not(l and r))
   count+=1
print(count)
