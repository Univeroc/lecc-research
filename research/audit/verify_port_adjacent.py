from verify_port_collision import E,ports,sides,solve,product,combinations
from collections import Counter
stats=Counter()
for a,b in combinations(E,2):
 if not set(a)&set(b):continue
 for i,j in product(range(3),repeat=2):
  bad=[]
  for w in product(range(7),repeat=3):
   if len(set(w))<3:continue
   D={e:set(range(3)) for e in E}
   D[a]={0,1,2,4}-{i}
   D[b]={0,1,2,4}-{j}
   for h,v in enumerate(ports):
    for e in sides[h]:D[e].discard(w[h])
   if not solve(D):bad.append(w)
  common=set(a)&set(b)&set(ports)
  if common and i==j:
   h=ports.index(next(iter(common)))
   assert set(bad)=={w for w in product(range(7),repeat=3) if len(set(w))==3 and w[h]==4 and i in w}
  else:assert not bad
  key=bool(set(a)&set(b)&set(ports)),i==j,len(bad)
  if not stats[key]:print(key,a,b,i,j,bad[:5])
  stats[key]+=1
print(stats)

