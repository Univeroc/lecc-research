from verify_port_collision import E,ports,sides,solve,product
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def check(masks):
 return solve({e:{x for x in range(5) if m>>x&1} for e,m in zip(E,masks)})
stats=Counter()
for pattern in product(range(7),repeat=3):
 bad=[]
 for word in product(*(range(5 if a else 4) for a in pattern)):
  D=dict.fromkeys(E,7)
  for i,(a,x) in enumerate(zip(pattern,word)):
   if a:D[sides[i][(a-1)//3]]=23^(1<<((a-1)%3))
   for e in sides[i]:D[e]&=~(1<<x)
  if not check(tuple(D.values())):bad.append(word)
 flexible=[]
 for i in range(3):
  fibers=Counter(w[:i]+w[i+1:] for w in bad)
  if max(fibers.values(),default=0)<=1 and all(w[i]!=3 for w in bad):flexible.append(i)
 key=sum(bool(a) for a in pattern),len(bad),len(flexible)
 if not stats[key]:print(key,pattern,bad[:6],flexible)
 stats[key]+=1
print(stats)
assert stats=={(0,30,0):1,(1,3,3):18,(2,0,3):99,(2,1,3):9,(3,0,3):216}
