from verify_port_collision import E,ports,sides,solve,product,combinations
from itertools import permutations
from collections import Counter
stats=Counter()
total=0
B={0,1,2}
for a,b in combinations(E,2):
 if not (set(a)&set(b))-set(ports):continue
 if set(b)&set(ports):a,b=b,a
 assert not set(b)&set(ports)
 for w in permutations(range(6),3):
  D={e:B.copy() for e in E}
  for j in range(3):
   for e in sides[j]:D[e].discard(w[j])
  for n in range(3):
   for U in combinations(D[a],2-n):
    for V in combinations(B,2):
     D1=D.copy()
     D1[a]=set(U)|set(range(6,6+n))
     D1[b]=set(V)|{6}
     total+=1
     if not solve(D1):
      key=n,len(D[a])
      if not stats[key]:print(a,b,w,U,V)
      stats[key]+=1
print(total,stats)
assert total==54000 and not stats

