from itertools import permutations, product
from collections import Counter
E=[(0,1),(0,4),(5,7),(5,8),(1,2),(2,3),(3,4),(6,8),(7,9),(9,6),(1,6),(2,7),(3,8),(4,9)]
keep=[1,2,3,4,6,7,8,9]
S={v:[i for i,e in enumerate(E) if v in e] for v in keep}
P=Counter()
def go(j,T,sg):
 if j==len(keep):
  if min(T[4:])>=2:P[tuple(T)]+=sg
  return
 v=keep[j]
 for p in permutations(range(3)):
  N=T.copy()
  for i,a in zip(S[v],p):
   N[i]+=a
   if i>=4 and max(E[i])==v and N[i]<2:break
  else:go(j+1,N,sg*(1 if p in [(0,1,2),(1,2,0),(2,0,1)] else -1))
go(0,[0]*14,1)
for d in range(5):
 print(d,Counter(v for k,v in P.items() if v and sum(k[:4])==d),sum(1 for k,v in P.items() if v and sum(k[:4])==d and v!=P[(k[1],k[0])+k[2:]]))
print(Counter(k[:4] for k,v in P.items() if v and sum(k[:4])==2))
print(Counter(k[:4] for k,v in P.items() if v and sum(k[:4])==2 and v!=P[(0,2)+k[2:]] and sum(k[:2])==2))
# Canonical monomial splits have equal coefficients for every internal power vector.
for k,v in list(P.items()):
 if not v:continue
 a=sum(k[:2]);b=sum(k[2:4])
 assert max(a,b)<=2
 for i,j in product(range(a+1),range(b+1)):
  assert P[(i,a-i,j,b-j)+k[4:]]==v
assert P[(0,2,0,2)+(2,)*10]==-2
print("PASS",sum(bool(v) for v in P.values()))
