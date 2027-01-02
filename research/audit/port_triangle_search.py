from verify_port_collision import E,ports,sides,solve,product,combinations
from itertools import permutations
C=set(range(4))
def test(L,h,rev):
 a,b=sides[h][::rev]
 R=C.copy()
 cert=[]
 for p,q,y,z in product(C,repeat=4):
  if p==q or p==y or q==z or p not in L[a] or q not in L[b]:continue
  if R and R<={p,q,y,z}:continue
  D={e:s.copy() for e,s in L.items()}
  D[a]={p};D[b]={q}
  for e in sides[(h+1)%3]:D[e].discard(y)
  for e in sides[(h+2)%3]:D[e].discard(z)
  if not solve(D):
   cert.append((p,q,y,z))
   R&={p,q,y,z}
   if len(R)<3:return cert
for n in range(1,6):
 for F in combinations(E,n):
  L={e:C-{0 if e in F else 3} for e in E}
  W=[test(L,h,r) for h in range(3) for r in (1,-1)]
  if all(W):
   print(F,W);quit()
 print('done',n,flush=True)
