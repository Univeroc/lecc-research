from verify_port_collision import E,ports,sides,product,combinations
from functools import lru_cache
C=set(range(4))
U=(1<<32768)-1
M={}
for i,e in enumerate(E):
 t=1<<i
 m=U//((1<<t)+1)
 M[e]=[m,U,U,U^m]
for h in range(3):
 a,b=sides[h]
 rest=[e for e in E if e not in (a,b)]
 Y,Z=ports[(h+1)%3],ports[(h+2)%3]
 order=[]
 seen=set(a+b)
 while rest:
  e=max(rest,key=lambda e:len(set(e)&seen))
  order.append(e);seen.update(e);rest.remove(e)
 @lru_cache(None)
 def dp(i,state):
  if i==13:return U
  e=order[i]
  u,v=e
  r=0
  for c in C:
   if (state[u]|state[v])>>c&1:continue
   s=list(state)
   s[u]|=1<<c;s[v]|=1<<c
   for k in (u,v):
    if not any(k in f for f in order[i+1:]):s[k]=0
   r|=M[e][c]&dp(i+1,tuple(s))
  return r
 good=[[U]*4 for _ in range(2)]
 for p,q,y,z in product(C,repeat=4):
  if p==q:continue
  avail=C-{p,q,y,z}
  if not avail:continue
  s=[0]*12
  for e,c in [(a,p),(b,q)]:
   for v in e:s[v]|=1<<c
  s[Y]|=1<<y;s[Z]|=1<<z
  bad=M[a][p]&M[b][q]&~dp(0,tuple(s))
  for j,(l,r) in enumerate([(p,q),(q,p)]):
   if l==y or r==z:continue
   for d in C:
    if avail-{d}:good[j][d]&=~bad
 if h==0:total=0
 for row in good:
  for mask in row:total|=mask
 print(h,[[m.bit_count() for m in row] for row in good],total.bit_count(),flush=True)
print('miss',32768-total.bit_count(),(U^total)&-(U^total) if total!=U else 0)
assert total==U
