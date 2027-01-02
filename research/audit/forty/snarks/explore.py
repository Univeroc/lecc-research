from itertools import product
from random import Random
P=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)]
keep=sorted(set(range(10))-{0,5})
E=[(a,b) for a in (0,5) for b in keep if (a,b) in P or (b,a) in P]+[x for x in P if set(x).issubset(keep)]
def solve(L):
 R=set();avail={v:set() for v in keep};A=[-1]*14
 def recur(K):
  if not K:R.add(tuple(A[:4]));return
  n=9
  for i in K:
   a,b=E[i];opts=L[i]-avail[b]
   if i>=4:opts-=avail[a]
   if len(opts)<n:
    if not opts:return
    n=len(opts);j=i;O=opts
  a,b=E[j]
  for z in O:
   A[j]=z
   avail[b].add(z)
   if j>=4:avail[a].add(z)
   recur(K-{j})
   avail[b].remove(z)
   if j>=4:avail[a].remove(z)
 recur(set(range(14)))
 return R

def rules(a,b):
 return [[(x,y) for y in b] for x in a]+[[(x,y) for x in a] for y in b]+([[(x,x) for x in a]] if a==b else [])
def check(m):
 L=[set(range(4))-{x} for x in m];R=solve(L);c=any(all(a+b in R for a,b in product(x,y)) for x,y in product(rules(*L[:2]),rules(*L[2:4])))
 if not c:print('failure',m,'size',len(R));return False
 return True
if __name__=='__main__':
 r=Random(5)
 for t in range(1,15):
  for i in range(100):
   p=r.sample(range(14),t);m=[3]*14
   for j in p:m[j]=r.randrange(3)
   if not check(m):break
  else: print(t,'OK')
