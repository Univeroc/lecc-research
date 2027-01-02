from functools import lru_cache
import itertools as it
def c(a):
 return tuple(sorted(a))
def ok(t):
 return any(not any(x[p[i]] for i,x in enumerate(t)) for p in it.permutations(range(3)))
def prs(entries):
 if not any(entries):yield ();return
 i=next(k for k,x in enumerate(entries) if x)
 a=list(entries);a[i]-=1
 for j in range(i,6):
  if a[j]:
   a[j]-=1
   for f in prs(tuple(a)):yield ((i,j),)+f
   a[j]+=1
def test(m):
 @lru_cache(None)
 def bad(t):
  t=c(t)
  if ok(t):return False
  return True
 def clean(t):
  return c(t) 
 @lru_cache(None)
 def isgood(t):
  return not bad(t)
 V=[(i,j,k) for i in range(m[0]+1) for j in range(m[1]+1) for k in range(m[2]+1) if (i+j+k)%2==0]
 S={c((x,y,z)) for x,y in it.combinations_with_replacement(V,2) for z in [tuple(a-b-d for a,b,d in zip(m,x,y))] if z>=y and min(z)>=0 and bad(c((x,y,z)))}
 first=c(((0,0,0),(0,0,0),m))
 @lru_cache(None)
 def moves(x,y,z):
  poss=[]
  for p in prs(x+y):
   W={x}
   for i,j in p:
    W|={tuple(a+int(i%3==k)*(-1 if i<3 else 1)+int(j%3==k)*(-1 if j<3 else 1) for k,a in enumerate(w)) for w in W}
   A=frozenset(c((w,tuple(a+b-d for a,b,d in zip(x,y,w)),z)) for w in W)
   if A not in poss and A<=S:poss.append(A)
  return poss
 while first in S:
  T={t for t in S if all(any(op<=S for op in moves(t[i],t[j],t[3-i-j])) for i,j in ((0,1),(0,2),(1,2)))}
  if S==T:print('counterexample',m,len(S),sorted(S)[:12],flush=True);return True
  S=T
 return False
for n in range(6,17,2):
 print('n',n,flush=True)
 if any(test(m) for m in it.combinations_with_replacement(range(1,n),3) if sum(m)==n):break
