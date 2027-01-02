from itertools import combinations,product
from collections import Counter
def fails(A,B,y,p,q,c):
 return all(any({p,i}=={2,b} and {q,j}=={y,b} for b in (0,1)) for i in A-{p,c} for j in B-{q,c} if i!=j)
def tri(t,w):
 p,q,c=w
 a,b,d=t
 X,Y,Z=a-{p,c},b-{q,c},d-{p,q}
 return len(X|Y|Z)<3 or min(len(X|Y),len(X|Z),len(Y|Z))<2
for y in (2,3):
 core={0,1,2,y}
 T=list(map(frozenset,combinations(range(10),3)))
 count=Counter()
 for A,B in product(T,repeat=2):
  U=core|A|B
  if U!=set(range(len(U))):continue
  bad=[w for w in product(U,repeat=3) if fails(A,B,y,*w)]
  if not any(len(set(w))==3 for w in bad):continue
  names=set().union(*map(set,bad))
  opts=list(map(frozenset,combinations(names,3)))
  sol=next((t for t in product(opts,repeat=3) if all(tri(t,w) for w in bad)),None)
  if sol:
   for w in bad:
    p,q,c=w
    assert not any(len({i,j,h})==3 for i,j,h in product(sol[0]-{p,c},sol[1]-{q,c},sol[2]-{p,q}))
  else:
   opts=list(map(frozenset,combinations(range(max(4,len(names))),3)))
   def rows(t,w):
    return [r for r in product(*(a-{b} for a,b in zip(t,w))) if len(set(r))==3]
   ts=list(product(opts,repeat=3))
   rs=[[rows(t,w) for w in bad] for t in ts]
   def works(i,j):
    return all(not any(all(x!=y for x,y in zip(r,s)) for r in a for s in b) for a,b in zip(rs[i],rs[j]))
   pair=next(((i,j) for i in range(len(ts)) for j in range(i+1) if works(i,j)),None)
   print(y,sorted(A),sorted(B),pair)
  count[bool(sol),len(bad)]+=1
 print(y,count)


 passed=sum(n for (ok,_),n in count.items() if ok)
 print('total, passed, remaining:',sum(count.values()),passed,sum(count.values())-passed)
 assert (sum(count.values()),passed)==((99,96) if y==2 else (198,191))
