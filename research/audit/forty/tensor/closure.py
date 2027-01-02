from six import *
from itertools import permutations
def imaging(p):
 ed=[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]
 mm=[M.index(tuple(sorted(ed[e] for e in m)))for m in M]
 return ed,mm
U=list(map(imaging,permutations(range(6))))
def remap(b,p):return sum(1<<p[i] for i in sub(b))
def good(b,a):
 ma=[p for p in P if b&p==p]
 if a and not ma:return False
 for i in sub(b):
  if a and any(p>>i&1 for p in ma):continue
  if not any((p|q)==(p|q)&b and p>>i&1 for p,q in cyc):return False
 return True
cyc=[(p^t,q^t) for p in P for q in P if p!=q and (t:=p&q)]
def check(b,a):
 seen=set()
 stabilizer=[q for p,q in U if remap(b,p)==b]
 for c in range(1,32768):
  if c in seen:continue
  if any((I[i]&c).bit_count()<1 if b>>i&1 else (I[i]&c).bit_count()==1 for i in range(15)):continue
  orb={remap(c,q) for q in stabilizer}
  seen.update(orb)
  yield c,len(orb)
def prim():
 seen=set()
 for b in range(32768):
  if b in seen:continue
  orb={remap(b,p) for p,q in U}
  seen.update(orb)
  for a in [0,1]:
   if good(b,a): yield b,a,len(orb)
def badmod(c,b,a):
 piv={}
 def rd(r,add=False):
  while r:
   t=r&-r
   if t in piv:r^=piv[t]
   else:
    if add:piv[t]=r
    break
  return not r
 for i in sub(32767^b):rd(I[i]&c,1)
 if not a:rd(c,1)
 return [(0,i) for i in sub(c) if rd(1<<i)]+[(1,i) for i in sub(b) if rd(I[i]&c)]+([(2,0)] if a and rd(c) else [])
if __name__=='__main__':
 print(list(prim()))
 for b,a,w in prim():
  u=Counter()
  for c,v in check(b,a):
   loss=badmod(c,b,a)
   u[bool(loss)]+=v
   if loss and u[True]==v:print("example",b,a,c,loss,test(c,b,a))
  print(b,a,u)
