"""Reproduce horizontal obstruction test over F_2. Vanilla Python 3.11, one process."""
from itertools import combinations,product
from functools import lru_cache
def bits(mask):
 while mask:
  a=mask&-mask
  yield a
  mask-=a
def submasks(mask):
 s=mask
 while s:
  yield s
  s=(s-1)&mask
 yield 0
def linadd(space,x,y=0):
 while x:
  p=x.bit_length()
  if p not in space:
   space[p]=(x,y)
   return None
  a,b=space[p]
  x^=a
  y^=b
 return y
def shift(mask,i=0): return [x.bit_length()-1+i for x in bits(mask)]
class Instance:
 def __init__(self,edges,lists):
  self.edges=edges
  self.n=len(edges); self.U=(1<<self.n)-1
  colors=sorted(set().union(*lists))
  self.c=tuple(sum(1<<e for e,l in enumerate(lists) if a in l) for a in colors)
  self.mu=list()
  neighbours=[]
  for e in edges:
   neighbours.append(sum(1<<j for j,f in enumerate(edges) if set(e)&set(f)))
  for x in range(self.U+1):
   if any((x&neighbours[i]).bit_count()>1 for i in shift(x)):continue
   r=x.bit_count()
   if r>=len(self.mu):self.mu.append([])
   self.mu[r].append(x)
  self.bynum={x:1<<j for layer in self.mu for j,x in enumerate(layer)}
  self.bd={}
  for x in self.bynum:self.bd[x]=sum(self.bynum[x^b] for b in bits(x))
  self.hom={};self.maps={}
 def H(self,x):
  if x in self.hom:return self.hom[x]
  bs=[{} for _ in self.mu]
  for m in self.bynum:
   if (m&x)==m and m:linadd(bs[m.bit_count()-1],self.bd[m])
  data={}
  for r,layer in enumerate(self.mu):
   z=[]; space={}
   for m in layer:
    if (m&x)!=m:continue
    y=linadd(space,self.bd[m],self.bynum[m])
    if y is not None and linadd(bs[r],y,1<<len(z)) is None:z.append(y)
   if z:data[r]=(z,bs[r])
  self.hom[x]=data
  return data
 def map(self,x,y,r):
  key=x,y,r
  if key in self.maps:return self.maps[key]
  D=self.H(y)[r][1];out=[]
  for z in self.H(x)[r][0]:
   b=linadd(D,z)
   assert b is not None
   out.append(shift(b))
  self.maps[key]=out
  return out
 def blocks(self,stop=999):
  masks={}
  for s in range(self.U+1):
   h=[self.H(s&c) for c in self.c]
   if any(not t for t in h):continue
   n=s.bit_count()
   for rs in product(*h):
    a=sum(rs)
    if not a<=n<=a+2 or a+1>stop:continue
    dims=tuple(len(t[r][0]) for t,r in zip(h,rs))
    masks.setdefault(rs,[{},{},{}])[n-a][s]=dims
  return masks
 def rank(self,rs,D,C):
  off={};M=0
  for s,dims in C.items():
   off[s]=(M,tuple(multipliers(dims)));M+=size(dims)
  sp={}
  for s,dims in D.items():
   imgs=[]
   for m in bits(self.U^s):
    t=s|m
    if t not in C:continue
    ii=[self.map(s&c,t&c,r) for c,r in zip(self.c,rs)]
    imgs.append((ii,*off[t]))
   for j in product(*(range(d) for d in dims)):
    x=0
    for ii,b,coeff in imgs:
     for vec in product(*(a[jj] for a,jj in zip(ii,j))):
      x ^= 1<<(b+sum(u*v for u,v in zip(vec,coeff)))
    linadd(sp,x)
  return len(sp)
 def test(self,stop=999,verbose=1):
  T=[]
  for rs,(D,C,N) in self.blocks(stop).items():
   if not C:continue
   d,c,n=[sum(map(size,A.values())) for A in (D,C,N)]
   r=self.rank(rs,D,C);q=self.rank(rs,C,N)
   t=(1+sum(rs),rs,(d,c,n),(r,q),c-r-q)
   assert c-r-q>=0
   if verbose==2 or verbose and t[-1]:print(t,flush=True)
   T.append(t)
  return T
def size(t):
 v=1
 for x in t:v*=x
 return v
def multipliers(t):
 v=1
 for x in t:yield v;v*=x
def cycle(n):return [(i,(i+1)%n) for i in range(n)]
K4=[(1,2),(3,4),(1,3),(2,4),(1,4),(2,3)]
p0=[set(range(4))-{x} for x in (0,3,1,1,2,2)]
K33=[(i,j) for i in range(3) for j in range(3,6)]
prism=cycle(3)+[(i+3,j+3) for i,j in cycle(3)]+[(i,i+3) for i in range(3)]
G8=[(i,j) for i in (1,2) for j in (3,4,5)]+[(3,6),(4,7),(5,8),(6,7),(7,8),(8,6)]
if __name__=='__main__':
 print('P0');Instance(K4,p0).test(verbose=2)
 for e,k in [(cycle(n),2) for n in range(3,11)]+[(K4,3),(K33,3),(prism,3),(G8,3)]:
  print('test',k,e,flush=True)
  Instance(e,[set(range(k))]*len(e)).test(verbose=2)
