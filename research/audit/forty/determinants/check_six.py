"""Necessary Kempe closure and pairing tensors for a six-port component."""
from itertools import combinations,permutations
from collections import Counter
P=list(combinations(range(6),2))
M=[m for m in combinations(range(15),3) if len(set().union(*(P[i] for i in m)))==6]
def mask(it):return sum(1<<j for j in it)
def bits(a):
 while a:
  x=a&-a
  yield x.bit_length()-1
  a-=x
N=(1<<15)-1
R=[mask(j for j,m in enumerate(M) if i in m) for i in range(15)]
S=[mask(m) for m in M]
cycles=set()
for a,b,c,d in permutations(range(6),4):
 cycles.add(mask(P.index(tuple(sorted(t))) for t in [(a,b),(b,c),(c,d),(d,a)]))
def transpose(A):return [mask(i for i,x in enumerate(A) if (x>>j)&1) for j in range(15)]
def canonical():
 maps=[[P.index(tuple(sorted((p[i],p[j])))) for i,j in P] for p in permutations(range(6))]
 seen=set()
 for B in range(N+1):
  if B in seen:continue
  t=list(bits(B))
  seen.update(mask(p[x] for x in t) for p in maps)
  yield B
def svalid(A,B):
 tris=[x for x in S if x&B==x] if A else []
 if A and not tris:return False
 Z=0
 for x in tris+[c for c in cycles if c&B==c]:Z|=x
 return Z==B
def reduce2(Z,w):
 while w:
  a=w.bit_length()-1
  if not Z[a]:break
  w^=Z[a]
 return w
def span2(rows):
 Z=[0]*15
 for row in rows:
  w=reduce2(Z,row)
  if w:Z[w.bit_length()-1]=w
 return Z
def problem(A,B,C):
 return ([(0,N)] if A else [])+[(1+i,R[i]) for i in bits(B)]+[(16+j,1<<j) for j in bits(C)]
def zeros(A,B,C):
 return ([N&C] if not A else [])+[R[i]&C for i in bits(B^N)]
def failures(A,B,C):
 Z=span2(zeros(A,B,C))
 return mask(i for i,q in problem(A,B,C) if not reduce2(Z,q&C))
def badp(A,B,C,p=997):
 Z=[None]*15
 def add(q,pivot=False):
  w={i:1 for i in bits(q&C)}
  while w:
   x=max(w); a=w[x]
   if Z[x] is None:
    if pivot:
     b=pow(a,-1,p)
     Z[x]={i:v*b%p for i,v in w.items()}
    return False
   for i,b in Z[x].items():
    w[i]=(w.get(i,0)-a*b)%p
    if not w[i]:del w[i]
  return True
 for q in zeros(A,B,C):add(q,True)
 return mask(i for i,q in problem(A,B,C) if add(q))
def cases():
 for B in canonical():
  for A in (0,1):
   if not svalid(A,B):continue
   b=[R[i] for i in bits(B)]
   d=[R[i] for i in bits(B^N)]
   for C in range(1,N+1):
    if all((x&C).bit_count()!=1 for x in d) and all(x&C for x in b):
     yield A,B,C
if __name__=='__main__':
 counts=Counter()
 for A,B,C in cases():
  F=badp(A,B,C)
  counts['all']+=1
  if not F: continue
  counts['fail']+=1
  t=(A,B.bit_count(),C.bit_count(),F.bit_count())
  counts[t]+=1
  if counts[t]==1 and len(counts)<40:print(t,'A B C F',A,B,C,list(bits(F)),flush=True)
 print(counts['all'],counts['fail'])
