from pieces import A,C
from block import *
def match(N):
 d={}
 def rec(i,seen):
  for j in N[i]:
   if j in seen:continue
   seen.add(j)
   if j not in d or rec(d[j],seen):d[j]=i;return 1
  return 0
 return sum(rec(i,set()) for i in range(len(N)))
def fast(E,p,L):
 verts=[(i,j) for i,(a,b) in enumerate(E) for j in range(i) if set(E[j])&{a,b}]
 F=[sum(1<<i for i,e in enumerate(E) if u in e) for u in range(12)]
 rows=list(product(*L[-4:-2]));cols=list(product(*L[-2:]))
 def valid(boundary):
  M=[sum(1<<x for x in t) for t in L[:-4]]
  for x,v in zip(boundary,p):
   for i,e in enumerate(E):
    if v in e:M[i]&=~(1<<x)
  edge_adj=[[j for j,f in enumerate(E) if i!=j and set(e)&set(f)] for i,e in enumerate(E)]
  def rec(R,M):
   if not R:return True
   i=min(R,key=lambda i:M[i].bit_count())
   z=M[i]
   while z:
    a=z&-z;z-=a
    N=M[:]
    for j in edge_adj[i]:N[j]&=~a
    if rec(R-{i},N):return True
   return False
  return rec(set(range(len(E))),M)
 return [[j for j,y in enumerate(cols) if valid(x+y)] for x in rows]
if __name__=='__main__':
 for E,p in [(A,[0,1,6,9]),(C,[7,10,2,3])]:
  import collections
  allstats=collections.Counter()
  m=len(E)+4
  for i in range(m):
   for j in range(i,m):
    L=[[0,1,2] if t not in (i,j) else [0,1,3] for t in range(m)]
    N=fast(E,p,L)
    allstats[(match(N),sum(map(len,N)),min(map(len,N)),max(map(len,N)))]+=1
  print(allstats,flush=True)
