from cycle import *
from itertools import combinations
def joins():
 a=set(range(3));b={0,1,3}
 T=[]
 for l in combinations(range(7),3):
  T.append({(x,y) for x in a for y in range(3) if any((z not in a or z==x) and (z not in b or z==(0,1,3)[y]) for z in l)})
 T=[x for x in T if not any(y<x for y in T)]
 print(T)
 return [tuple(sum(1<<j for j,(s,t) in enumerate(S) if (x,s) in l and (y,t) in m) for x,y in S) for l,m in product(T,repeat=2)]
def size(M):return sum(x.bit_count() for x in M)
def run2():
 PS=list(permutations(range(3)))
 ls=joins()
 print([size(t) for t in ls])
 a,c=R(0),R(1)
 I=link(PS[0],PS[0])
 G=[(mul(link(p,p),L),L!=I) for L in ls+[I] for p in PS if L!=I or p==PS[0]]
 # allow permute each side
 G=list({(mul(mul(link(p,p),L),link(q,q)),True) for L in ls for p in PS for q in PS})+[(I,False)]
 cur=[I]
 for i in range(1,12):
  tmp={mul(mul(t,[a,c][(i-1)%2]),g) for t in cur for g,_ in G}
  cur=[]
  for t in sorted(tmp,key=size):
   if not any(weak(m,t) for m in cur):cur.append(t)
  print(i,len(tmp),len(cur),min(sum((x>>j)&1 for j,x in enumerate(M)) for M in cur),flush=True)
if __name__=='__main__':run2()
