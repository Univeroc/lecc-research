from cycle import S,R
from itertools import combinations,combinations_with_replacement,permutations,product
U=list(combinations_with_replacement(range(3),2))
def trans(h):
 a=set(range(3));b=set(range(h))|set(range(3,6-h))
 T=[]
 for l in combinations(range(9),3):
  T.append({(x,y) for x in a for y in range(3) if any((z not in a or z==x) and (z not in b or z==sorted(b)[y]) for z in l)})
 T=[x for x in T if not any(y<x for y in T)]
 return {tuple(sum(1<<j for j,(u,v) in enumerate(U) if any((x,s) in l and (y,t) in m for x,y in [(a,b),(b,a)] for s,t in [(u,v),(v,u)])) for a,b in U) for l,m in product(T,repeat=2)}
def mul(A,B):
 def get(i):
  w=0
  for j,r in enumerate(B):
   if (1<<j)&i:w|=r
  return w
 return tuple(map(get,A))
def sub(A,B):return all(x&y==x for x,y in zip(A,B))
def minimal(S):
 R=[]
 for a in sorted(S,key=lambda M:sum(x.bit_count() for x in M)):
  if not any(sub(b,a) for b in R):R.append(a)
 return R
if __name__=='__main__':
 D=[trans(h) for h in range(4)]
 C=tuple(sum(1<<j for j,(u,v) in enumerate(U) if (x==y and u==v and x!=u) or x!=y and (x,y)==(u,v)) for x,y in U)
 I=tuple(1<<i for i in range(6))
 P=[tuple(1<<U.index(tuple(sorted((p[x],p[y])))) for x,y in U) for p in permutations(range(3))]
 G=minimal({mul(mul(p,L),q) for d in D[:3] for L in d for p in P for q in P})
 print(U,[len(d) for d in D],len(G),G[:4],flush=True)
 for k in range(4):
  f={mul(mul(p,L),q) for L in D[k] for p in P for q in P}
  print(k,len(f),min(sum(bool(x&(1<<j)) for j,x in enumerate(M)) for M in f))
 cur=[I]
 for i in range(1,9):
  cur=minimal({mul(mul(t,C if i%2==0 else I),g) for t in cur for g in G+[I]})
  print(i,len(cur),min(sum(bool(x&(1<<j)) for j,x in enumerate(M)) for M in cur),flush=True)
