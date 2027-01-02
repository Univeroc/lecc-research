"""Search for a critical affine rank example. Exact verification is separate."""
from rank_search import *
from itertools import product

def mod_tests(E):
 S=stars(E)
 F=colorings(E,S)
 if not F or sum(a for a,b in F):return 'C'
 m=len(E);k=4
 N=pairs(m,F)
 links=[t for t in combinations(range(m),2)if N[t[0]][t[1]]%3]
 if not links:return 'J'
 w=Counter()
 for a,b in F:
  for i in range(k):w[tuple(j for j in range(m)if b[j]==i)]+=a
 w={t:v for t,v in w.items()if v}
 M={t:h for t in w if(h:=subtree(m,links,t))}
 if not M:return 'M'
 s={}
 for x in N:add(tuple(x),s)
 C={t:cut(tuple(k*int(j in t)-1 for j in range(m)),s)for t in w}
 R={}
 for i,j in links:
  tmp=[(v,C[t])for t,v in w.items()if i in t and j in t]
  R[i,j]=tuple(sum(v*u[l]for v,u in tmp)%p for l in range(m))
 for t,h in M.items():
  d={}
  for e in h:add(R[e],d)
  if len(d)>3:continue
  if len(d)<3:
   for e in links:
    add(R[e],d)
    if len(d)==3:break
  if len(d)<3:continue
  J=[e for e in links if not any(cut(R[e],d))]
  v={}
  a=h[0]
  for e in J:add(tuple(x*N[a[0]][a[1]]-y*N[e[0]][e[1]] for x,y in zip(R[e],R[a])),v)
  if len(v)<3:continue
  if len(J)<7:continue
  print('CAND',E,t,h,len(F),len(M),len(links),len(J),flush=True)
  return 'can'
 return 'no'
if __name__=='__main__':
 counts=Counter()
 for n in (10,12,14):
  for i in range(500):
   G=nx.random_regular_graph(4,n,seed=rng)
   if not nx.is_connected(G):continue
   E=sorted(tuple(sorted(t))for t in G.edges)
   s=mod_tests(E);counts[s]+=1
   if counts['can']>=6:break
  print(n,counts,flush=True)
  if counts['can']>=6:break
