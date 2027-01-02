"""Optional candidate search. Positive results require the exact verifier."""
import networkx as nx,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_signed_common_row import *
from collections import Counter
from random import Random
rng=Random(177);p=1009
def cut(x,s):
 x=tuple(u%p for u in x)
 for i,v in s.items():
  a=x[i]
  if a:x=tuple((b-a*c)%p for b,c in zip(x,v))
 return x
def norm(x):
 if not any(x):return x
 a=pow(next(v for v in x if v),-1,p)
 return tuple((v*a)%p for v in x)
def add(x,s):
 x=norm(cut(x,s))
 if any(x):s[next(i for i,t in enumerate(x)if t)]=x
def sol(E):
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
 b=None
 for t,h in M.items():
  d={}
  for e in h:add(R[e],d)
  if len(d)<3:return 'old'
  if len(d)==3:
   v={}
   a=h[0]
   for e in h:add(tuple(x*N[a[0]][a[1]]-y*N[e[0]][e[1]] for x,y in zip(R[e],R[a])),v)
   if len(v)<3:b=(t,h,'aff')
   elif all(any(i in u and j in u for i,j in h)for u in combinations(t,4)):b=(t,h,'ind')
 if b is None:return 'no'
 Z={e:norm(r)for e,r in R.items()}
 V=set(Z.values());V.discard((0,)*m)
 for a,b1 in combinations(V,2):
  d={}
  add(a,d);add(b1,d)
  W={v for v in V if not any(cut(v,d))}
  W.add((0,)*m)
  J=[e for e,r in Z.items()if r in W]
  if len(J)<m//4-1:continue
  for t in M:
   if subtree(m,J,t):return 'another'
 print('WIN',E,b,len(F),len(M),len(links),len(V),flush=True)
 return 'win'
if __name__=='__main__':
 counts=Counter()
 for n in (10,12,14,16):
  for i in range(400):
   G=nx.random_regular_graph(4,n,seed=rng)
   if not nx.is_connected(G):continue
   E=sorted(tuple(sorted(t))for t in G.edges)
   s=sol(E);counts[s]+=1
   if counts['win']>=2:break
  print(n,counts,flush=True)
  if counts['win']>=2:break
