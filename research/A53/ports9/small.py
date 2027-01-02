W="000000 001010 001212 001221 010001 010212 010221 011011 012012".split()
from itertools import product,permutations,combinations
def norm(s):
 d={};return ''.join(str(d.setdefault(i,len(d))) for i in s)
def reorder(w,p):return norm(w[i] for i in p)
def words(p):return sorted(reorder(w,p) for w in W)

W=words((0,4,5,3,2,1))
idx=[(i,j)for i in range(3)for j in range(3)if i!=j]
def chain(pts):
 return [tuple(sorted(line))for line in zip(pts[::2],pts[1::2])]
def make(m):
 E=[(6+2*i,7+2*i)for i in range(6)]
 for t in range(6):
  i=t%3
  order=[h for h,e in enumerate(idx)if e[t//3]==i]
  if m>>t&1: order.reverse()
  pts=[i]
  for h in order:
   v=6+2*h
   pts+=([v+1,v]if t>=3 and m>>(6+h)&1 else [v,v+1])
  pts.append(i+3)
  E+=chain(pts)
 return E
def extra(E):
 # Give all six terminals individual leaf neighbours.
 adj=[[] for _ in range(24)]
 for u,v in E+[(i,18+i) for i in range(6)]:
  adj[u].append(v);adj[v].append(u)
 assert all(len(a)==len(set(a))==3 for a in adj[:18])
 # Colors 1,2,3 in the Klein group. A third incidence is forced by XOR.
 color={}
 def go(left):
  if not left:
   return norm(color[i,18+i] for i in range(6))not in W
  u=max(left,key=lambda v:sum((v,j)in color for j in adj[v]))
  have=[color[u,v]for v in adj[u]if (u,v)in color]
  if len(have)!=len(set(have)):return False
  if len(have)==3:return go(left-{u})
  v=next(v for v in adj[u]if (u,v)not in color)
  for c in ([have[0]^have[1]] if len(have)==2 else sorted({1,2,3}-set(have))):
   color[u,v]=color[v,u]=c
   if go(left):return True
   del color[u,v],color[v,u]
  return False
 return go(set(range(18)))
for m in range(4096):
 assert extra(make(m)),m
print("18: 4096/4096 have an extra word")
