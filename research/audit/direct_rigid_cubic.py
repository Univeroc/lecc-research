from itertools import permutations,combinations
V=set(range(4))
E={(0,1):0,(2,3):0,(0,2):1,(1,3):1,(0,3):2,(1,2):2}
def edge(a,b):return tuple(sorted((a,b)))
def expand(v):
 n=max(V)+1
 W=list(range(n,n+3))
 V.remove(v);V.update(W)
 for e in list(E):
  if v in e:
   i=E.pop(e)
   E[edge(W[i],sum(e)-v)]=i
 for i,j in combinations(range(3),2):E[edge(W[i],W[j])]=3-i-j
for _ in range(10):expand(min(V))
for i,j in combinations(range(3),2):
 R={min(V)}
 for _ in V:
  for e,c in E.items():
   if c in (i,j) and R.intersection(e):R.update(e)
 assert R==V
U=set(range(4))
L={e:U-{3} for e in E}

cycle=[min(V)]
edges=[]
for i in range(24):
 v=cycle[-1]
 e,=[e for e in E if E[e]==i%2 and v in e]
 edges.append(e)
 cycle.append(sum(e)-v)
assert cycle[-1]==cycle[0] and set(cycle)==V and len(set(edges))==24
for v,(a,b) in zip(cycle[:-1:2],permutations(range(4),2),strict=True):
 for r,x in enumerate((a,b)):
  e,=[e for e in E if v in e and E[e]==r]
  L[e]=U-{x}
for p in permutations(range(4)):
 f={e:p[r] if p[r] in L[e] else p[3] for e,r in E.items()}
 assert any(len({f[e] for e in E if v in e})<3 for v in V)
f={e:2 for e in E if E[e]==2}
D=[L[e]-{2} for e in edges]
j=next(i for i in range(24) if D[i]-D[i-1])
f[edges[j]]=min(D[j]-D[j-1])
for t in range(1,24):
 i=(j+t)%24
 f[edges[i]]=min(D[i]-{f[edges[i-1]]})
assert all(f[e] in L[e] for e in E)
assert all(len({f[e] for e in E if v in e})==3 for v in V)
print(len(V),len(E),[f[e] for e in edges])
