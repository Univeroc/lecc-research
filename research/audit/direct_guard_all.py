from direct_rigid_cubic import *
for _ in range(36):expand(min(V))
edges=[]
v=min(V)
for i in range(96):
 e,=[e for e in E if v in e and E[e]==i%2]
 edges.append(e)
 v=sum(e)-v
assert len(set(edges))==96
L={e:U-{3} for e in E}
used=set()
for a,b in permutations(range(4),2):
 for i in range(0,96,4):
  x,y=edges[i+1:i+3]
  v,=set(x)&set(y)
  g,=[e for e in E if v in e and E[e]==2]
  if g not in used:break
 else:raise AssertionError
 used.add(g)
 L[g]=U-{min({a,b}-{2})}
 for j,d in enumerate((b,b,a,a)):L[edges[i+j]]=U-{d}
for p in permutations(range(4)):
 fixed={e:p[r] for e,r in E.items() if p[r] in L[e]}
 D={e:L[e]-{x for g,x in fixed.items() if set(e)&set(g)} for e in E if e not in fixed}
 assert any(set(e)&set(g) and D[e]==D[g]=={p[3]} for e,g in combinations(D,2))
f={e:2 for e in E if E[e]==2}
D=[L[e]-{2} for e in edges]
j=next(i for i in range(96) if D[i]-D[i-1])
f[edges[j]]=min(D[j]-D[j-1])
for t in range(1,96):
 i=(j+t)%96
 f[edges[i]]=min(D[i]-{f[edges[i-1]]})
assert all(f[e] in L[e] for e in E)
assert all(len({f[e] for e in E if v in e})==3 for v in V)
print(len(V),len(E),[f[e] for e in edges])

