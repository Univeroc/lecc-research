from direct_guard_all import E,L,edges
R={e:({2} if r==2 else L[e]-{2}) for e,r in E.items()}
j=next(i for i,e in enumerate(edges) if R[e]-R[edges[i-1]])
R[edges[j]]={min(R[edges[j]]-R[edges[j-1]])}
order=[e for e in E if E[e]==2]+edges[j:]+edges[:j]
assert len(set(order))==len(order)==len(E)==144
c={}
for e in order:
 assert R[e]<=L[e]
 S=[f for f in c if set(e)&set(f) and R[e]&R[f]]
 assert len(S)<len(R[e])
 c[e]=min(R[e]-{c[f] for f in S})
assert all(c[e] in L[e] for e in E)
assert all(c[e]!=c[f] for e in E for f in E if e!=f and set(e)&set(f))
print('verified',len(c))
