from itertools import product,combinations
def parts(xs):
 if not xs:yield [];return
 a,*rest=xs
 for p in parts(rest):
  yield [[a]]+p
  for i in range(len(p)):yield p[:i]+[[a]+p[i]]+p[i+1:]
E=[(u,u^d) for d in (1,2,4) for u in (0,3,5,6)]
L=[set(range(4))-{i%4} for i in range(12)]
def peel(P,hall=True):
 D=[set.intersection(*(L[i] for i in p)) for p in P]
 if not all(D):return False
 live=set(range(len(P)))
 order=[]
 while live:
  for i in sorted(live):
   N=[j for j in live-{i} if any(set(E[a])&set(E[b]) for a in P[i] for b in P[j])]
   if any(sum(bool(set(X)&D[j]) for j in N)<len(X) for h in (range(1,len(D[i])+1) if hall else [len(D[i])]) for X in combinations(D[i],h)):
    live.remove(i);order.append((i,N));break
  else:return False
 c={}
 for i,N in reversed(order):
  c[i]=min(D[i]-{c[j] for j in N})
 return c
count=good=plain=0
for a,b,c in product(*(list(parts(list(range(i,i+4)))) for i in (0,4,8))):
 count+=1
 P=a+b+c
 ans=peel(P)
 base=peel(P,False)
 assert not base or ans
 plain+=bool(base)
 if ans:
  good+=1
  w={e:ans[i] for i,G in enumerate(P) for e in G}
  assert all(w[e] in L[e] for e in range(12))
  assert all(w[e]!=w[f] for e,f in combinations(range(12),2) if set(E[e])&set(E[f]))
  if good==1:print(count,P,[w[i] for i in range(12)])
print(count,good,plain)
