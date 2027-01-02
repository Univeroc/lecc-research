from probe import *
for obj in (T,D,H,K):
  for k in ((5,6) if obj in [T,D] else [5]):
    E,P=obj
    poss=relation_func(E,P)
    a=(1,2,3);rain=0
    m={}
    for i,t in enumerate(product(a,repeat=3)):
      if any(P[a]==P[b] and t[a]==t[b] for a,b in combinations(range(3),2)):continue
      if len(set(t))==3:rain|=1<<i
      for j,x in enumerate(t):
        for s in range(1<<(k+1)):
          if not (1<<x)&s:m[j,s]=m.get((j,s),0)|(1<<i)
    d={}
    for l in product(combinations(range(1,k+1),3),repeat=len(E)):
      if not l[0]<=l[1] and obj in (D,H):continue
      if obj in (H,K):
        if l[0] not in [(1,2,3),(1,2,4),(1,4,5)]:continue
      R=0
      for u,v,w in poss(l):
        R|=m.get((0,u),0)&m.get((1,v),0)&m.get((2,w),0)
      r=(R&rain).bit_count()
      s=R.bit_count()
      if r not in d or d[r][0]>s:d[r]=(s,l)
    print(len(E),P,k,sorted(d.items()),flush=True)
