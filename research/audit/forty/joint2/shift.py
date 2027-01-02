from itertools import combinations
for k in (9,15,21):
 E=[]
 for i in range(k):
  for j in range(k):
   E.append((i*k+j,k*k+j,j,(i+j)%k))
  for j,h in combinations(range(k),2):
   r=(i+(j+h)*pow(2,-1,k))%k
   d=k
   z=int(i==k-1)
   if ((j-z)%k)//3==((h-z)%k)//3:
    T=sorted(x for x in range(k) if ((x-z)%k)//3==((j-z)%k)//3)
    es=list(combinations(T,2))
    d=sorted(set(range(k))-set(T)-{(i+(u+v)*pow(2,-1,k))%k for u,v in es})[es.index((j,h))]
   E.append((i*k+j,i*k+h,d,r))
 adj=[[] for _ in range(k*k+k)]
 for t,(u,v,d,r) in enumerate(E):
  adj[u].append((v,t));adj[v].append((u,t))
 for f in [lambda d,r:r,lambda d,r:k if d==r else r]:
  assert all(len({f(*E[t][2:]) for v,t in row})==k for row in adj)
 assert all((k if d==r else r)!=d for u,v,d,r in E)
 for a,b in combinations(range(k+2),2):
  U={t for t,e in enumerate(E) if e[2] in (a,b)}
  seen={min(U)}; stack=list(seen)
  while stack and len(seen)<len(U):
   t=stack.pop()
   def walk(x,path,n):
    for y,s in adj[x]:
     if y in path:continue
     if s in U:
      if s not in seen and (E[t][2]!=E[s][2])==bool(n%2):
       seen.add(s);stack.append(s)
     elif n<2:walk(y,path|{y},n+1)
   for v in E[t][:2]:walk(v,set(E[t][:2]),0)
  assert seen==U,(k,a,b,len(U-seen))
 print(k,'OK')


