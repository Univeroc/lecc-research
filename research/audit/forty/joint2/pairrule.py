from itertools import combinations
for k in range(9,100,6):
 b=(k+1)//2
 E=[]
 for i in range(k):
  for j in range(k):E.append((i*k+j,k*k+j,j,(i+j)%k))
  for j,h in combinations(range(k),2):
   z=int(i==k-1)
   d=k
   if (j-z)%k//3==(h-z)%k//3:
    T=sorted(x for x in range(k) if (x-z)%k//3==(j-z)%k//3)
    pairs=list(combinations(T,2))
    D=sorted(set(range(k))-set(T)-{(i+b*(u+v))%k for u,v in pairs})
    if i==0 and T[0] in (0,b-2):
     c=b if T[0]==0 else 0
     if c in D:D.remove(c)
     D.insert(1,c)
    d=D[pairs.index((j,h))]
   E.append((i*k+j,i*k+h,d,(i+b*(j+h))%k))
 V=[set() for _ in range(k*k+k)]
 for u,v,d,r in E:
  if r in (0,b):
   c=k if r==d else r
   assert c!=d
   V[u].add(c);V[v].add(c)
 assert all(len(x)==2 for x in V)
 assert all(len((V[u]|V[v])-{d})<=2 for u,v,d,r in E if r not in (0,b))
 print(k,'OK')

