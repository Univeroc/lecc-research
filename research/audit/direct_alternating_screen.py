from itertools import combinations
def pm(V,E):
 if not V:
  yield ()
  return
 i=min(V)
 for e in E:
  if i in e and set(e)<=V:
   for rest in pm(V-set(e),E):yield (e,)+rest
for n in range(4,14,2):
 V=set(range(n))
 F=[(i,(i+1)%n) for i in range(n)]
 num=0
 for M in pm(V,list(combinations(range(n),2))):
  for bits in range(1<<(n//2)):
   A=[e for i,e in enumerate(M) if bits>>i&1]
   if not A or any(i%2 or j%2 for i,j in A):continue
   assert next(pm(V,list(M)+[e for e in F if set(e)<=set().union(*A)]))==M
   assert len(list(pm(V,list(M)+[e for e in F if set(e)<=set().union(*A)])))==1
   num+=1
 print(n,num)
