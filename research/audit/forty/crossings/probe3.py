import itertools as it
from probe2 import pairing
def canon(w):
 return min(tuple(x[i] for i in w) for x in it.permutations(range(3)))
def test(n,b):
 S={canon(w) for w in it.product(range(3),repeat=n) if all(w.count(i)%2==0 for i in range(3)) and all(any(x[i]==j for i,j in zip(w,b)) for x in it.permutations(range(3)))}
 def legal(w,a,c):
  for P in pairing([i for i,z in enumerate(w) if z in (a,c)]):
   for bits in it.product([0,1],repeat=len(P)):
    t=list(w)
    for f,(i,j) in zip(bits,P):
     if f:t[i]=a+c-t[i];t[j]=a+c-t[j]
    if canon(t) not in S:break
   else:return True
  return False
 while True:
  T={w for w in S if all(legal(w,a,c) for a,c in it.combinations(range(3),2))}
  if S==T:break
  S=T
 print(b,len(S),*sorted(S))
for x,y,z in it.combinations_with_replacement(range(1,5),3):
 if x+y+z==6:test(6,(0,)*x+(1,)*y+(2,)*z)
