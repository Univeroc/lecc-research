from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
A=(1,2,4)
def den(S,x):return prod(x-y for y in S if y!=x)
def vd(r):return prod(y-x for x,y in combinations(r,2))
for B in combinations([1,2,4,8,16,32],3):
 w={t:sum(Q(prod((x-y)**2 for y in A if y!=t),den(A,t)*den(B,x)) for x in B) for t in A}
 d=dict.fromkeys(A,0)
 for f in product(B,*([A]*8)):
  v=prod(vd(f[i::3])*vd(f[3*i:3*i+3]) for i in range(3))
  if v:d[f[4]]+=Q(v,den(B,f[0])*prod(den(A,x) for x in f[1:]))
 print(B,w,d)
 assert all(d[x]==3*w[x]-sum(w.values()) for x in A)
 assert any(d.values())==(A!=B)
