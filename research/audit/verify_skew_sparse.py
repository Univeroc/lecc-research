from verify_skew_lists import F
from verify_skew_full import bad,z
from itertools import combinations
P={(e,f):p for e,f,p in bad}
tests=0
for i,j in [(0,1),(1,0)]:
 d,g=[(1,2),(4,5)][i],[(1,2),(4,5)][j]
 for p in P.values():assert p.coeff(z[i],3)==0
 for e in d:
  for f in set(range(24))-set(d+g):
   v=0
   for s,r in F:
    B=int(r[f] in [r[t] for t in d])
    D=int(r[e] in [r[t] for t in g])
    I=int(r[e]==r[f])
    v+=s*(2*D*B+I*(1-D))
   p=P.get(tuple(sorted((e,f))))
   assert 2*v==(0 if p is None else (1 if e<f else -1)*p.coeff(z[i],2).coeff(z[j],1))
   tests+=1
print(tests)

