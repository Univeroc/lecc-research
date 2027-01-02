from itertools import permutations, product, combinations
from collections import Counter
P=list(permutations(range(3)))
def sign(row):
 return (-1)**sum(row[i]>row[j] for i,j in combinations(range(3),2))
def signed(F):
 out=Counter()
 for rows in product(P,repeat=3):
  cols=tuple(tuple(2-x for x in r) for r in zip(*rows))
  if any(r not in P for r in cols):continue
  key=tuple((i,r.index(2)) in F for i,r in enumerate(rows))+tuple((r.index(2),j) in F for j,r in enumerate(cols))
  s=1
  for r in rows+cols:s*=sign(r)
  out[key]+=s
 return out
for F in (set(),{(0,0)},{(0,0),(1,1)}):
 d=signed(F)
 print(F,len(d),sum(x!=0 for x in d.values()))
 assert any(d.values())==(len(F)==2)
