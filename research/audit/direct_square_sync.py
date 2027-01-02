from itertools import product, combinations
for y in (2,3):
 def ok(t):
  return any({t[0],t[3]}=={2,b} and {t[1],t[2]}=={y,b} for b in (0,1))
 def proper(t):
  return all(t[i]!=t[i-1] for i in range(4))
 hits=set()
 for t in product(range(4),repeat=4):
  if not proper(t) or not ok(t):continue
  choices=[]
  for i in range(4):
   adj={t[i-1],t[(i+1)%4]}
   choices.append([frozenset((t[i],)+a) for n in (1,2) for a in combinations(adj,n)])
  for L in product(*choices):
   if all(ok(s) for s in product(*L) if proper(s)):hits.add(L)
 assert hits=={tuple(frozenset((b,c)) for c in (2,y,y,2)) for b in (0,1)}
 print(y,len(hits))
