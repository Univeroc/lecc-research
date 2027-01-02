from itertools import combinations, product, permutations
for y in (2,3):
 core=set((0,1,2,y))
 U=range(10)
 T=list(map(frozenset,combinations(U,3)))
 worst=0; counts=set()
 for A,B in product(T,repeat=2):
  if (A|B)-core != set(range(len(core),len(core|A|B))):continue
  bad=[]
  for p,q,c in permutations(core|A|B,3):
   X,Y=A-{p,c},B-{q,c}
   if all(any({p,i}=={2,b} and {q,j}=={y,b} for b in (0,1)) for i in X for j in Y if i!=j):
    bad.append((p,q,c))
  counts.add((len(bad),len({t[2] for t in bad})))
  if len(bad)>worst:worst=len(bad); ex=(A,B,bad)
 print(y,worst,ex,sorted(counts))

 assert worst==(4 if y==2 else 6)
 assert max(b for a,b in counts)==(2 if y==2 else 3)
