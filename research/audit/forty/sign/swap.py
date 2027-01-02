from itertools import combinations,combinations_with_replacement,permutations
def pairs(s):
 if not s:yield ();return
 for x in s[1:]:
  for p in pairs(tuple(y for y in s if y not in (s[0],x))):
   yield ((s[0],x),)+p
A=range(3);B=range(3,6)
lists=list(map(set,combinations(range(6),3)))
bad=[]
for ids in combinations_with_replacement(range(20),6):
 L=[lists[i] for i in ids]
 if not all(sum(x in l for l in L)==3 for x in range(6)):continue
 if any(all(l & {a,b} for l in L) for a in A for b in B):continue
 bad.append(L)
def plans(A):
 plans={}
 for P in pairs(tuple(range(6))):
  opts=set()
  for x,y in combinations(A,2):
   for d in range(8):
    r=[None]*6
    for i,p in enumerate(P):
     for j in p:r[j]=x if (d>>i)&1 else y
    opts.add(tuple(r))
  plans[P]=sorted(opts)
 return plans
X=plans(A);Y=plans(B)
for L in bad:
 for P in X:
  for Q in Y:
   if set(P)&set(Q):continue
   assert any(all(L[i]&{a[i],b[i]} for i in range(6)) for a in X[P] for b in Y[Q]),(P,Q,L)
print(len(bad))
