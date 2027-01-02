from itertools import product,combinations
B=set(range(3))
def fits(w):
 for c in B:
  S={c}
  for x in w:
   S={y for z in S for y in B-{x,z} if z!=x}
  if c in S:return True
 return False
for n in (3,5,7):
 bad=[w for w in product(range(3),repeat=n) if not fits(w)]
 for i,j in combinations(range(n),2):
  assert all(any(w[i]==a and w[j]==b for w in bad) for a,b in product(B,repeat=2))
 if n>=5:
  for i,j in combinations(range(n),2):
   if n>=7:assert any(not fits(tuple(3 if h in (i,j) else w[h] for h in range(n))) for w in bad)
 print(n,len(bad))
def prefix(w):
 s=0
 seen={0}
 for x in w:
  s^=x+1
  seen.add(s)
 return s==0 and len(seen)<4
for n in range(2,10):
 assert all(prefix(w)==fits(w) for w in product(range(3),repeat=n))
print('prefix ok')

def criterion(m):
 t=[m[i-1]+m[i] for i in range(len(m))]
 if 2 not in t:return 0 not in t
 j=t.index(2)
 count=0
 for x in t[j:]+t[:j]:
  if x==2:count=0
  if x==0:count+=1
  if count>1:return False
 return True
for n in range(3,10):
 for m in product((0,1),repeat=n):
  ok=all(fits(w) for w in product(*[(3,) if i else range(3) for i in m]))
  assert criterion(m)==ok,(m,ok)
 print(n,'ok')
