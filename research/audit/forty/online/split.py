from itertools import product,combinations,permutations
# If 3 options distinct strengthen to ordinary. Else one split pair a,a plus b double. 
def types(n=0,rem=(3,3,3),rows=()):
 if not any(rem):
  yield rows
  return
 for m in product(*[range(min(k,2)+1) for k in rem]):
  if any(m) and (not rows or rows[-1]<=m):
   yield from types(n+1,tuple(k-j for k,j in zip(rem,m)),rows+(m,))
def tests(T):
 return tuple(tuple((j,7^(1<<i)) if v==1 else (j,s) for j,r in enumerate(T) if (v:=r[i]) for s in ([1<<k for k in range(3) if k!=i] if v==2 else [0])) for i in range(3))
def bad(T):
 Q=tests(T)
 sols=[t for t in product(*Q) if all(a!=b or not p&q for (a,p),(b,q) in combinations(t,2))]
 return {x for x in product(range(-3,len(T)+1),repeat=3) if not any(all(not(s>>i&1) or x[i]!=a for a,s in t for i in range(3)) for t in sols)}
def rare(F):
 return all(sum(len({x[j] for x in F if x[i]==a})>=2 for a in {x[i] for x in F})<=2 for i,j,k in permutations(range(3)))
def cover(T,F):
 for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
  for A in combinations(range(len(T)+1),3):
   for C in combinations(range(len(T)+1),3):
    if all(not any(d!=x[j] and d!=x[k] and x[j]!=x[k] and len(set(A)-{d,x[i]})>=2 for d in C) for x in F):
     return i,A,C

def main():
 U=[t for t in types() ]
 F=[t for t in U if not rare(bad(t))]
 print(len(U),len(F),sum(max(max(r) for r in t)==2 for t in F))
 for t in F:
  assert cover(t,bad(t)) is not None
  if min(tuple(sorted(tuple(r[i] for i in p) for r in t)) for p in permutations(range(3)))==t:
   print(tests(t),cover(t,bad(t)))
if __name__=='__main__':main()




