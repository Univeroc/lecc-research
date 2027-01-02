from itertools import product,permutations,combinations
from collections import Counter
T=[a+b for a in product(range(3),repeat=3) for b in sorted(set(permutations(a)))]
def ok(x,y):
 return sum((1 if i<3 else -1) for i in range(6) if x[i]==y[i])==0
N={x:{y for y in T if y!=x and ok(x,y)} for x in T}
def search(A,P,X):
 if not P and not X:yield A
 if not P:return
 v=max(P|X,key=lambda z:len(P&N[z]))
 for x in P-N[v]:
  yield from search(A|{x},P&N[x],X&N[x])
  P.remove(x);X.add(x)
def test(A):
 for i,j in combinations(range(6),2):
  if any(all((x[i]==c)==(x[j]==c) for x in A) for c in range(3)):return 1
 for i in range(6):
  for c in range(3):
   B={x for x in A if x[i]!=c}
   S={((c+1)%3,)*6}
   while True:
    D=S|{y for y in B for x in S if all(a!=b for a,b in zip(x,y))}
    if S==D:break
    S=D
   if any(all((x[j]==b)==(x[l]==b) for x in S|{(r,)*6 for r in range(3)}|{x for x in A if x[i]==c}) for j,l in combinations(range(6),2) for b in range(3)):return 2
 return 3
C=Counter()
for A in search(set(),set(T),set()):
 C[len(A),test(A)]+=1
print(len(T),C)
def other(A,P,X):
 if not P and not X:yield frozenset(A)
 while P:
  x=P.pop()
  yield from other(A|{x},P&N[x],X&N[x])
  X.add(x)
roots={(r,)*6 for r in range(3)}
assert {frozenset(A) for A in search(set(),set(T),set())}==set(other(roots,set(T)-roots,set()))
assert C==Counter({(9,1):54,(9,2):12,(27,1):6})
print("verified")
