from pysat.solvers import Solver
from pysat.formula import IDPool
from itertools import combinations
k=9
P=IDPool()
def x(v,c):return P.id(('x',v,c))
def m(u,v):return P.id(('m',min(u,v),max(u,v)))
E=[]
for i in range(k):
 for j in range(k):
  E.append((i*k+j,k*k+j,j))
 for j,h in combinations(range(k),2):
  z=int(i==k-1)
  T=[a for a in range(k) if (a-z)%k//3==(j-z)%k//3]
  d=k
  if h in T:
   pairs=list(combinations(T,2))
   d=sorted(set(range(k))-set(T)-{(i+5*(a+b))%k for a,b in pairs})[pairs.index((j,h))]
  E.append((i*k+j,i*k+h,d))
from pysat.card import CardEnc
assert len(E)==405
with Solver(name='cadical195') as S:
 def count(L,t):
  S.append_formula(CardEnc.equals(L,bound=t,vpool=P).clauses)
 for v in range(k*k+k):
  count([x(v,c) for c in range(k+1)],2)
  count([m(a,b) for a,b,d in E if v in (a,b)],2)
 for i,(a,b,d) in enumerate(E):
  for c in range(k+1):
   y=P.id(('y',i,c))
   for z in [m(a,b),x(a,c),x(b,c)]:S.add_clause([-y,z])
   if c==d:S.add_clause([-y])
   else:
    w=P.id(('w',i,c))
    for v in [a,b]:S.add_clause([m(a,b),-x(v,c),w])
  S.append_formula(CardEnc.atmost([P.id(('w',i,c)) for c in range(k+1) if c!=d],2,vpool=P).clauses)
  L=[P.id(('y',i,c)) for c in range(k+1)]
  S.add_clause([-m(a,b)]+L)
  S.append_formula(CardEnc.atmost(L,1,vpool=P).clauses)
 for v in range(k*k+k):
  for c in range(k+1):
   L=[P.id(('y',i,c)) for i,(a,b,d) in enumerate(E) if v in (a,b)]
   S.append_formula(CardEnc.atmost(L,1,vpool=P).clauses)
 S.conf_budget(30000)
 print(len(E),S.solve_limited())
