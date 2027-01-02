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
with Solver(name='cadical195') as S:
 def one(L):
  S.add_clause(L)
  for p,q in combinations(L,2):S.add_clause([-p,-q])
 for v in range(k*k+k):
  one([x(v,c) for c in range(k+1)])
  one([m(a,b) for a,b,d in E if v in (a,b)])
 for a,b,d in E:
  S.add_clause([-m(a,b),-x(a,d)])
  for c in range(k+1):
   S.add_clause([-m(a,b),-x(a,c),x(b,c)])
 assert S.solve()
 print('matching with legal colors SAT',len(E))
 for a,b,d in E:
  for c in range(k+1):
   if c!=d:S.add_clause([-x(a,c),x(b,c),x(b,d)])
 assert not S.solve()
 print('joint budget UNSAT')
