from itertools import product,combinations,permutations
from block import B,P
from pieces import A,C
D=lambda xs:(''.join(map(str,xs)))
def calc(E,p,L,terms):
 Q=E+[(v,20+v) for v in p]
 adj=[[j for j,f in enumerate(Q[:i]) if set(e)&set(f)] for i,e in enumerate(Q)]
 x=[]
 rel=set()
 def rec(i):
  if i==len(E):
   cols=[set(terms[j])-set(x[r] for r in adj[i+j]) for j in range(4)]
   rel.update(product(*cols))
   return
  for a in set(L[i])-{x[j] for j in adj[i]}:
   x.append(a)
   rec(i+1);x.pop()
 rec(0)
 return rel
def output(R,terms):
 S,T=[list(product(*terms[i:i+2])) for i in [0,2]]
 print('  ',' '.join(map(D,T)))
 for s in S:
  print(D(s),' '.join(' X' if s+t in R else ' .' for t in T))
 print(len(R))
if __name__=='__main__':
 L=['123', '012', '123', '012', '023', '012', '023', '123', '123', '013', '023', '023', '123', '013', '012', '012']
 T=['012']*4
 for e,p in [(A,[0,1,6,9]),(C,[7,10,2,3]),(B,[0,1,2,3])]:
  R=calc(e,p,[L[B.index(g)] for g in e],T)
  output(R,T)

 assert set(product(*T))-R=={tuple('0101'),tuple('0110')}
