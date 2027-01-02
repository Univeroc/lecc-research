from pieces import *
from itertools import permutations
def check(E,p):
 inc={v:[i for i,e in enumerate(E) if v in e] for v in set(sum(E,()))}
 t=[2-len(set(e)&set(p)) for e in E]
 n=len(E)
 def calc(t):
  order=sorted(inc,key=lambda v:-int(v in p))
  def rec(i):
   if i==len(order):return 1
   s=0
   for perm in permutations(range(len(inc[order[i]]))):
    g=inc[order[i]]
    if any(t[j]<x for j,x in zip(g,perm)):continue
    for j,x in zip(g,perm):t[j]-=x
    s+=(-1)**sum(x>y for j,x in enumerate(perm) for y in perm[j+1:])*rec(i+1)
    for j,x in zip(g,perm):t[j]+=x
   return s
  return rec(0)
 assert n==10 and sum(t)==16
 a=calc(t)
 if a:
  print(p,a)
  return
 M=[[calc([z-(k==i)+(k==j) for k,z in enumerate(t)]) for j in range(n)] for i in range(n)]
 T=[s for s in range(1,1<<n) if all(sum(c for i,c in enumerate(r) if (s>>i)&1)==0 for r in M)]
 print(p,T,flush=True);assert len(T)==1 and T[0]!=1023
if __name__=='__main__':
 for p in combinations([7,10,2,3],2):check(C,p)


