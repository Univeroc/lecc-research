from horizontal import *
class Relative(Instance):
 def __init__(self,edges,lists):
  super().__init__(edges,lists)
  self.L=lists
 def blocks(self,stop=999):
  out=super().blocks(stop)
  for triple in out.values():
   for C in triple:
    for s in list(C):
     if len({tuple(sorted(self.L[i])) for i in shift(s)})<=1:del C[s]
  return out
if __name__=='__main__':
 for E in [cycle(6),K33,prism, G8]:
  k=2 if len(E)==6 else 3
  for m in [1,3,5,9,17,33,7,11,13,23,63]:
   if m>=(1<<len(E))-1:continue
   L=[set(range(k+1))-{(m>>i)&1} for i in range(len(E))]
   T=Relative(E,L).test(verbose=0)
   B=[t for t in T if t[-1]]
   if B:print(E,m,B[:2]);break
