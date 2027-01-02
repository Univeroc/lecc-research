from itertools import combinations,product
B = [(3,4),(3,5),(6,7),(7,8),(9,10),(10,11),
         (0,6),(1,6),(4,7),(2,8),(5,8),
         (0,9),(1,9),(4,10),(2,11),(5,11)]
P=[(i,12+i) for i in range(4)]
def allcf(E,q):
 adj=[[j for j,f in enumerate(E[:i]) if len(set(e)&set(f))] for i,e in enumerate(E)]
 x=[]
 s=set(range(q))
 def f(i):
  if i==len(E):yield tuple(x);return
  for a in s-{x[j] for j in adj[i]}:
   x.append(a)
   yield from f(i+1)
   x.pop()
 yield from f(0)
if __name__=='__main__':
 from collections import Counter
 C=Counter(x[-4:] for x in allcf(B+P,3))
 print(sum(C.values()),C)
 for i in range(3):
  c=next((x for x in allcf(B+P,3) if x[-4:]==(0,0,i,i)),None)
  print(c)
