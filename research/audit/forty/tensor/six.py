from itertools import combinations
from collections import Counter
E=list(combinations(range(6),2));M=[tuple(E.index(x) for x in (a,b,c)) for a,b,c in combinations(E,3) if len(set(a+b+c))==6]
def sub(s):return [i for i in range(15) if s>>i&1]
P=[sum(1<<e for e in m) for m in M]; I=[sum(1<<i for i,m in enumerate(M) if e in m) for e in range(15)]
def reduce(r,piv):
 r=[float(x) for x in r]
 for i,u in piv.items():
  if abs(r[i])>1e-7:r=[a-r[i]*b for a,b in zip(r,u)]
 i=next((i for i,a in enumerate(r) if abs(a)>1e-7),None)
 if i==None:return False
 piv[i]=[a/r[i]for a in r]
 return True
def test(c,b,a):
 pib={};Q=sub(c)
 for i in sub(32767^b):reduce([(I[i]>>j)&1 for j in Q],pib)
 if not a:reduce([1]*len(Q),pib)
 lost=[]
 for j in Q:
  if not reduce([j==i for i in Q],pib.copy()):lost.append(('c',j))
 for i in sub(b):
  if not reduce([(I[i]>>j)&1 for j in Q],pib.copy()):lost.append(('b',i))
 if a and not reduce([1]*len(Q),pib.copy()):lost.append(('a',0))
 return lost
if __name__=='__main__':
 print(E,M)
 cnt=Counter()
 for c in range(1,32768):
  if any((x&c).bit_count()==1 for x in I):continue
  lost=test(c,0,0)
  cnt[c.bit_count(),bool(lost)]+=1
  if lost and cnt[c.bit_count(),True]==1:print(c,sub(c),lost)
 print(cnt)
