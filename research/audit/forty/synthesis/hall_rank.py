from pieces import *
import random
def rank(M):
 A=[r[:] for r in M]
 p=1000003
 r=0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if i is None:continue
  A[i],A[r]=A[r],A[i]
  d=pow(A[r][j],-1,p)
  A[r]=[(x*d)%p for x in A[r]]
  for i in range(r+1,len(A)):
   a=A[i][j]
   A[i]=[(x-y*a)%p for x,y in zip(A[i],A[r])]
  r+=1
 return r
def T(E,p):
 w=[[random.randrange(100) for _ in range(3)] for e in E]
 # labels for each port at vertex, +/- sign. edge labels a+b<=2
 ord=[0,6,1,9] if len(E)==4 else [7,4,10,11,2,8,5,3]
 inc={i:[j for j,e in enumerate(E) if i in e]+([len(E)+p.index(i)] if i in p else []) for i in ord}
 Q={}
 R=[[0]*9 for i in range(9)]
 def rec(t,wt):
  if t==len(ord):
   a,b,c,d=[Q[len(E)+i] for i in range(4)]
   R[3*a+b][3*c+d]+=wt
   return
  v=ord[t]
  for x in permutations3:
   h=wt
   changes=[]
   for a,e in zip(x,inc[v]):
    if e in Q:
     if a+Q[e]>2:h=0;break
     h*=w[e][a+Q[e]]
    else:Q[e]=a;changes.append(e)
   if h:rec(t+1,h*sign[x])
   for e in changes:del Q[e]
 from itertools import permutations
 permutations3=list(permutations(range(3)))
 sign={x:(-1)**sum(a>b for i,a in enumerate(x) for b in x[i+1:]) for x in permutations3}
 rec(0,1)
 return R
if __name__=='__main__':
 for E,p in [(A,[0,1,6,9]),(C,[7,10,2,3])]:
  M=T(E,p)
  print(rank(M))
  for r in M:print(r)
