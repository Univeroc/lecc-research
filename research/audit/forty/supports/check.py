from itertools import permutations,product
from math import factorial
def check(k):
 n=0;s=0
 # edges a12,a23,a34 and b24,b41,b13. boundary on both paths all zero
 paths=[]
 for x,y,z in product(range(k),repeat=3):
  if x and z and x!=y and y!=z:paths.append([(0,x),(x,y),(y,z),(z,0)])
 for a,b in product(paths,repeat=2):
  sg=1
  for x,j in zip(a,(2,0,3,1)):
   y=b[j]
   if set(x)!=set(y):break
   if x!=y:sg=-sg
  else:n+=1;s+=sg
 print(k,n,s, s*factorial(k-2)**4)
for k in range(3,9):check(k)
