from b_four import local
from itertools import product
T=local(9)
I=list(product(range(3),repeat=2))
D=[[sum(T.get((i,a,2-c),0)*T.get((2-i,b,2-d),0) for i in range(3)) for c,d in I] for a,b in I]
M=D
for k in range(1,13):
 print(k,sum(M[i][i] for i in range(9)), sum(M[i][3*(i%3)+i//3] for i in range(9)))
 M=[[sum(x*y for x,y in zip(row,col)) for col in zip(*D)]for row in M]
print(D)
