from b_four import local
from itertools import product
T=local(9)
B=[[sum(T.get((i,a,b),0)*T.get((j,2-a,2-b),0) for a,b in product(range(3),repeat=2)) for j in range(3)]for i in range(3)]
print(B)
R=[r[::-1] for r in B]
print(R)
def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(3))for j in range(3)]for i in range(3)]
def tr(a):return sum(a[i][i] for i in range(3))
print(tr(R),tr(mul(R,R)),tr(mul(mul(R,R),R)))
