"""Abstract three-row records, not a graph or a bad list."""
from itertools import permutations
from sympy import symbols, expand
from collections import Counter
r=range(3)
z=symbols('x y z')
mom=[[0]*3 for _ in r]
marg=[Counter() for _ in r]
R=[[0]*3 for _ in r]
for p in permutations(r):
    sign=(-1)**sum(p[i]>p[j] for i in r for j in range(i+1,3))
    b=[tuple(int(c!=p[i]) for c in r) for i in r]
    X=[sum(a*t for a,t in zip(row,z)) for row in b]
    h=[(x*x+sum(a*t*t for a,t in zip(row,z)))/2 for x,row in zip(X,b)]
    for i in r:
        marg[i][b[i]]+=sign
        for j in r:
            mom[i][j]+=sign*b[i][0]*b[j][1]
            R[i][j]+=sign*(-sum(h)*(X[i]-X[j])-3*(h[i]*X[j]-h[j]*X[i]))
assert all(not any(c.values()) for c in marg)
assert all(expand(v)==0 for row in R for v in row)
assert mom[0][1]!=0
print(mom)
