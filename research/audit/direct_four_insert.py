from itertools import permutations,product,combinations
from math import prod
p=list(permutations(range(3)))
s={x:(-1)**sum(x[i]>x[j] for i,j in combinations(range(3),2)) for x in p}
T=[[0]*3 for _ in range(3)]
for x in product(p,repeat=4):
 if all(x[i][j-1]+x[j][i]==2 for i,j in combinations(range(4),2) if (i,j)!=(0,1)):
  T[x[0][0]][x[1][0]]+=prod(map(s.get,x))
print(T)
assert abs(T[0][2])==2 and all(T[i][j]==T[0][2]*(i+j==2) for i,j in product(range(3),repeat=2))
