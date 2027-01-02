from itertools import permutations,product
from math import prod
p=list(permutations(range(3)))
edges=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
slots=[[i for i,e in enumerate(edges) if v in e] for v in range(6)]
def sign(t):
 return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
signs=[]
for t in product(range(3),repeat=9):
 rows=[tuple(t[i] for i in s) for s in slots]
 if all(r in p for r in rows):signs.append(prod(map(sign,rows)))
print(signs)
assert len(signs)==abs(sum(signs))==6
