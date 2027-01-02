from itertools import permutations,product
p=list(permutations(range(3)))
def s(t):return (1 if t in (p[0],p[3],p[4]) else -1) if t in p else 0
def mat(d):
 M=[[0]*3 for _ in range(3)]
 for x,y,z in product(p,repeat=3):
  for b in range(3):
   M[x[0]][b]+=s(x)*s(y)*s(z)*s((2-b,2-y[0],2-z[0]))*s((2-x[1],2+d-y[1],2-z[1]))*s((2-x[2],2-y[2],2-z[2]))
 return M
def mul(A,B):return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
A,B=mat(-1),mat(1)
print(mat(0),A,B)
D=mul(A,B)
print(sum(r[i] for i,r in enumerate(mul(D,D))))
assert mat(0)==[[0]*3 for _ in range(3)]
assert A==[[0,0,0],[3,0,0],[0,3,0]]
assert B==list(map(list,zip(*A)))
assert sum(r[i] for i,r in enumerate(mul(D,D)))==162
