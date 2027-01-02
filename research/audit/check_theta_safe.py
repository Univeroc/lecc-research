from itertools import combinations,product
A=set(range(3))
sets=list(map(set,combinations(range(5),3)))
R={}
for B,S,T in product(sets,repeat=3):
 f=frozenset((a,b) for a,b in product(A,A) if not any(len({a,c}&S)<=1 and len({b,c}&T)<=1 for c in B))
 R[f]=(B,S,T)
print(len(R))
for p in combinations(R,3):
 if len(set.union(set(),*p))==9:
  print([(R[f],sorted(f)) for f in p])
  break
assert len(set.union(set(),*p))==9
# Split the five matching variables into ten actual vertices.
E=[(2*i,2*i+1) for i in range(5)]
L=[A,A]+[R[f][0] for f in p]
for i,f in enumerate(p):
 E.extend([(int(i==2),4+2*i),(2+int(i!=0),5+2*i)])
 L.extend(R[f][1:])
def adj(i,j):return bool(set(E[i])&set(E[j]))
def valid(c):
 return all(x in L[i] for i,x in enumerate(c)) and all(c[i]!=c[j] for i,j in combinations(range(len(c)),2) if adj(i,j))
for m in product(*L[:5]):
 D=[L[i]-{m[j] for j in range(5) if adj(i,j)} for i in range(5,11)]
 assert min(map(len,D))==1
for m in product(*L[:5]):
 D=[L[i]-{m[j] for j in range(5) if adj(i,j)} for i in range(5,11)]
 if sum(len(d)==1 for d in D)==1:
  c=list(m)+[None]*6
  for i in sorted(range(5,11),key=lambda j:len(D[j-5])):
   c[i]=min(D[i-5]-{c[j] for j in range(5,11) if adj(i,j)})
  assert valid(c)
  print(E,c)
  break
else:raise AssertionError
side={0:0}
for _ in range(10):
 for u,v in E:
  if u in side:side.setdefault(v,1-side[u])
  if v in side:side.setdefault(u,1-side[v])
print(side,[(u,v) for u,v in E if side[u]==side[v]])
cycle=[0,4,5,2,3,7,6,0]
assert len(side)==10 and all(tuple(sorted(e)) in E for e in zip(cycle,cycle[1:]))
ordinary=[0]*5+[1,1,2,1,1,2]
assert all(ordinary[i]!=ordinary[j] for i,j in combinations(range(len(E)),2) if adj(i,j))
