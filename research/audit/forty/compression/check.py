from itertools import product,combinations
Q=range(4)
E=list(product(range(3),range(3,6)))
w=(0,0,0,0,1,2,1,3,3)
sol=(1,2,3,2,0,1,0,1,2)
paths={'01':['01','02','03','176','254'],'02':['01','02','03','145'],'03':['01','02','03','067','78'],'12':['4106','536'],'13':['458','4106','78'],'23':['547','78']}
assert all(sol[i]!=x for i,x in enumerate(w))
assert all(len({sol[i] for i,e in enumerate(E) if v in e})==3 for v in range(6))
def connected(U,edges):
 seen={min(U)}
 for _ in U:
  for x,y in edges:
   if x in seen or y in seen:seen.update((x,y))
 return seen==U
for c in Q:
 U={i for i,x in enumerate(w) if x!=c}
 assert connected(U,[(i,j) for i,j in combinations(U,2) if set(E[i])&set(E[j])])
for a,b in combinations(Q,2):
 U={i for i,x in enumerate(w) if x in (a,b)}
 links=[]
 for P in paths[str(a)+str(b)]:
  p=list(map(int,P));i,j=p[0],p[-1]
  assert i in U and j in U and not U.intersection(p[1:-1])
  assert (len(p)%2)==(w[i]!=w[j])
  assert all(set(E[x])&set(E[y]) for x,y in zip(p,p[1:]))
  assert len(set().union(*(E[h] for h in p)))==len(p)+1
  links.append((i,j))
 assert connected(U,links)
print('K33: 6 pairs, 4 connected supports, proper solution OK')
def records(lists):
 ans=set()
 for z in product(*(s+'-' for s in lists)):
  if all(z[i]=='-' or z[i]!=z[i-1] for i in range(4)):
   ans.add(tuple('*' if x in 'ab' else x for x in z))
 return ans
X=records(('axy','abx','abx','bxy'))
Y=records(('axy','abx','abx','axy'))
print('C4: original and compressed projected partial solutions',len(X),len(Y))
assert Y<=X
