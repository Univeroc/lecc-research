"""Run python audit/verify_port_collision.py with assertions enabled."""
from itertools import product, combinations
from pathlib import Path
from check_signed_pairs import read6
E=read6((Path(__file__).resolve().parents[1]/'R4/cubic12.g6').read_text().splitlines()[83])[3:]
ports=(3,5,7)
sides=[[e for e in E if v in e] for v in ports]
def solve(D):
 if not D:return True
 e=min(D,key=lambda a:len(D[a]))
 return any(solve({f:(S-{x} if set(e)&set(f) else S) for f,S in D.items() if f!=e}) for x in D[e])
for n in range(4):
 fail=[];count=0
 for C in combinations(range(3),n):
  for edges in product(*(sides[i] for i in C)):
   for b in product(range(3),repeat=n):
    count+=1
    D={e:set(range(3))-{i for i,v in enumerate(ports) if v in e and i not in C} for e in E}
    for e,x in zip(edges,b):D[e].discard(x)
    if not solve(D):fail.append((edges,b))
 assert count==[1,18,108,216][n]
 assert fail==([(((3,9),(5,8)),(2,2)),(((3,9),(1,7)),(1,1)),(((2,5),(7,10)),(0,0))] if n==2 else [])
 print(n,count,fail)

def witness(D):
 if not D:return {}
 e=min(D,key=lambda a:len(D[a]))
 for x in sorted(D[e]):
  r=witness({f:(S-{x} if set(e)&set(f) else S) for f,S in D.items() if f!=e})
  if r is not None:return {e:x,**r}
for v,e in [(7,(1,7)),(5,(5,8))]:
 D={f:set(range(3))-{0 for _ in [0] if v in f} for f in E}
 for f in [(3,9),(5,8),(1,7)]:D[f]={1,2}
 D[e]={3}
 r=witness(D)
 print(v, E, [r[f] for f in E] if r else None)
 assert r is not None and set(r)==set(E)
 assert all(r[f] in D[f] for f in E)
 assert all(r[f]!=r[g] for f,g in combinations(E,2) if set(f)&set(g))
 assert all(r[f]!=0 for f in E if v in f)
 assert all(r[f] in {0,1,2} for f in E if f!=e)
print("both verified")
for i,j,a,b in [(0,1,(3,9),(5,8)),(0,2,(3,9),(1,7)),(1,2,(2,5),(7,10))]:
 bad=[]
 for x in product(*(range(5 if h in (i,j) else 4) for h in range(3))):
  D={e:set(range(3)) for e in E}
  D[a]={1,2,4};D[b]={1,2,4}
  for h,v in enumerate(ports):
   for e in sides[h]:D[e].discard(x[h])
  if not solve(D):bad.append(x)
 print(a,b,bad)
 assert bad==[tuple(4 if h in (i,j) else 0 for h in range(3))]
