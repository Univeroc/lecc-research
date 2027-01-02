from itertools import combinations,product
from check_signed_pairs import stars,colorings,by_matchings,read6
from pathlib import Path
E=read6((Path(__file__).resolve().parents[1]/'R4/cubic12.g6').read_text().splitlines()[83])
N=[{a+b-v for a,b in E if v in (a,b)} for v in range(12)]
assert all(len(x)==3 for x in N)
assert all(not N[a]&N[b] for a,b in E)
assert all(len(x&y)<=1 for x,y in combinations(N,2))
F=dict((r,s) for s,r in colorings(E,stars(E)))
B=dict((r,s) for s,r in by_matchings(E,stars(E)))
assert F.keys()==B.keys() and len({F[r]*B[r] for r in F})==1
assert len(F)==4 and sum(F.values())==0
v=[sum(s for r,s in F.items() if r[E.index((1,4))]==r[E.index((0,j))]) for j in (3,5,7)]
assert v==[0,1,-1]
print(E,v)
for t in (3,4,5,6):
 total=sum(__import__('math').prod(F[r] for r in P) for P in product(F,repeat=t) if len({r[3] if i else (r[3]+1)%3 for i,r in enumerate(P)})==1)
 assert abs(total)==1
 print(t,total)
