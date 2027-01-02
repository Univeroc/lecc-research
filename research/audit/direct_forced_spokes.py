from itertools import combinations
row={(0,1):0,(2,5):0,(3,4):0,(0,3):1,(1,2):1,(0,2):2,(1,4):2}
row.update({(i+6,j+6):r for (i,j),r in list(row.items())})
E=list(row)+[(3,9),(4,10),(5,11),(5,11)]
R=list(row.values())+[2,1,1,2]
L=[{0,1,2} if min(i%6,j%6)<3 else {1,2,3} for i,j in E]
def proper(c):
 return all(len({c[j] for j,e in enumerate(E) if i in e})==3 for i in range(12))
assert proper(R)
c=[3 if r==0 and 0 not in S else r for r,S in zip(R,L)]
assert proper(c) and all(x in S for x,S in zip(c,L))
M=[m for m in combinations([e for e,S in zip(E,L) if 0 in S],6) if len(set().union(*m))==12]
assert len(M)==1
print(M,c)

P={e for e,r,S in zip(E,R,L) if r==0 and 0 in S}
D={e for e,r,S in zip(E,R,L) if r==0 and 0 not in S}
N=set(M[0])
for v in [0,6]:
 P.symmetric_difference_update({(v,v+3),(v,v+1),(v+1,v+4)})
assert P==N and D=={(3,4),(9,10)}
for v in [0,6]:
 T=set(combinations(range(v,v+3),2))
 assert T.isdisjoint(N|D) and all(L[E.index(e)]=={0,1,2} for e in T)
assert len(E)==18 and all(sum(i in e for e in E)==3 for i in range(12))
