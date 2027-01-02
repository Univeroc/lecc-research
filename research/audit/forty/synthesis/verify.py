from six import *
from block import B,allcf
A=[(0,6),(1,6),(0,9),(1,9)]
C=[e for e in B if e not in A+[(6,7),(9,10)]]
I=tuple(1<<i for i in range(6))
J=tuple(sum(1<<j for j,(u,v) in enumerate(U) if (x==y and u==v and x!=u) or x!=y and (x,y)==(u,v)) for x,y in U)
for E,p,M in [(A,[0,1,6,9],I),(C,[7,10,2,3],J)]:
 R={x[-4:] for x in allcf(E+[(v,12+v) for v in p],3)}
 assert R=={(a,b,c,d) for a,b in S for c,d in S if M[U.index(tuple(sorted((a,b))))]&(1<<U.index(tuple(sorted((c,d)))))}
 print(len(R))
P=[tuple(1<<U.index(tuple(sorted((p[x],p[y])))) for x,y in U) for p in permutations(range(3))]
G=minimal({mul(mul(p,L),q) for h in range(3) for L in trans(h) for p in P for q in P}|{I})
def trace(M):return sum(bool(x&(1<<j)) for j,x in enumerate(M))
print(len(G),min(map(trace,G)))
cur=G
while True:
 nxt=minimal(set(cur)|{mul(a,b) for a in cur for b in G+[J]})
 print(len(nxt),min(map(trace,nxt)),flush=True)
 assert min(map(trace,nxt))
 if set(nxt)==set(cur):break
 cur=nxt
