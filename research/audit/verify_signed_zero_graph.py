"""Exact certificate for a 10-vertex five-regular graph covered by
LECC_SIGNED_CHARACTERISTIC_ZERO. All decomposition and matrix arithmetic
uses project routines with independent two-way factorization enumeration.
"""

from itertools import combinations
import sys
sys.path.insert(0,'audit')
from check_signed_pairs import stars,colorings,by_matchings,pairs,require
from verify_signed_common_row import rank,subtree

E=[tuple(map(int,t)) for t in (
"01 04 06 08 09 13 15 16 17 24 26 27 28 29 "
"34 35 37 38 48 49 56 57 59 67 89").split()]
S=stars(E)
require(len(set(E))==len(E)==25 and all(sum(v in e for e in E)==5 for v in range(10)), "graph")
# The first assignment from either independent enumerator identifies one
# normalized signed factorization. The full lists are cross-checked below.
A=colorings(E,S)
B=by_matchings(E,S)
require(len(A)==len(B)==len({r for _,r in B}),"decomposition bijection")
sig=dict((r,w) for w,r in B)
require({w*sig[r] for w,r in A}.__len__()==1,"global sign convention")
N=pairs(len(E),A)
require(sum(w for w,_ in A)==0,"signed sum")
W={}
for w,r in A:
    for i in range(5):
        M=tuple(j for j,y in enumerate(r) if y==i)
        W[M]=W.get(M,0)+w
active={M:w for M,w in W.items() if w}
rows=[ [5*int(e in M)-1 for e in range(len(E))] for M in W]
actrows=[ [5*int(e in M)-1 for e in range(len(E))] for M in active]
rn=rank(N); ra=rank(rows); rat=rank(actrows)
require(rank(N+actrows)==rat and rn<=rat<=ra,"row inclusion")
links=[(i,j) for i,j in combinations(range(len(E)),2) if N[i][j]]
old2=[(i,j) for i,j in links if N[i][j]%2]
old4=[(i,j) for i,j in links if N[i][j]%4]
M=(0,9,16,20,24)
require(M in active and active[M]==2,"row coefficient")
T=subtree(len(E),links,M)
require(T and len(T)==4,"selected link tree")
require(all(N[i][j]!=0 for i,j in T),"link tree")
print("vertices=10 edges=25 degree=5 simple=yes")
print("signed_factorizations=",len(A),"C=",sum(w for w,_ in A))
print("rank(N)=",rn,"rank(all centered rows)=",ra,"rank(active centered rows)=",rat,
      "graph dimension bound=",ra-rn)
print("nonzero links=",len(links),"mod2 active=",len(old2),"mod4 active=",len(old4))
print("M=",M,"w_M=",active[M],"rooted link tree=",[(i,j,N[i][j]) for i,j in T])
print("new theorem shared-color conclusion=",5-(ra-rn),
      "common colors on every component when a bad list exists")

R=[e for i,e in enumerate(E) if i not in M]
c=sum(w for w,_ in colorings(R,stars(R)))
require(abs(c)==2 and (rn,ra,rat,len(A))==(12,15,15,144),"residual and ranks")
require(not any(subtree(len(E),old4,m) for m in active),"mod4 obstruction")
print("residual signed sum",c)
