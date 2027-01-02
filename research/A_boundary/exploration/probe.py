from itertools import product,combinations
from functools import lru_cache
from collections import Counter
def relation_func(edges,ports):
    n=max(max(x) for x in edges)+1
    @lru_cache(None)
    def possible(L):
        ret=set()
        used=[0]*n
        def dfs(i):
            if i==len(edges):
                ret.add(tuple(used[v] for v in ports))
                return
            u,v=edges[i]
            for c in L[i]:
                b=1<<c
                if not ((used[u]|used[v])&b):
                    used[u]|=b;used[v]|=b;dfs(i+1);used[u]^=b;used[v]^=b
        dfs(0)
        return ret
    return possible
T=([(0,1),(1,2),(2,0)],[0,1,2])
D=([(0,1),(0,1),(1,2)],[0,2,2])
H=([(0,1),(0,1),(1,2),(2,3),(2,4),(3,4)],[0,3,4])
K=([(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)],[0,1,2])
def scan(obj,k,cuts):
  E,P=obj
  poss=relation_func(E,P)
  C=list(combinations(range(1,k+1),3))
  box={}
  for cut in cuts:
    X=list(product(*cut))
    box[cut]=(0,)*(0)
    mask={}
    for i,t in enumerate(X):
      if any(P[a]==P[b] and t[a]==t[b] for a,b in combinations(range(3),2)):continue
      for j,x in enumerate(t):
        for m in range(2**(k+1)):
          if m & (1<<x)==0: mask[j,m]=mask.get((j,m),0)|(1<<i)
    rain=sum(1<<i for i,t in enumerate(X) if len(set(t))==3)
    box[cut]=(mask,rain,{})
  for L in product(C,repeat=len(E)):
    if set(range(1,k+1))!=set().union(*L,*cuts[0]) and len(cuts)==1:continue
    B=poss(L)
    for cut,(ma,r,log) in box.items():
        R=0
        for u,v,w in B:
            R|=ma.get((0,u),0)&ma.get((1,v),0)&ma.get((2,w),0)
        log.setdefault((R.bit_count(),(R&r).bit_count()),L)
  for cut,(_,r,log) in box.items():
    print(len(E),P,k,cut,r.bit_count(),sorted(log))
    for (s,b),L in sorted(log.items()):
        if (b<r.bit_count() and s<=13 or s in [7,8,9]):print('! ',s,b,L);break
if __name__=='__main__':
  a,b,c,d=combinations(range(1,5),3)
  cuts=[(a,a,a),(a,a,b),(a,b,a),(a,b,c)]
  for obj in (T,D,H,K):scan(obj,4,cuts)
