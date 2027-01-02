"""Independent local expansion for single-color specialization (1,0,0)."""
from itertools import permutations
from collections import defaultdict,Counter
def residual(edges,s,u=0,cap=None):
    vertices=sorted(set().union(*edges))
    todo=set(vertices)
    p={bytes(len(edges)):1}
    while todo:
        v=max(sorted(todo),key=lambda v:sum(v in e and not set(e)<=todo for e in edges))
        todo.remove(v)
        star=[i for i,e in enumerate(edges) if v in e]
        q=defaultdict(int)
        for t,c in p.items():
            if cap is not None and 3*(len(vertices)-len(todo)-1)-sum(t)>cap:continue
            for a in permutations(range(3)):
                b=bytearray(t); w=c
                for i,j in zip(star,a):
                    b[i]+=j
                    if b[i]>2:
                        if not (s|u)>>i&1: break
                        if (s&u)>>i&1: b[i]-=2
                        else:
                            if (u>>i&1) and b[i]%2:w=-w
                            b[i]=2
                else:
                    q[bytes(b)]+=w*(-1)**sum(a[i]>a[j] for i in range(3) for j in range(i+1,3))
        p={t:c for t,c in q.items() if c}
        if not p:break
    return Counter(2*len(edges)-sum(t) for t in p)
if __name__=='__main__':
    edges=[(i,j) for i in range(2) for j in range(2,5)]+[(i,j) for i in range(5,7) for j in range(7,10)]+[(i,i+5) for i in range(2,5)]
    for s in [7,9,63,4105,12315,28735]:
        print(s,residual(edges,s))
