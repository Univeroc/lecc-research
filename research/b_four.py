from block_check import p
from collections import Counter
from itertools import product,combinations
from math import prod
links=list(combinations(range(4),2))
ports=[sorted([i for i,e in enumerate(links) if v in e],key=lambda i:links[i] not in [(0,1),(2,3)]) for v in range(4)]
def local(s):
    T=Counter()
    for x,c in p.items():
        a=(x[0]+1,)+x[1:6]
        if all(b>=2 and (b==2 or s>>i&1) for i,b in enumerate(a)):
            T[x[6:]]+=c
    return {a:c for a,c in T.items() if c}
def contract(T,s):
    z=0
    for st in product(T,repeat=4):
        b=[0]*6
        for w,ids in zip(st,ports):
            for a,i in zip(w,ids):b[i]+=a
        if all(a>=2 and (a==2 or s>>i&1) for i,a in enumerate(b)):
            z+=prod(T[x] for x in st)
    return z
if __name__=="__main__":
 for s in [9,18,27,36,45,54,63]:
    t=local(s)
    print(s,t,[contract(t,u) for u in [0,1,33,63]])
