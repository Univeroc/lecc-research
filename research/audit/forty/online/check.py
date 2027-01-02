from itertools import combinations, product
from collections import Counter
# All unlabelled colours have a nonzero incidence bit mask on A,B,C.
def patterns(i=1,counts=(3,3,3),seq=()):
    if i==8:
        if not any(counts):
            yield tuple(frozenset(t for t,m in enumerate(seq) if m>>j&1) for j in range(3))
        return
    for r in range(1+min(v for j,v in enumerate(counts) if i>>j&1)):
        yield from patterns(i+1,tuple(v-r*(i>>j&1) for j,v in enumerate(counts)),seq+(i,)*r)
def fill(A,B,C,x,y,z):
    return any(len({a,b,c})==3 for a,b,c in product(A-{x,y},B-{x,z},C-{y,z}))
t=Counter()
for A,B,C in patterns():
    U=(A|B|C)|{-1,-2,-3}
    if len({A,B,C})==3:
        n=0
        for x in U:
            n+=sum(not fill(A,B,C,x,y,z) for y,z in product(U,repeat=2))>=2
        assert n<=2
        t['rare',n]+=1
    if A==B:
        for x,y,z in product(U,repeat=3):
            if y!=z and any(len(A-{x,d})>=2 for d in C-{y,z}):
                assert fill(A,B,C,x,y,z)
                t['parallel_triples']+=1
        t['parallel_patterns']+=1
print(t)
