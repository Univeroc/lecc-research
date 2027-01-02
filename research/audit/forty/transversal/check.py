"""Finite sanity checks only. No packages required."""
from itertools import product
from random import Random

def matchings(V):
    if not V:
        yield {}
        return
    x=min(V)
    for y in sorted(V-{x}):
        for M in matchings(V-{x,y}):
            yield {x:y,y:x,**M}

def edges(M):
    return {(x,y) for x,y in M.items() if x<y}

def check(classes,universe):
    flat=[]
    for cls in classes:
        flat.extend(cls)
        assert len(set(v for e in cls for v in e[:2]))==2*len(cls)
    assert len(flat)==len(universe) and set(flat)==universe

def switch(n):
    V=set(range(n))
    cases=0
    for M in matchings(V):
        for choices in product(range(3),repeat=n//2):
            I={e[c-1] for c,e in zip(choices,sorted(edges(M))) if c}
            def visit(P,A):
                nonlocal cases
                if A:
                    z=min(A)
                    visit(P,A-{z})
                    for y in V-I-set(P):
                        visit({**P,y:z,z:y},A-{z})
                    return
                for x in I-set(P):
                    cases+=1
                    W={(*e,0) for e in edges(P)}
                    T={(*e,1) for e in edges(M)}
                    universe=W|T
                    a=x
                    while True:
                        b=M[a]
                        e=(*sorted((a,b)),1)
                        W.add(e)
                        T.remove(e)
                        if b not in P:
                            break
                        a=P[b]
                        f=(*sorted((a,b)),0)
                        W.remove(f)
                        T.add(f)
                    check([W,T],universe)
                    assert all(x not in e[:2] for e in T)
                    assert all(len(I.intersection(e[:2]))==1 for e in W)
                    assert I.intersection(v for e in W for v in e[:2])==I.intersection(P)|{x}
            visit({},I)
    return cases

def balance(n,rng):
    V=set(range(n))
    classes=[]
    for i in range(n-2):
        S=list(range(n))
        rng.shuffle(S)
        classes.append({(*sorted(S[j:j+2]),i) for j in range(0,n,2)})
    classes.extend([set(),set()])
    universe=set().union(*classes)
    while True:
        a,b=max(classes,key=len),min(classes,key=len)
        if len(a)-len(b)<2:
            break
        left=a|b
        while left:
            C={min(left)}
            left-=C
            while True:
                seen={v for e in C for v in e[:2]}
                extra={e for e in left if seen.intersection(e[:2])}
                if not extra:
                    break
                C|=extra
                left-=extra
            if len(C&a)>len(C&b):
                a^=C
                b^=C
                break
        else:
            raise AssertionError
    check(classes,universe)
    misses=[V-{v for e in A for v in e[:2]} for A in classes]
    assert all(len(D)==2 for D in misses)
    assert all(sum(x in D for D in misses)==2 for x in V)
    used=set()
    while len(used)<n:
        x=min(V-used)
        while x not in used:
            i=next(i for i,D in enumerate(misses) if x in D)
            assert all(x not in e[:2] for e in classes[i])
            used.add(x)
            x,=misses[i]-{x}
            misses[i]=set()
    assert not any(misses)

if __name__=="__main__":
    for n in [2,4,6]:
        print("switch",n,switch(n))
    rng=Random(812)
    for n in range(4,22,2):
        for _ in range(40):
            balance(n,rng)
        print("balance",n,40)
