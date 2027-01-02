"""Python 3.11+. Petersen four-port relation and fixed sequence."""
from itertools import product
import sys

E = [(1,2),(2,3),(3,4),(7,9),(9,6),(6,8),(1,6),(2,7),(3,8),(4,9)]
V = {1,2,3,4,6,7,8,9}
P = [1,4,7,8]                  # A, C, B, D
def possibilities():
    for i in range(1 << len(E)):
        edges = tuple(j for j in range(len(E)) if i >> j & 1)
        ends = [v for j in edges for v in E[j]]
        if len(set(ends)) != len(ends) or not V-set(ends) <= set(P):
            continue
        yield sum(1 << j for j,v in enumerate(P) if v not in ends), edges

T = sorted(possibilities())
def brute(k,t):
    """All multisets of kt individual matching types, up to colour names."""
    cap = [t]*6 + [(k-2)*t]*4 + [t]*4
    costs = [edges + tuple(10+j for j in range(4) if z>>j&1)
             for z,edges in T]
    hits, mult = set(), [0]*16
    def go(left,start):
        if not left:
            if not any(cap): hits.add(tuple(mult))
            return
        if max(cap) > left: return
        for i in range(start,len(T)):
            if any(cap[e]==0 for e in costs[i]): continue
            z = T[i][0]
            mult[z] += 1
            for e in costs[i]: cap[e] -= 1
            go(left-1,i)
            for e in costs[i]: cap[e] += 1
            mult[z] -= 1
    go(k*t,0)
    return hits

def predicted(k,t):
    for a,b,r in product(range(t+1),repeat=3):
        p = t-a-b-r
        if p < abs(a-b): continue
        z = [0]*16
        z[3]=z[12]=p
        z[5]=z[10]=a
        z[6]=z[9]=b
        z[15]=r
        z[0]=k*t-sum(z)
        yield tuple(z)

def check_cell(k,t,A,C,B,D):
    """Build matching types with the formula, then inspect each vertex."""
    U = set(range(k*t))
    assert all(len(Z)==t and Z<=U for Z in (A,C,B,D))
    assert not (A^B^C^D)
    groups = [[] for _ in range(16)]
    for c in U:
        groups[sum(1<<i for i,Z in enumerate((A,C,B,D)) if c in Z)].append(c)
    p,a,b = (len(groups[i]) for i in (3,5,6))
    s,h = max(b-a,0),max(a-b,0)
    assert p>=s and p>=h
    split = {0:t-h-b,3:s,12:h}
    inc = [set() for _ in E]
    for z,L in enumerate(groups):
        if not L: continue
        choices = [f for m,f in T if m==z]
        for i,c in enumerate(L):
            for e in choices[int(z in split and i>=split[z])]:
                inc[e].add(c)
    assert list(map(len,inc)) == [t]*6 + [(k-2)*t]*4
    # Split each spoke into k-2 separately indexed edges of size t.
    seen = {v:set() for v in V}
    def add(v,Z):
        assert len(Z)==t and not (seen[v]&Z)
        seen[v].update(Z)
    for v,Z in zip(P,(A,C,B,D)): add(v,Z)
    for (u,v),S in zip(E,inc):
        for j in range(0,len(S),t):
            Z = set(sorted(S)[j:j+t])
            add(u,Z)
            add(v,Z)
    assert all(Z==U for Z in seen.values())

def first(S,n):
    return set(sorted(S)[:n])

def path(k,t,A,B,C,D):
    assert not (A&B or C&D)
    layers = [A,A,B,B]
    U = set(range(t*k))
    seq = []
    def switch(i,j,X,Y):
        before,aux = layers[i],layers[j]
        after,aux2 = before^X^Y,aux^X^Y
        check_cell(k,t,before,after,aux,aux2)
        layers[i],layers[j] = after,aux2
        seq.append((i,j))
    def move(i,j,target):
        X,Y = layers[i]-target,target-layers[i]
        assert len(X)==len(Y) and not target&layers[j]
        for _ in range(3):
            n = min(len(X),t//2)
            R,S,H = first(X,n),first(Y,n),first(layers[j],n)
            X,Y = X-R,Y-S
            for L,M in [(R,H),(H,S)]:
                switch(i,j,L,M)
                switch(i+1,j,L,M)
        assert layers[i]==layers[i+1]==target and layers[j]==layers[j+1]
    F = (B-C) | first(U-(A|B|C),len(B&C))
    move(2,0,F)
    move(0,2,C)
    move(2,0,D)
    assert layers==[C,C,D,D]
    return tuple(seq)

def cases(k,t):
    # Representatives under palette permutations. The four entries
    # record |A cap C|, |A cap D|, |B cap C|, |B cap D|.
    A = set(range(t))
    B = set(range(t,2*t))
    R = set(range(2*t,k*t))
    for x,y,z,w in product(range(t+1),repeat=4):
        if max(x+y,z+w,x+z,y+w)>t or 2*t-x-y-z-w>len(R): continue
        C = first(A,x)|first(B,z)|first(R,t-x-z)
        D = first(A-C,y)|first(B-C,w)|first(R-C,t-y-w)
        yield A,B,C,D

if __name__=='__main__':
    assert __debug__
    print('Python',sys.version.split()[0], 'types',T)
    for k,t in [(3,1),(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)]:
        observed = brute(k,t)
        assert observed==set(predicted(k,t))
        print('relation',k,t,len(observed))
    pattern = None
    n = 0
    for k,t in product(range(3,6),range(2,7)):
        for args in cases(k,t):
            seq = path(k,t,*args)
            if pattern is None: pattern = seq
            assert pattern==seq and len(pattern)==36
            n += 1
    print('routes',n,'cells',36*n,'OK')

