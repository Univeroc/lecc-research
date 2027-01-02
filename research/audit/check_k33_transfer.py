"""Cross-check the boundary reduction of K3,3 minus one edge.
Pure Python, no external solver. All arithmetic in this file is exact.
"""
from itertools import product, combinations, permutations
from collections import Counter, defaultdict

def coefficient_check():
    # Ports 8,9, arms 0..3, middle 4..7 in row-major order.
    order = [(0,1,8),(2,3,9),(0,4,5),(1,6,7),(2,4,6),(3,5,7)]
    perm = [(p,(-1)**sum(a>b for a,b in combinations(p,2)))
            for p in permutations(range(3))]
    table = Counter()
    for choices in product(perm,repeat=6):
        e = [0]*10
        value = 1
        for (p,sign),edges in zip(choices,order):
            value *= sign
            for i,a in zip(edges,p):
                e[i] += a
        if min(e[:8]) < 2:
            continue
        t = tuple(i for i,v in enumerate(e)
                  for _ in range(v - 2*(i < 8)))
        assert len(t)==2
        table[t] += value
    want = Counter()
    for i,s in enumerate((3,-3,-3,3),4):
        for j in [i,8,9]:
            want[i,j] = s
    for a,b in [('02 13','03 12'),('05 16','04 17'),('26 35','24 37')]:
        for p in a.split():
            want[tuple(map(int,p))] = 3
        for p in b.split():
            want[tuple(map(int,p))] = -3
    assert table==want
    print('determinant assignments',len(perm)**6,'nonzero moments',len(want))

def contraction_check():
    # Entry i,j for an arm is 0,1,u,v according as the sum i+j is <2,2,3,4.
    eps = {p:(-1)**sum(a>b for a,b in combinations(p,2)) for p in permutations(range(3))}
    q = Counter()
    for (x,u,v),(y,w,t) in product(eps,repeat=2):
        if u+w<2 or v+t<2:
            continue
        # Filter the free X leg by 1, alpha, beta.
        for shift in range(x+1):
            q[x-shift,y,shift,u+w-2,v+t-2]+=eps[x,u,v]*eps[y,w,t]
    need = Counter()
    for x in range(3):
        for shift in range(x+1):
            need[x-shift,2-x,shift,0,0]=-2
    for x in range(2):
        for shift in range(x+1):
            need[x-shift,1-x,shift,1,0]=1
            need[x-shift,1-x,shift,0,1]=1
    need[0,0,0,1,1]=-2
    need[0,0,0,2,0]=1
    need[0,0,0,0,2]=1
    assert q==need
    print('two-arm contraction',len(need))

def center(h,r,c):
    H = set(range(h))
    R = [set(range(h+i*r,h+(i+1)*r)) for i in range(2)]
    x = h+2*r
    C = [set(range(x+j*c,x+(j+1)*c)) for j in range(2)]
    L = [H|R[i]|C[j] for i in range(2) for j in range(2)]
    return [p for p in product(*L) if all(p[i]!=p[j] for i,j in [(0,1),(2,3),(0,2),(1,3)])]

def sides(m,base):
    for a in range(4):
        for p in combinations(range(m),3-a):
            for b in range(4):
                for q in combinations(range(m),3-b):
                    for overlap in range(min(a,b)+1):
                        yield (frozenset(p)|frozenset(range(base,base+a)),
                               frozenset(q)|frozenset(range(base,base+overlap))
                               |frozenset(range(base+a,base+a+b-overlap)))

def profile(sols,P,side):
    # Use the two-element Hall test at the two arms of one terminal.
    A,B = P
    posA,posB = ((0,1),(2,3)) if not side else ((0,2),(1,3))
    M = {t:0 for t in sorted(A|B)+[-1]}
    for k,p in enumerate(sols):
        a = A.difference([p[i] for i in posA])
        b = B.difference([p[i] for i in posB])
        u = a | b
        if len(u)==1:
            continue
        blocked = ((a if len(a)==1 else set()) | (b if len(b)==1 else set()) |
                   (u if len(u)==2 else set()))
        for t in M:
            if t not in blocked:
                M[t] |= 1<<k
    # If a dropped input fails, the fresh symbol -1 must also fail.
    return tuple((t,f) for t,f in M.items() if t==-1 or f!=M[-1])

def balanced_check():
    # All 0/1 additive patterns on each middle colour support have
    # a common, a row, or a column as support. We may transpose r,c.
    n = 0
    for h in range(3,-1,-1):
        for r in range(3-h,-1,-1):
            c = 3-h-r
            if r<c:
                continue
            m = h+2*(r+c)
            sol = center(h,r,c)
            # Names outside the middle are separated on the two sides.
            side = [{profile(sol,P,i) for P in sides(m,8+i*9)} for i in range(2)]
            nonempty = 0
            for X,Y in product(*side):
                D = [(a,b) for a,x in X for b,y in Y if not x&y]
                if D:
                    U = {t for pair in D for t in pair}
                    assert -1 not in U and len(U)<=3 and all(a!=b for a,b in D)
                    nonempty += 1
            n += len(side[0])*len(side[1])
            print((h,r,c),len(sol),len(side[0]),len(side[1]),nonempty)
    print('profile pairs',n)

def direct(E,L,ends,fixed):
    # No masks, transfer functions, or determinants.
    used = defaultdict(set)
    for u,t in zip(ends,fixed):
        used[u].add(t)
    def solve(k):
        if k==len(E):
            return True
        u,v = E[k]
        for x in L[k]:
            if x in used[u] or x in used[v]:
                continue
            used[u].add(x)
            used[v].add(x)
            if solve(k+1):
                return True
            used[u].remove(x)
            used[v].remove(x)
        return False
    return solve(0)

def gadget_check():
    E = [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]
    L = [(1,2,3)]*2+[(0,2,3)]*2+[(0,1,2)]*4
    G = [(0,2),(0,2),(1,3),(1,3),(2,3)]
    M = [(1,2,3)]*2+[(0,2,3)]*2+[(2,1,0)]
    for edges,lists in [(E,L),(G,M)]:
        D = {p for p in product(range(6),repeat=2) if not direct(edges,lists,(0,1),p)}
        assert D=={(2,3),(3,2),(3,3)}
    print('sharp example and replacement',sorted(D))

if __name__=='__main__':
    coefficient_check()
    contraction_check()
    balanced_check()
    gadget_check()
