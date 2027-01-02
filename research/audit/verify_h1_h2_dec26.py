"""Supervision: integral checks of G24, the G10 witness, and the G44 peeling trace. Run without -O."""
from itertools import combinations, permutations, product
from functools import lru_cache


def moments(edges):
    # Direct recursion on the *whole* graph. No split or 4-cut assumption.
    # Require final exponent (2,...,2) for D0 and allow one 1 and one 3 for D1.
    vertices = sorted(set().union(*edges))
    m = len(edges)
    inc = [tuple(i for i, e in enumerate(edges) if v in e) for v in vertices]
    assert all(len(s) == 3 for s in inc)
    signs = [(p, (-1)**sum(a > b for a,b in combinations(p,2))) for p in permutations(range(3))]
    order = []
    front = set()
    while len(order) < len(vertices):
        v = min(set(vertices)-set(order), key=lambda x:(len(front ^ set(inc[x])), x))
        order.append(v)
        front ^= set(inc[v])
    pos = {v:i for i,v in enumerate(order)}
    @lru_cache(None)
    def coeff(t, exps):
        if t == len(vertices):
            return 1
        v = order[t]
        ids = inc[v]
        out = 0
        for p, sign in signs:
            rem = list(exps)
            for i,d in zip(ids,p):
                rem[i] -= d
                if rem[i] < 0 or rem[i] > 2 or (max(pos[x] for x in edges[i]) == t and rem[i]):
                    break
            else:
                out += sign * coeff(t+1,tuple(rem))
        return out
    # Unvisited target exponents may be 3. On a visited edge at most one end remains.
    A = [[coeff(0,tuple(2-(k==i)+(k==j) for k in range(m))) for j in range(m)] for i in range(m)]
    coeff.cache_clear()
    return A


def det(M):
    A = [row[:] for row in M]
    prev = sign = 1
    for k in range(len(A)-1):
        if not A[k][k]:
            h = next((j for j in range(k+1,len(A)) if A[j][k]),None)
            if h is None:
                return 0
            A[k],A[h] = A[h],A[k]
            sign = -sign
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                n = A[k][k]*A[i][j]-A[i][k]*A[k][j]
                assert n % prev == 0
                A[i][j] = n//prev
        prev = A[k][k]
    return sign*A[-1][-1]


def check24():
    S = sorted(tuple(sorted(e)) for e in ([(i,(i+1)%12) for i in range(12)]+[(10,6),(11,5),(0,3),(8,4),(7,2),(9,1)]))
    cut = [(0,1),(2,7)]
    oc = [0,1,2,1,2,2,0,0,2,1,0,1,1,2,2,0,1,0]
    assert all({c for e,c in zip(S,oc) if v in e}=={0,1,2} for v in range(12))
    assert all(oc[S.index(e)]==0 for e in cut)
    E = sorted([(a+j,b+j) for a,b in S if (a,b) not in cut for j in (0,12)] + [(v,v+12) for e in cut for v in e])
    A = moments(E)
    assert len(A)==36 and all(row[i]==72 for i,row in enumerate(A))
    nz = sum(x!=0 for row in A for x in row)
    d = det(A)
    print("G24, D0", A[0][0], "nonzero", nz, "integer determinant", d, "mod 101",d%101)
    assert nz==1196 and d!=0


def check10():
    raw = "03 14 25 06 16 26 17 27 37 08 48 58 39 49 59".split()
    E = [tuple(map(int,e)) for e in raw]
    lists = "123 234 124 123 134 124 124 124 124 123 123 123 134 134 134".split()
    phi = "122314412231314"
    V = set(range(10))
    assert all(c in L for c,L in zip(phi,lists))
    assert all(len({phi[i] for i,e in enumerate(E) if v in e})==3 for v in V)
    assert min(sum(len(set(e)&set(S))==1 for e in E) for m in range(2,6) for S in combinations(V,m))>=4
    def match(F,k):
        return [s for s in combinations(F,k) if len(set().union(*(E[i] for i in s)))==2*k]
    Ms = match(range(15),5)
    assert any(set(a).isdisjoint(b) for a,b in combinations(Ms,2))
    supports = [[i for i,L in enumerate(lists) if c in L] for c in '1234']
    allmatch = []
    for F in supports:
        mm = [s for k in range(1,6) for s in match(F,k)]
        assert len(F)<3*max(map(len,mm)) and len(F)<15
        allmatch.append(mm)
    # Decomposition ranks: enumerate all possible middle rows, then both cyclic directions per even cycle.
    R = []
    for M in Ms:
        un = set(range(15))-set(M)
        cycles = []
        while un:
            i = min(un)
            a,b = E[i]
            un.remove(i)
            cyc = [(i,a,b)]
            while b!=a:
                j, = [j for j in un if b in E[j]]
                un.remove(j)
                s, = set(E[j])-{b}
                cyc.append((j,b,s))
                b = s
            cycles.append(cyc)
        if any(len(C)%2 for C in cycles):
            continue
        for dirs in product([0,2],repeat=len(cycles)):
            rk = {(i,v):1 for i in M for v in E[i]}
            for C,d in zip(cycles,dirs):
                for i,u,v in C:
                    rk[i,u],rk[i,v]=d,2-d
            R.append(rk)
    assert len(R)==12
    def reach(N,i):
        seen={i}
        while True:
            z=seen.union(*(N[e] for e in seen))
            if z==seen: return z
            seen=z
    def has_five(N,sofar):
        if len(sofar)==5:
            return sofar[0] in N[sofar[-1]] and len(set().union(*(E[i] for i in sofar)))==5 and all(sum(v in E[i] for i in sofar)<=2 for v in V)
        return any(has_five(N,sofar+[j]) for j in N[sofar[-1]] if j not in sofar)
    stable=[0]*4
    for rk in R:
        for c,F in enumerate(supports):
            N = {i:{j for j in F for v in E[i] if v in E[j] and rk[i,v]>rk[j,v]} for i in F}
            assert all(reach(N,i)==set(F) for i in F)
            assert any(has_five(N,[i]) for i in F)
            stable[c]+=any(all(i in m or not N[i].isdisjoint(m) for i in F) for m in allmatch[c])
    print('G10: 48/48 strongly connected and containing a cyclic five-cycle. Stable matching available by color (out of 12):',stable)
    assert stable==[12,9,12,12]
    M = tuple(raw.index(e) for e in ('03','16','27','58','49'))
    assert set(M)<=set(supports[0])
    assert any(all(rk[i,v]==1 for i in M for v in E[i]) for rk in R)
    print("G10: ordinary middle row supported on color 1:", [raw[i] for i in M])


def check44():
    # Edges and matching indices from round1_scouting.py. No SAT dependency.
    E = [(2,3),(2,11),(2,27),(3,15),(3,23),(7,8),(7,9),(7,19),(8,14),(8,28),(9,12),(9,29),
         (10,11),(10,12),(10,13),(11,32),(12,33),(13,14),(13,15),(14,36),(15,37),(19,20),
         (19,40),(20,21),(20,26),(21,24),(21,41),(22,23),(22,25),(22,44),(23,24),(24,45),
         (25,26),(25,48),(26,27),(27,49)]
    for a in range(28,52,4):
        E.extend([(a,a+2),(a,a+3),(a+1,a+2),(a+1,a+3),(a+2,a+3)])
    oc = '012212101020210002100210121201012101122101221012210022010220102201'
    omitted = '444444444342444314421434442443414241111112222233333111112222233333'
    lo = [2,0,1,1,2,1,2,0,2,0,1,2,1,2,0,0,2,1,0,2,0,1,0,2,0,1,2,1,2,0,2,2,1,2,0,0,
          0,1,1,2,0,0,1,1,2,0,2,1,1,0,2,0,1,1,2,0,0,1,1,2,0,2,1,1,0,2]
    assert len(oc)==len(E)==len(omitted)==len(lo)==66 and len(set().union(*E))==44
    rk = {(i,v):lo[i] if v==u else 2-lo[i] for i,(u,w) in enumerate(E) for v in (u,w)}
    for v in set().union(*E):
        assert {rk[i,v] for i,e in enumerate(E) if v in e}=={0,1,2}
        assert {oc[i] for i,e in enumerate(E) if v in e}==set('012')
    assert all((oc[i]=='2')==(lo[i]==1) for i in range(66))
    L = [{1,2,3,4}-{int(x)} for x in omitted]
    B = [{j for j,f in enumerate(E) for v in e if v in f and rk[j,v]<rk[i,v]} for i,e in enumerate(E)]
    for c in (1,2,3,4):
        S = {i for i in range(66) if c in L[i]}
        assert any(len(set(E[i])|set(E[j])|set(E[h]))==3 and
                   ((i in B[j] and j in B[h] and h in B[i]) or (j in B[i] and h in B[j] and i in B[h]))
                   for i,j,h in combinations(S,3))
    single = [E[i] for i in S if not (S & B[i])]
    print('G44: cyclic triangle in each initial support. Singleton sinks for 4:',single)
    assert len(single)==6
    steps = [
        (1,[2,3,6,9,12,17,22,23,27,32,42,43,47,48,57,58,62,63]),
        (2,[0,5,13,15,18,21,29,30,34,37,38,46,49,52,53,61,64]),
        (None,[20]), (None,[35]),
        (3,[1,4,7,8,10,14,24,25,28,36,39,41,44,51,54,56,59]),
        (4,[11,16,19,26,31,33,40,45,50,55,60,65])]
    R = set(range(66))
    used = {}
    for c,ids in steps:
        M = set(ids)
        assert M<=R and len(set().union(*(E[i] for i in M)))==2*len(M)
        if c is None:
            i, = M
            assert all(set(E[i]).isdisjoint(E[j]) for j in R-M)
            used[i] = min(L[i])
        else:
            S = {i for i in R if c in L[i]}
            assert M<=S and all(B[i]&M for i in S-M)
            for i in M:
                used[i] = c
            for i in R-M:
                L[i].discard(c)
        R -= M
        assert all(len(B[i]&R)<len(L[i]) for i in R)
    assert not R and all(used[i]!=used[j] for i,j in combinations(used,2) if set(E[i])&set(E[j]))
    print('G44 verified:',[len(ids) for c,ids in steps])


if __name__ == '__main__':
    check10()
    check44()
    check24()
