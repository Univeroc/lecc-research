"""Self-checks for LECC_TWO_COLOUR_COMPACTNESS.md. Standard library, Python 3.10+."""
from itertools import combinations, permutations, product
from functools import lru_cache

@lru_cache(None)
def tokens(L, a=0, b=1):
    L = set(L)
    P = {a,b}
    M = (L-{b})|{a} if b in L and a not in L else L
    return frozenset({(c,c) for c in L-P} | set(product(L&P, M&P)))

def compatible(x, y):
    return x[0] != y[0] and x[1] != y[1]

def alt(S, x):
    return frozenset(z for z in S if compatible(z,x))

def large(S, X):
    return any(alt(S,x) <= X for x in S)

def bundles(S, x, r):
    if r == 1:
        return [(x,)]
    return [(u,v) for u,v in combinations(alt(S,x),2) if compatible(u,v)]

def cross(S, T, x, y, r, s):
    return any(all(compatible(u,v) for u in U for v in V)
               for U in bundles(S,x,r) for V in bundles(T,y,s))

def local():
    # At most six external colours in two lists, plus the compressed pair.
    lists = list(combinations(range(8),3))
    matrices = rows = switch = 0
    for A in lists:
        S = tokens(A)
        for x in S:
            assert bundles(S,x,2)
            assert all(alt(S,x)&alt(S,y) for y in S)
        for B in lists:
            T = tokens(B)
            for r,s in [(1,1),(2,1),(1,2)]:
                D = {x:frozenset(y for y in T if cross(S,T,x,y,r,s)) for x in S}
                matrices += 1
                assert frozenset.union(*D.values()) == T
                for x in S:
                    m = frozenset.union(*(D[z] for z in alt(S,x)))
                    rows += 1
                    assert D[x] and large(T,m)
                    if r == s == 1:
                        switch += 1
                        assert large(T,D[x]) and m == T
                if r == 1 and s == 2 and set(A)-{0,1} != set(B)-{0,1}:
                    assert any(v == T for v in D.values())
    print("local matrices, rows, 1+1 rows:",matrices,rows,switch)

# Separately enumerate paired bijections of all three ordinary rows.
@lru_cache(None)
def frames(m,a,b):
    L = set(range(1,5)) - {m}
    M = (L-{b})|{a} if b in L and a not in L else L
    def same(c,d):
        return c == d or (c in {a,b} and d in {a,b})
    return tuple(tuple(zip(X,Y)) for X in permutations(L) for Y in permutations(M)
                 if all(same(x,y) for x,y in zip(X,Y)))

@lru_cache(None)
def table(i,j,d,a,b):
    F,G = frames(i,a,b),frames(j,a,b)
    p,q = ((0,), (1,2)) if d else ((1,2), (0,))
    return {x[0]:frozenset(y[0] for y in G
                if all(x[u][t] != y[v][t] for u in p for v in q for t in (0,1)))
            for x in F}

def strip(m, arrows, a, b):
    out = {f[0]:{f[0]} for f in frames(m[0],a,b)}
    for i,j,d in zip(m,m[1:],arrows):
        M = table(i,j,d,a,b)
        out = {x:frozenset.union(*(M[z] for z in X)) for x,X in out.items()}
    return out, {f[0] for f in frames(m[-1],a,b)}

def universal(m,arrows):
    for a,b in combinations(range(1,5),2):
        D,T=strip(m,arrows,a,b)
        if any(X != T for X in D.values()):
            return False
    return True

def strip_tests():
    m = (1,2,3,1,4,2)
    arrows = (0,0,1,0,1)
    total = 0
    for a,b in permutations(range(1,5),2):
        D,T = strip(m,arrows,a,b)
        assert all(X == T for X in D.values())
        total += len(D)*len(T)
    assert total==188
    print("strip: 12 ordered compressions, endpoint pairs",total)
    # No adjacent equal lists and no ABA, modulo normalizing the first three colours.
    for n in range(2,7):
        cases = good = 0
        for suffix in product(range(1,5),repeat=max(0,n-3)):
            ls = (1,2,3)[:n] + suffix
            if any(x==y for d in (1,2) for x,y in zip(ls,ls[d:])):
                continue
            for ds in product((0,1),repeat=n-1):
                cases += 1
                good += universal(ls,ds)
        print("blocks, cases, universal:",n,cases,good)
        assert good == (4 if n == 6 else 0)

def factor_test():
    groups = [range(i,i+3) for i in range(0,12,3)]
    forbidden = [(x,y) for p,q in [((0,1),(3,4)),((2,5),(8,11)),((6,7),(9,10))]
                 for x,y in product(p,q)]
    def count(z):
        return all(any(z[i] for i in g) for g in groups) and all(
            not(z[x] and z[y]) for x,y in forbidden)
    n = sum(count(z) for z in product((0,1),repeat=12))
    assert n == 0
    print("fixed grouping: solutions out of 4096:",n)
    E = []
    for i in range(4):
        p,q=6*i,24+i
        E.extend([(p+1,p+2),(p+3,p+4),(p+5,q),(q,p)])
    E.extend([(0,7),(1,9),(2,6),(3,8),(4,16),(5,22),(10,17),(11,23),
              (12,19),(13,21),(14,18),(15,20)])
    E.extend((2*i,2*i+1) for i in range(12))
    E.extend([(24,25),(26,27)])
    m="333333333333333312121212121244433444333312"
    old="411222211121222133333333333312241122441133"
    new="311222211121222144434343434312231122331133"
    assert len(E)==len(m)==len(old)==len(new)==42
    adj=[(i,j) for i,j in combinations(range(42),2) if set(E[i])&set(E[j])]
    for miss,col,J in [(m,old,68),(m.replace('3','4'),new,56)]:
        assert all(c in '1234' and c!=f for c,f in zip(col,miss))
        assert all(col[i]!=col[j] for i,j in adj)
        assert sum(miss[i]!=miss[j] for i,j in adj)==J
    assert all(x==y or {x,y}=={'3','4'} for x,y in zip(old,new))
    print("28-vertex graph with altered grouping: paired lift 68 -> 56 checked")

def orbit_test():
    # Distinguished cycle can be cut at any one transition. Check the invariant
    # subsets of the partial bijection with that one arrow removed.
    n=0
    for k in range(2,8):
        for perm in permutations(range(k)):
            unseen=set(range(k))
            lengths=[]
            while unseen:
                v=min(unseen)
                c=[]
                while v in unseen:
                    c.append(v)
                    unseen.remove(v)
                    v=perm[v]
                lengths.append(c)
            cut=max(lengths,key=len)[0]
            sizes=set()
            for mask in range(1<<k):
                if all(i==cut or not(mask>>i&1) or mask>>perm[i]&1 for i in range(k)):
                    sizes.add(mask.bit_count())
            assert len(sizes)==k+1
            n+=1
    print("partial permutation tests:",n)


def frame_try(E,miss,rows,a,b):
    miss=list(map(int,miss))
    assert len(E)==len(miss)==len(rows)
    A=[(i,j) for i,j in combinations(range(len(E)),2) if set(E[i])&set(E[j])]
    assert all(rows[i]!=rows[j] for i,j in A) and set(rows)<=set(range(3))
    comp=list(range(len(E)))
    for i,j in A:
        if miss[i]==miss[j]:
            p,q=comp[i],comp[j]
            comp=[p if z==q else z for z in comp]
    blocks=sorted(set(comp))
    border={v for i,j in A if miss[i]!=miss[j] for v in set(E[i])&set(E[j])}
    rank=sum(len({comp[i] for i,e in enumerate(E) if v in e})-1 for v in border)-len(blocks)+1
    D={z:frames(miss[z],a,b) for z in blocks}
    assigned={}
    B={z:[] for z in blocks}
    for i,j in A:
        if comp[i]!=comp[j]:
            B[comp[i]].append((rows[i],comp[j],rows[j]))
            B[comp[j]].append((rows[j],comp[i],rows[i]))
    def ok(z,p):
        return all(q not in assigned or all(p[u][t]!=assigned[q][v][t] for t in (0,1))
                   for u,q,v in B[z])
    def solve():
        if len(assigned)==len(blocks):
            return [assigned[comp[i]][rows[i]] for i in range(len(E))]
        _,z,F=min((len(F),z,F) for z in blocks if z not in assigned
                  for F in [[p for p in D[z] if ok(z,p)]])
        for f in F:
            assigned[z]=f
            r=solve()
            if r: return r
            del assigned[z]
        return None
    z=solve()
    if z:
        assert all(all(z[i][t]!=z[j][t] for t in (0,1)) for i,j in A)
        assert all(c!=m and d!=(b if m==a else m) and (c==d or {c,d}=={a,b})
                   for (c,d),m in zip(z,miss))
    return len(blocks),rank, None if not z else tuple(''.join(str(x[t]) for x in z) for t in (0,1))

def old_examples():
    E=[(0,1),(1,2),(2,3),(3,4),(4,0),(5,6),(6,7),(7,8),(8,9),(9,5),
       (0,5),(1,6),(2,7),(3,8),(4,9)]
    m="334132222122241"
    r=[int(x)-1 for x in "121231212323331"]
    for a,b in combinations(range(1,5),2):
        result=frame_try(E,m,r,a,b)
        assert result[2] is not None
        print("prism",a,b,result)
    E=[]
    for i in range(4):
        p,q=6*i,24+i
        E.extend([(p+1,p+2),(p+3,p+4),(p+5,q),(q,p)])
    E.extend([(0,7),(1,9),(2,6),(3,8),(4,16),(5,22),(10,17),(11,23),
              (12,19),(13,21),(14,18),(15,20)])
    E.extend((2*i,2*i+1) for i in range(12))
    E.extend([(24,25),(26,27)])
    m="333333333333333312121212121244433444333312"
    cycle=[0,24,5,22,21,13,14,18,27,23,11,25,6,2,1,9,10,17,26,12,19,20,15,16,4,3,8,7,0]
    d={frozenset(e):i%2 for i,e in enumerate(zip(cycle,cycle[1:]))}
    r=[d.get(frozenset(e),2) for e in E]
    for a,b in combinations(range(1,5),2):
        result=frame_try(E,m,r,a,b)
        assert result[2] is not None
        print("28 vertices",a,b,result)


def obstruction():
    E,rows,m = [],[],[]
    for t in range(3):
        for i in range(3):
            E.extend([(3*t+i,3*((t+1)%3)+(i+1)%3),(3*t+i,9+t)])
            rows.extend([(i+1)%3,(i+2)%3])
            m.extend([t+1,t+1])
    A=[(i,j) for i,j in combinations(range(18),2) if set(E[i])&set(E[j])]
    assert len(A)==36 and all(rows[i]!=rows[j] for i,j in A)
    old = '234224433431141241'
    new = '134114433431242142'
    for w,z,J in [(m,old,18),([2 if h==1 else h for h in m],new,12)]:
        assert len(z)==18 and all(int(c) in {1,2,3,4}-{f} for c,f in zip(z,w))
        assert all(z[i]!=z[j] for i,j in A)
        assert sum(w[i]!=w[j] for i,j in A)==J
    assert all(x==y or {x,y}=={'1','2'} for x,y in zip(old,new))
    # Generate every ordinary witness by brute-force backtracking.
    def ordinary(p):
        if len(p)==18:
            yield p
            return
        for c in range(3):
            if all(p[i]!=c for i,j in A if j==len(p)):
                yield from ordinary(p+[c])
    n=0
    for r in ordinary([]):
        n += 1
        for t in range(3):
            assert {r[6*t+2*i] for i in range(3)}=={0,1,2}
        M=[list(permutations({1,2,3,4}-{i})) for i in [1,2,3]]
        for f in product(*M):
            z=[f[h-1][j] for h,j in zip(m,r)]
            assert any(z[i]==z[j] for i,j in A)
    assert n==12
    print("12 vertices: ordinary witnesses, attempted row maps, J:",n,n*216,"18 -> 12")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    local()
    strip_tests()
    factor_test()
    orbit_test()
    old_examples()
    obstruction()
