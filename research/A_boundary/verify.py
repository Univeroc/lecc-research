"""A: boundary inequality for a vertex or triangle with any number of digons on the ports.
Python 3.10+, standard library. Run with assertions enabled. See RESULT.md.
"""
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O")
I = range(3)
TRIPLES = tuple(product(I, repeat=3))



def minimal(values):
    result = []
    for x in sorted(set(values), key=lambda a: (a.bit_count(), a)):
        if not any(y & x == y for y in result):
            result.append(x)
    return tuple(result)


def profiles():
    # The seven Venn cell sizes. Keep ordered ports.
    for t in range(4):
        for a, b, c in product(range(4-t), repeat=3):
            sizes = [t, a, b, c, 3-t-a-b, 3-t-a-c, 3-t-b-c]
            if min(sizes) < 0:
                continue
            out = [[], [], []]
            n = 0
            for k, cell in zip(sizes, [(0,1,2),(0,1),(0,2),(1,2),(0,),(1,),(2,)]):
                for i in cell:
                    out[i].extend(range(n, n+k))
                n += k
            yield tuple(map(tuple, out))


def key(C):
    return (len(set.intersection(*map(set, C))),) + tuple(
        len(set(a) & set(b)) for a, b in combinations(C, 2))


CANON = {key(C): C for C in profiles()}
assert len(CANON) == len(list(profiles())) == 39


def order(C):
    """Map each position within each list to the corresponding canonical position."""
    D = CANON[key(C)]
    def signature(x, lists):
        return tuple(x in L for L in lists), x
    A = sorted(set().union(*C), key=lambda x: signature(x,C))
    B = sorted(set().union(*D), key=lambda x: signature(x,D))
    p = dict(zip(A,B,strict=True))
    assert all({p[v] for v in x} == set(y) for x,y in zip(C,D))
    return D, tuple(tuple(D[i].index(p[a]) for a in C[i]) for i in I)


def rainbow(C):
    return sum(1 << i for i,x in enumerate(product(*C)) if len(set(x)) == 3)


def triangles(C):
    # Merge any two non-co-listed colors if at least one is outside the cut palette.
    # One surviving outside color must meet all others in at most three lists.
    k = max(7, 1+max(map(max,C)))
    options = list(combinations(range(k),3))
    # For each internal edge opposite port i, and each color a, mask compatible tuples.
    ok = [[sum(1 << j for j,t in enumerate(product(*C))
               if a != t[(i+1)%3] and a != t[(i+2)%3]) for a in range(k)] for i in I]
    relations = set()
    for X,Y in product(options,repeat=2):
        # F[z] already includes the constraint on the third edge.
        F = [0]*k
        for x,y in product(X,Y):
            if x == y:
                continue
            m = ok[0][x] & ok[1][y]
            for z in range(k):
                if x != z != y:
                    F[z] |= m & ok[2][z]
        for Z in options:
            r = F[Z[0]] | F[Z[1]] | F[Z[2]]
            if C[0] == C[1] == C[2] and (X,Y,Z) != C:
                assert r.bit_count() >= 10
            relations.add(r)
    return minimal(relations)


@cache
def links(A,B):
    # Distinct parallel lists give the full 3x3 matrix, so only equal lists needed.
    # Restrict their common list to A union B, possibly decreasing the matrix.
    values = set()
    for P in combinations(sorted(set(A+B)),3):
        values.add(sum(1 << (3*i+j) for i,a in enumerate(A) for j,b in enumerate(B)
                       if a == b or a not in P or b not in P))
    return minimal(values)


@cache
def rules(C):
    # Enumerate all possible OLD lists B up to renaming outside the NEW cut.
    A,Y,Z = C
    n = 1+max(map(max,C))
    out = set()
    for k in range(4):
        for sub in combinations(range(n),3-k):
            B = sub + tuple(range(n,n+k))
            if B == A:
                # Identity is feasible, and any such link contains identity.
                continue
            D,(p,j,h) = order((B,Y,Z))
            for t in links(A,B):
                rows = tuple(sum(1 << p[b] for b in I if t >> (3*a+b) & 1) for a in I)
                out.add((D,j,h,rows))
    return out


@cache
def maps(j,h):
    return tuple(sum(1 << (3*b+c) for b,c in product(I,repeat=2)
                     if t >> (3*j[b]+h[c]) & 1) for t in range(512))


def extend_first(C, table):
    for D,j,h,(a,b,c) in rules(C):
        conv = maps(j,h)
        for r in table[D]:
            x,y,z = conv[r&511],conv[(r>>9)&511],conv[r>>18]
            # Boolean union, indexed by a 3-bit row of the link matrix.
            w = (0,x,y,x|y,z,x|z,y|z,x|y|z)
            yield w[a] | (w[b]<<9) | (w[c]<<18)


def unrotate(C, base):
    for i in I:
        D,p = order(C[i:]+C[:i])
        src = [9*p[0][t[i]]+3*p[1][t[(i+1)%3]]+p[2][t[(i+2)%3]] for t in TRIPLES]
        assert sorted(src) == list(range(27))
        for r in base[D]:
            yield sum(1<<j for j,s in enumerate(src) if r>>s & 1)


def step(table, add_triangle=False):
    base = {C:minimal(extend_first(C,table)) for C in table}
    return {C:minimal(table[C] + tuple(unrotate(C,base)) +
                      (triangles(C) if add_triangle else ())) for C in table}


def score(C):
    common = set.intersection(*map(set,C))
    return [1+(len(common.intersection(t)) if len(set(t))==3 else 0)
            for t in product(*C)]


def direct(edges, ports, lists, cut):
    """Small, independent checks by vertex conflicts, using actual color names."""
    result = set()
    for x in product(*lists):
        used = [set() for _ in range(max(max(e) for e in edges)+1)]
        for (u,v),a in zip(edges,x):
            if a in used[u] or a in used[v]:
                break
            used[u].add(a)
            used[v].add(a)
        else:
            for t in product(*cut):
                if any(a in used[v] for a,v in zip(t,ports)):
                    continue
                if any(ports[i]==ports[j] and t[i]==t[j] for i,j in combinations(I,2)):
                    continue
                result.add(t)
    return result


def examples():
    T = [(0,1),(1,2),(2,0)]
    H = [(0,1),(0,1),(1,2),(2,3),(2,4),(3,4)]
    def triples(s):
        return [tuple(map(int,a)) for a in s.split()]
    C = triples("123 123 123")
    for name,edges,ports,s in [
        ("A1",T,[0,1,2],"124 124 134"),
        ("H*",H,[0,3,4],"124 124 234 124 234 234"),
        ("H",H,[0,3,4],"124 124 234 236 136 136")]:
        R = direct(edges,ports,triples(s),C)
        rb = {t for t in R if len(set(t))==3}
        w = len(R)+3*len(rb)
        print(name,len(R),sorted(rb),"weight",w)
        assert 2*w>45
        if name == "H":
            assert rb == {(1,3,2),(2,1,3),(3,1,2)}
            p = {1:2,2:1,3:3}
            swap = lambda Z: {tuple(p[x] for x in t) for t in Z}
            assert not rb & swap(rb) and len(R & swap(R)) == 15

    assert len(direct(T,[0,1,2],C,C))==6


def main():
    examples()
    table = {C:(rainbow(C),) for C in CANON.values()}
    for n in (1,3,5,7,9):
        if n>1:
            prev = table
            table = step(table,n==3)
        print("vertices <=",n, "minimal relations across profiles",sum(map(len,table.values())),flush=True)
    assert prev == table
    print("fixed point: 7 = 9")
    gaps,overlaps = [],[]
    for C,rs in table.items():
        weights = score(C)
        if C[0]==C[1]==C[2]:
            assert all(m == rainbow(C) or m.bit_count()>=10 for m in rs)
        else:
            assert all(m.bit_count()>=10 for m in rs)
        gaps.append(min(2*sum(w for i,w in enumerate(weights) if r>>i&1)-sum(weights) for r in rs))
        overlaps.append(min((x&y).bit_count() for x in rs for y in rs))
    print("minimum twice-weight surplus",min(gaps))
    print("minimum intersection",min(overlaps))
    assert min(gaps)==1 and min(overlaps)==2


if __name__ == "__main__":
    main()


