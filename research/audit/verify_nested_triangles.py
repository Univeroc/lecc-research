"""Exact finite lemmas for LECC_NESTED_TRIANGLES.md. Python 3.10+, no dependencies."""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")
K = range(3)
PER = list(permutations(K))
GRID = list(product(K, repeat=3))
def read(s):
    return tuple(tuple(map(int, w)) for w in s.split())

A = read("010 021 101 112 200")
B = read("012 020 022 102 121 122 200")
M = [read(line) for line in """
000 001 010 012 100 210
000 001 012 110 121 200
000 001 010 012 100 221
000 001 010 101 112 200
000 001 010 100 111 122
000 001 112 120 211
000 001 010 022 111
000 001 002 010 121
000 001 110 120 212
000 001 002 010 021
000 001 012 020 110
000 001 002 010 111
000 001 012 020 111
""".strip().splitlines()]

def word_mask(T):
    return sum(1 << (9*x+3*y+z) for x,y,z in T)

def downset():
    # Every subpattern after arbitrary reordering of ports and each port's list.
    result = set()
    for t in M:
        for i,j,k in PER:
            for a,b,c in product(PER,repeat=3):
                m = word_mask((a[w[i]], b[w[j]], c[w[k]]) for w in t)
                if m in result:
                    continue
                s = m
                while s:
                    result.add(s)
                    s = (s-1) & m
    result.add(0)
    return result

GOOD = downset()
def good(t):
    return word_mask(t) in GOOD

def check_templates():
    assert good(A)
    assert not good(B)
    for h in range(7):
        assert good(B[:h]+B[h+1:])
    for p in combinations(GRID,2):
        assert good(p)
    for t in M+[B]:
        assert len(set(t)) == len(t)
        for i,j,k in PER:
            assert any(len({w[j] for w in t if w[i]==x}) <= 1 for x in K)
    print("downset",len(GOOD),"templates",len(M),"+ B; all six orders OK")

# Three stars joined on their internal sides by three lines.
# Row r of a type records the multiplicity of name r on each opposite side.
def types(rem=(3,3,3), rows=(), cap=2):
    if not any(rem):
        yield rows
        return
    for m in product(*(range(min(k,cap)+1) for k in rem)):
        if any(m) and (not rows or rows[-1] <= m):
            yield from types(tuple(k-j for k,j in zip(rem,m)),rows+(m,),cap)

def forbidden(T):
    options = []
    for i in K:
        p,q = [j for j in K if j!=i]
        opts = []
        for a,row in enumerate(T):
            if row[i]==1:
                opts.append((a,(p,q)))
            if row[i]==2:
                opts.extend(((a,(p,)),(a,(q,))))
        assert len(opts)==3
        options.append(opts)
    # All colours outside T can be represented by one sentinel per port.
    all_words = set(product(*[list(range(len(T)))+[-1-i] for i in K]))
    for choice in product(*options):
        used=[[] for _ in K]
        for name,ends in choice:
            for i in ends:
                used[i].append(name)
        if all(len(set(a))==len(a) for a in used):
            all_words = {q for q in all_words if any(q[i] in used[i] for i in K)}
    return all_words

# An arm (D,V,E) admits all centre names for x outside D+E,
# V for x in E and V plus x for x in D. "*" denotes a direct edge.
def arms_ok(F,code):
    def decode(s):
        if s=="*":
            return None
        d,v,e = (set(map(int,w)) for w in s.split('/'))
        assert not d&v and not d&e and len(v)==len(e) and len(d)+len(v)<=3
        assert v or not e
        return d,v,e
    def avail(a,x):
        if a is None:
            return {x}  # the actual arm is a direct edge
        d,v,e = a
        if x in d|e:
            return v | ({x} & d)
        return {-11,-12,-13}  # at least three choices, never a Hall obstruction
    arms=[decode(s) for s in code.split()]
    assert len(arms)==3
    return all(not any(len(set(t))==3 for t in product(*(avail(a,x) for a,x in zip(arms,q)))) for q in F)

def simple(F,n):
    if not F:
        return True
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        pairs = [(w[i],w[j],w[k]) for w in F if w[j]!=w[k]]
        if not pairs:
            return True
        # Maximal common allowable pool for the inner list of a one-bundle arm.
        for U in combinations(range(n+1),3):
            if all(x in U for x,y,z in pairs):
                pool = set.intersection(*[(set(U)-{x})|{y,z} for x,y,z in pairs])
                pool = {x for x in pool if x>=0}
                if len(pool)>=3:
                    W = set(sorted(pool)[:3])
                    assert all(not any(y!=z and d not in {y,z} and
                                       len(set(U)-{d,x})>=2 for d in W)
                               for x,y,z in [(w[i],w[j],w[k]) for w in F])
                    return True
    return False

OTHER = {
    "001 010 101 110 111": "01// 0/1/2 1/0/3",
    "001 011 101 110 110": "/01/01 /01/02 /01/34",
    "001 011 110 211": "/03/01 3/0/0 3/0/2",
    "001 011 111 210": "0/3/1 03// /0/3",
    "001 121 211": "1/2/0 2/1/0 12//",
    "011 101 110 111": "3/0/0 3/0/1 3/0/2",
    "012 111 210": "/2/0 02// /0/2",
}
def stars():
    cnt = Counter()
    for t in types():
        cnt["labelled"]+=1
        if any(tuple(sorted(tuple(w[j] for j in p) for w in t))<t for p in PER):
            continue
        cnt["orbits"]+=1
        F = forbidden(t)
        key = ' '.join(''.join(map(str,w)) for w in t)
        if simple(F,len(t)):
            cnt["simple"]+=1
        elif key in OTHER:
            assert arms_ok(F,OTHER[key])
            cnt["three arms"]+=1
        elif key=="001 010 100 111 111":
            cnt["A"]+=1
            assert F == set(read("021 032 042 102 123 124 301 401"))
            for i,x,code in [
                (0,0,"/2/1 02// 2/0/1"),(0,1,"/2/0 2/1/0 12//"),
                (1,0,"01// /1/2 1/0/2"),(1,2,"1/2/0 /1/0 12//"),
                (2,1,"01// 0/1/2 /0/2"),(2,2,"0/2/1 02// /0/1")]:
                assert arms_ok({q for q in F if q[i]!=x},code)
            for a,b,c in product((3,4,5),repeat=3):
                L=[(0,1,a),(0,2,b),(1,2,c)]
                assert all(w in A for w in GRID if tuple(L[j][w[j]] for j in K) in F)
        elif key=="001 010 111 211":
            cnt["B"]+=1
            assert F == set(read("023 031 033 103 132 133 201 301"))
            for x,code in [(0,"/3/1 03// 3/0/1"),(1,"/3/0 3/1/0 13//")]:
                assert arms_ok({q for q in F if q[0]!=x},code)
            # If 0,1 occur at port 0, order the other ports by their
            # indicated slots, filling missing slots with arbitrary outsiders.
            for a in (2,3,4):
                for omit in range(64):
                    L=[(0,1,a), (0,2,3), (1,2,3)]
                    for j in (1,2):
                        L[j]=tuple(5+h if omit>>h&1 else x
                                   for h,x in enumerate(L[j],3*(j-1)))
                    t0={w for w in GRID if tuple(L[j][w[j]] for j in K) in F}
                    assert t0 <= set(B)
                    if not good(t0):
                        assert t0==set(B) and not omit and a!=4
                        assert set(L[0][:2])!=set(L[1][:2])
                        assert set(L[0][:2])!=set(L[2][:2])
        else:
            raise AssertionError((key,F))
    assert cnt == Counter({"labelled":417,"orbits":103,"simple":94,
                           "three arms":7,"A":1,"B":1})
    print("three stars",dict(cnt))

# A port has indices 0,1,2. For fixed outer index i use a nine-bit relation
# of possible (previous, next) indices. Bit 3*x+y corresponds to (x,y).
def bits(pairs):
    return sum(1<<(3*x+y) for x,y in pairs)

def oriented(t,p):
    i,j,k=p
    return tuple(511 ^ bits((w[j],w[k]) for w in t if w[i]==x) for x in K)

def bases(t):
    return {tuple(sorted(oriented(t,p))) for p in PER}

def rename(t,p,q):
    return tuple(sorted(bits((p[x],q[y]) for x,y in product(K,repeat=2)
                             if a>>(3*x+y)&1) for a in t))

def variants(t):
    return {rename(a,p,q) for a in bases(t) for p,q in product(PER,repeat=2)}

def star_shapes():
    # All possible simultaneous coincidences among three ordinary lists.
    all_shapes = set()
    for t in types(cap=1):
        L = [tuple(i for i,row in enumerate(t) if row[j]) for j in K]
        all_shapes.add(tuple(w for w in GRID if len({L[j][w[j]] for j in K})<3))
    # Representatives: identical lists; 012, 013, 023.
    reps = []
    for L in [("012","012","012"),("012","013","023")]:
        reps.append(tuple(w for w in GRID if len({L[j][w[j]] for j in K})<3))
    ss = set().union(*(variants(t) for t in reps))
    for t in all_shapes:
        # Any excess forbidden triples are safe to impose.
        a = oriented(t,(0,1,2))
        assert any(all(x&y==y for x,y in zip(a,p)) for b in ss for p in permutations(b))
    print("ordinary star",len(all_shapes),"raw relations;",len(ss),"oriented representatives")
    return reps,ss

@lru_cache(None)
def multiply(a,b):
    return bits((x,z) for x,z in product(K,repeat=2)
                if any((a>>(3*x+y)&1) and (b>>(3*y+z)&1) for y in K))
@lru_cache(None)
def transpose(a):
    return bits((y,x) for x,y in product(K,repeat=2) if a>>(3*x+y)&1)
def cycle(a,b,c):
    return tuple((i,j,k) for i,j,k in GRID
                 if not (transpose(multiply(a[i],b[j])) & c[k]))

def one_sparse(ss):
    # Absorb all line permutations in the two other vertices. The remaining
    # choices at this vertex are the port order and the outer numbering.
    dist = Counter()
    paths = {tuple(transpose(multiply(x,y)) for x in b for y in c)
             for b,c in product(ss,repeat=2)}
    for a in set().union(*(bases(t) for t in M)):
        for w in paths:
            f = tuple((i,j,k) for i,j,k in GRID if not (a[i]&w[3*j+k]))
            assert good(f), (a,w,f)
            dist[len(f)]+=1
    print("one ordinary template",len(paths),"paths",dict(sorted(dist.items())))

def off_diagonal_fix(a,b,c,f):
    # Vertex X is B. A wire runs from the outgoing slot of vertex j to
    # the incoming slot of j+1. We have already selected diagonal pairs.
    # For initial indices 0 and 1 on X's incoming side, follow the
    # equal-tag star paths backwards and demand equal real colours.
    N=[a,b,c]
    assert sum(m.bit_count() for m in b)==sum(m.bit_count() for m in c)==6
    def improved(j,t):
        tmp=N.copy()
        tmp[j]=t
        return len(cycle(*tmp))<len(f)
    def wire(j,r):
        # Different true names on this matched pair imply an entire row
        # or an entire column is free in the real wire.
        for row in (False,True):
            R=bits((x,y) for x,y in product(K,repeat=2)
                   if x==y or (x if row else y)==r)
            assert improved(j,tuple(multiply(v,R) for v in N[j]))
    def back(j,r):
        # In the selected ordinary-star subrelation exactly one input slot
        # is absent for output r. Distinct actual colours there permit each
        # outer index that can coexist separately with the two slots.
        union=N[j][0]|N[j][1]|N[j][2]
        s, = [x for x in K if not (union>>(3*x+r)&1)]
        more=tuple(v | (1<<(3*s+r)) if
                   any(v>>(3*s+k)&1 for k in K) and any(v>>(3*k+r)&1 for k in K)
                   else v for v in N[j])
        assert improved(j,more)
        return s
    end=[]
    for r in (0,1):
        wire(2,r)
        s=back(2,r)
        wire(1,s)
        u=back(1,s)
        wire(0,u)
        end.append(u)
    assert set(end)=={0,1}
    # Thus survival forces the first two true names of X port 0 to be
    # the same set as on the other internal port. B excludes this.

def marked_template(ss):
    dist=Counter()
    for order in ((0,1,2),(1,0,2),(2,0,1)):
        a = oriented(B,order)
        for b,c in product(ss,repeat=2):
            f=cycle(a,b,c)
            if good(f):
                dist["covered"]+=1
                continue
            assert order[1]==0
            for h in range(len(f)):
                assert good(f[:h]+f[h+1:]), (order,b,c,f,h)
            off_diagonal_fix(a,b,c,f)
            dist["must shrink "+str(len(f))]+=1
    print("one marked template",dict(dist))

def multiple(st):
    # Fix both wire indices at the first vertex and the remaining wire at
    # the second vertex. Equivalently allow a free permutation of the
    # outgoing indices at vertex two and both at vertex three.
    ts=M+[B]
    X=sorted(set().union(*(bases(t) for t in ts)))
    Y=sorted({rename(t,PER[0],p) for t in X for p in PER})
    Z=sorted(set().union(*(variants(t) for t in ts)))
    print("multiple orientations",len(X),len(Y),len(Z))
    @lru_cache(None)
    def block(d,k):
        return sum(1<<n for n,c in enumerate(Z) if not d&c[k])
    def run(first,limit):
        dist=Counter()
        for a,b in product(first,Y):
            # Bit n in at[h] means at least h failed boundary words for Z[n].
            at=[(1<<len(Z))-1]+[0]*(limit+1)
            for x,y in product(a,b):
                d=transpose(multiply(x,y))
                for k in K:
                    m=block(d,k)
                    for h in range(limit+1,0,-1):
                        at[h] |= at[h-1]&m
            assert not at[limit+1],(a,b,limit)
            for h in range(limit+1):
                dist[h]+=at[h].bit_count()-at[h+1].bit_count()
        print("multiple limit",limit,dict(dist))
    run([oriented(t,PER[0]) for t in st],2)
    run(X,1)

def main():
    check_templates()
    stars()
    st,ss=star_shapes()
    one_sparse(ss)
    marked_template(ss)
    multiple(st)
    print("All finite assertions passed.")

if __name__ == "__main__":
    main()
