"""Finite self-checks for LECC_ALPOGE.md, Python 3.11+, standard library.
These checks do not build a hypothetical bad list or prove the asymptotics.
"""
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb


def check_gates():
    # Enumerate all colorings on one square. No parity test in the generator.
    ok = set()
    for cycle in product(range(3), repeat=4):
        if all(cycle[i-1] != cycle[i] for i in range(4)):
            ok.add(tuple(3-cycle[i-1]-cycle[i] for i in range(4)))
    outputs = set()
    for a, b, c, d in product(range(2), repeat=4):
        for x, y in product(range(3), repeat=2):
            if (a,b,x,y) in ok and (x,c,y,d) in ok:
                outputs.add((a,b,c,d))
        if (a,b,c,d) in outputs:
            x, y = (c,c) if a == b else (b,a)
            assert (a,b,x,y) in ok and (x,c,y,d) in ok
    assert outputs == {p for p in product(range(2), repeat=4) if sum(p)%2 == 0}
    candidates = [(0,1),(1,2),(2,0)]
    states = {bits for bits in product((0,1),repeat=3)
              if len({p[i] for p,i in zip(candidates,bits)}) == 3}
    assert states == {(0,0,0),(1,1,1)}
    for k in range(3,10):
        # At a change of palette the outgoing value is restricted at its far end.
        P = set(range(k))
        Q = {0,1} | set(range(k,2*k-2))
        allowed = {(a,b) for a in P for b in Q
                   if a != b and a not in P-{0,1} and b not in P-{0,1} and b not in Q-{0,1}}
        assert allowed == {(0,1),(1,0)}
        for bits in product((0,1),repeat=3):
            signals = [i+k if b else i for i,b in enumerate(bits)]
            middle = P - set(range(3,k)) - set(signals)
            assert middle == {i for i,b in enumerate(bits) if b}
        # A pinned leaf forces d. Without pinning all input colors are possible.
        for d in P:
            Q = (P-{d})|{k}
            states = {(p,u) for p in P for u in Q if p not in Q-{u}}
            assert {p for p,u in states if u==k} == {d}
            assert {p for p,u in states} == P
    for B in range(1,9):
        for w in product((0,1),repeat=B):
            ans = False
            for y in product((0,1),repeat=B-1):
                y = (1,)+y+(0,)
                if all(not y[i] or w[i] or y[i+1] for i in range(B)):
                    ans = True
                    break
            assert ans == any(w)
    print('PASS gates: 16 binary boundaries, 8 accepted; splitter, bridge, pin, OR')


def check_lift():
    # Enumerate all ordered boundary rows using multiset complement feasibility
    # for each of the four bundles. Do not assume port-pair equality.
    for k in range(3,6):
        P = range(k)
        def wk(z):
            return tuple(sorted(z))
        ix = {}
        for p,a,b,c,q in product(P,repeat=5):
            t = (p,a,b,c,q)
            if all(t[i]!=t[i+1] for i in range(4)):
                sig = tuple(wk(t[i:i+2]) for i in range(4))
                ix.setdefault(sig, set()).add((p,q))
        allowed = set()
        for sig, pairs in ix.items():
            other = (sig[1],sig[3],sig[0],sig[2])
            for p,q in pairs:
                for u,v in ix.get(other,()):
                    allowed.add((p,q,u,v))
        assert allowed == {(p,p,u,u) for p,u in product(P,repeat=2)}
    for k in range(3,10):
        P = set(range(k))
        for T in map(set,combinations(P,3)):
            for h in P:
                rows = []
                for p in T:
                    z = h if p != h else min(T-{p})
                    upper = (p,z,p,z,p)
                    lower = upper if p==h else (h,p,h,p,h)
                    bundle = sorted(P-T-{h})+sorted(T-{p,z})
                    assert len(bundle) == k-2
                    for i,j in enumerate((2,0,3,1)):
                        assert set(upper[i:i+2]).union(bundle) == P
                        assert set(lower[j:j+2]).union(bundle) == P
                    rows.append(upper+lower+tuple(bundle))
                for col in zip(*rows):
                    assert len(set(col))==1 or set(col)<=T
    print('PASS lift: 8-vertex boundary sets k=3..5, fixed positions k=3..9')


def chi(u,x):
    return 1-2*((u&x).bit_count()%2)


def masks(n,t):
    for d in range(t+1):
        for S in combinations(range(n),d):
            yield sum(1<<i for i in S)


def gram_check():
    # A deliberately inconsistent system with no short dependency:
    # use the incident edges of the 10-vertex Petersen graph as rows.
    E = [(i,(i+1)%5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
    E += [(i,i+5) for i in range(5)]
    n = len(E)
    A = [sum(1<<i for i,e in enumerate(E) if v in e) for v in range(10)]
    # For H=4 use witnesses of length <=2 here. Verify exact closure directly,
    # instead of using the sufficient (conservative) asymptotic threshold.
    def boundary(I):
        S = 0
        for i,a in enumerate(A):
            if I>>i&1:
                S ^= a
        return S
    assert [I for I in range(1024) if boundary(I)==0] == [0,1023]
    # Check if the witness cutoff is closed; in this graph low cuts include
    # the singletons and adjacent pairs, and their complements.
    for I in range(1024):
        if boundary(I).bit_count()<=4:
            assert min(I.bit_count(),10-I.bit_count())<=2
    M = {boundary(I):(-1 if I&1 else 1) for I in masks(10,2)}
    small = list(masks(n,2))
    groups = []
    unseen = set(small)
    while unseen:
        a = min(unseen)
        g = {b:M[a^b] for b in small if a^b in M}
        assert set(g)<=unseen
        groups.append(g)
        unseen -= set(g)
    for a,b in product(small, repeat=2):
        assert sum(g.get(a,0)*g.get(b,0) for g in groups)==M.get(a^b,0)
    count = 0
    # On all sets of at most four variables, check nonnegativity, total
    # mass, one-variable marginalizations and the equations present.
    dist = {}
    for U in masks(n,4):
        vals = [0]
        for i in range(n):
            if U>>i&1:
                vals += [w|(1<<i) for w in vals]
        mass = {x:sum(M.get(s,0)*chi(s,x) for s in vals) for x in vals}
        assert min(mass.values())>=0 and sum(mass.values())==len(vals)
        for x,w in mass.items():
            if w:
                assert all(chi(a,x)==(-1 if i==0 else 1)
                           for i,a in enumerate(A) if a&U==a)
        for i in range(n):
            if U>>i&1:
                bit = 1<<i
                for x,w in dist[U^bit].items():
                    assert mass[x]+mass[x|bit]==2*w
        dist[U] = mass
        count += 1
    print('PASS character sums:',count,'local laws;',len(small),'x',len(small),
          'Gram entries;',len(groups),'signed blocks')


def solve_counts():
    for B in range(1,17):
        r = 2**(3*B+4)
        # log(2) < 1, log(3) < 2, log(4) < 2, e < 3
        assert (r-1)//(2**B) > 3*B+2+3*B+4+2
    # Exact Walsh change of basis for each 3-bit truth table
    for m in range(256):
        f = [(m>>x)&1 for x in range(8)]
        g = [Fraction(sum(f[x]*chi(x,s) for x in range(8)),8) for s in range(8)]
        assert sum(x*x for x in g) == Fraction(sum(f),8)
        assert all(sum(g[s]*chi(x,s) for s in range(8))==f[x] for x in range(8))
    print('PASS all 256 functions of 3 bits: inversion and Parseval; r bounds B=1..16')


if __name__ == '__main__':
    check_gates()
    check_lift()
    gram_check()
    solve_counts()
