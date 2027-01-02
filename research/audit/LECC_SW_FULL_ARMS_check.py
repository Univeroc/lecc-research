"""Finite interface proof for LECC_SW_FULL_ARMS. Python 3.10+, no solver."""
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import defaultdict, Counter
from functools import cache

I = (1, 2)       # two selected root colours in their correct classes
def state(t, pair=(0,1)):
    return tuple(1 if z==t[0] else 2 if z in t[1:] else 0 for z in pair)

def triples(n):
    return [(x,y,z) for x in range(n) for y,z in combinations(range(n),2)
            if x!=y and x!=z]

def directed(t,u):
    return (int(t[0]==u[0]), int(t[0] in u[1:]), int(u[0] in t[1:]),
            len(set(t[1:]) & set(u[1:])))

def table():
    # At most 6 boundary symbols plus two names. Both directions allowed.
    rel = defaultdict(set)
    for t,u in product(triples(8),repeat=2):
        k = min(directed(t,u), directed(u,t))
        rel[k].add((state(t),state(u)))
    # Pair-to-pair prefix with one common symbol (fixed or crossed) or none.
    ds = {k:defaultdict(set) for k in 'FCX'}
    for t in triples(7):
        for i,j in permutations(range(7),2):
            f = (i==0)+(j==1)
            c = (i==1)+(j==0)
            if f+c == 0: ds['X'][state(t,(i,j))].add(state(t))
            if f+c == 1:
                ds['F' if f else 'C'][state(t,(i,j))].add(state(t))
    return dict(rel), ds

R, det = table()
S = sorted({i for T in R.values() for i,j in T})
assert len(S)==8 and len(R)==10
assert all((j,i) in T for T in R.values() for i,j in T)

@cache
def image(starts, keys):
    # Use every listed interior piece exactly once, in any order.
    if not keys:
        return starts
    out = set()
    for k in set(keys):
        rem = list(keys)
        rem.remove(k)
        prev = image(starts,tuple(rem))
        out.update(j for i,j in R[k] if i in prev)
    return frozenset(out)

@cache
def start(s,d):
    return frozenset([s]) if d is None else frozenset(det[d][s])

@cache
def moves(keys):
    # k-th bit in a returned mask means piece k was retained.
    return tuple((m,tuple(x for j,x in enumerate(keys) if m>>j&1))
                 for m in range(1<<len(keys)))

def test(q, d):
    # bits 0 and 1 are the two caps. Next come q-1 interior pieces.
    # Last bit, if present, is the nonidentity deterministic piece.
    n = q+1+(d is not None)
    total = (1<<n)-1
    hist = Counter()
    examples = {}
    for keys in combinations_with_replacement(sorted(R),q-1):
        for a,b in product(S,repeat=2):
            if b not in image(start(a,d),keys):
                continue
            hist['chains']+=1
            covered = 0
            for m,part in moves(keys):
                for caps in range(4):
                    bits = m*4 + caps
                    if bits==0: # no isolated single deterministic piece
                        continue
                    l,r = (a if caps&1 else I),(b if caps&2 else I)
                    for side in ((0,1,2) if d else (0,)):
                        take = bits | ((1<<(n-1)) if side else 0)
                        if take==total:
                            continue
                        left = start(l,d if side==1 else None)
                        right = start(r,d if side==2 else None)
                        if image(left,part) & right:
                            covered |= take
                    if covered==total:break
                if covered==total:break
            # Every possible location of the ordinary-different piece
            # needs some (possibly different) proper subcollection.
            for j in range(n):
                if not (covered>>j&1):
                    kind = 'cap' if j<2 else 'interior' if j<q+1 else 'det'
                    hist[kind]+=1
                    examples[kind]=(a,b,keys,j)
    print('q =',q,'det =',d,'counts =',dict(hist))
    if q+(d is not None)>=4:
        assert not examples, examples
    return examples


def alternate():
    """Rebuild the tables by global renaming of representatives.
    Use ordered subwords and explicit bit masks, without image() or moves().
    """
    tip = (0,1,2)
    witnesses={}
    for u in triples(6):
        k=min(directed(tip,u), directed(u,tip))
        witnesses[k]=u
    rel={}
    for k,u in witnesses.items():
        sym=set()
        for i,j in permutations(range(8),2):
            s,t=state(tip,(i,j)),state(u,(i,j))
            sym.update(((s,t),(t,s)))
        rel[k]=sym
    assert R==rel
    ds={None:{s:{s} for s in S}}
    for d in ('F','C','X'):
        a=defaultdict(set)
        for i,j,h,m in permutations(range(7),4):
            b=state(tip,(i,j))
            for pair in {'F':((i,h),(h,j)),'C':((j,h),(h,i)),'X':((h,m),)}[d]:
                a[b].add(state(tip,pair))
        ds[d]=dict(a)
        assert ds[d]==det[d]
    for q,d,expected in [(4,None,12316),(3,'F',3331),(3,'C',3331),(3,'X',3358)]:
        n=q+1+(d is not None)
        full=(1<<n)-1
        checks=0
        for keys in combinations_with_replacement(sorted(rel),q-1):
            reach={}
            for size in range(q):
                for perm in permutations(range(q-1),size):
                    m=sum(4<<j for j in perm)
                    z={(x,x) for x in S}
                    for j in perm:
                        z={(x,v) for x,y in z for u,v in rel[keys[j]] if y==u}
                    reach.setdefault(m,set()).update(z)
            for a,b in product(S,repeat=2):
                if not any((x,b) in reach[4*((1<<(q-1))-1)] for x in ds[d][a]):
                    continue
                checks+=1
                covered=set()
                for code in range(1,full):
                    rem=code & ((1<<(q+1))-1)
                    if not rem:continue
                    h=a if rem&1 else I
                    k=b if rem&2 else I
                    for x,y in reach[rem & ~3]:
                        if code!=rem:
                            ok=(x in ds[d][h] and k==y) or (y in ds[d][k] and x==h)
                        else:
                            ok=(x==h and k==y)
                        if ok:
                            covered.update(i for i in range(n) if code>>i&1)
                            break
                assert len(covered)==n
        assert checks==expected
        print('alternate',q,d,checks,'OK')

def bundle_check():
    # Left piece has corner (a,b;x,y), right one (x,y;c,b).
    # Two new vertices connected by two parallel edges.
    from itertools import permutations as pairs
    P={0,1,2}
    def bundle(i,j):
        return any(f not in (i,j) and g not in (i,j) for f,g in pairs(P,2))
    assert all(not bundle(i,j) for i,j in [(0,2),(0,1),(1,2)])
    assert {(i,j) for i in P for j in P if bundle(i,j)}=={(i,i) for i in P}

if __name__ == '__main__':
    bundle_check()
    print('states =',len(S),'interior types =',len(R))
    print('deterministic at open end:',{k:sorted(v[I]) for k,v in det.items()})
    for q,d in [(4,None),(3,'F'),(3,'C'),(3,'X'),(3,None),(2,'F'),(2,'C'),(2,'X')]:
        test(q,d)
    alternate()

