"""Kempe consistency with labelled ports and states modulo all colour permutations."""
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

def norm(w):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in w)

def bits(m):
    while m:
        a = m & -m
        yield a.bit_length() - 1
        m -= a

def matchings(pts):
    if not pts:
        yield ()
    else:
        for i in range(1, len(pts)):
            for rest in matchings(pts[1:i]+pts[i+1:]):
                yield ((pts[0],pts[i]),) + rest

class Pole:
    def __init__(self, n):
        self.n = n
        self.words = w = [s for s in product(range(3), repeat=n) if norm(s)==s
                          and all((s.count(i)-n)%2==0 for i in range(3))]
        self.ind = {s:i for i,s in enumerate(w)}
        self.sym = [tuple(1 << self.index(s[i] for i in p) for s in w)
                    for p in permutations(range(n))]
        self.req = [self.demands(s) for s in w]

    def index(self, w):
        return self.ind[norm(w)]

    def demands(self,s):
        out=set()
        for a,b in combinations(range(3),2):
            opts=set()
            for mat in matchings(tuple(i for i,c in enumerate(s) if c in (a,b))):
                m=0
                for sub in range(1<<len(mat)):
                    t=list(s)
                    for j in bits(sub):
                        for i in mat[j]:
                            t[i]=a+b-t[i]
                    m |= 1<<self.index(t)
                opts.add(m)
            if 1<<self.index(s) not in opts:
                out.add(tuple(sorted(opts)))
        return sorted(out)

    def minimal(self,i):
        # Every consistent superset must contain one of the next branches.
        done=set()
        sols=set()
        def visit(m):
            if m in done or any(x&m==x for x in sols): return
            done.add(m)
            opts=None
            for k in bits(m):
                for req in self.req[k]:
                    if any(x&m==x for x in req): continue
                    candidates={x|m for x in req}
                    if opts is None or len(candidates)<len(opts):
                        opts=candidates
            if opts is None:
                sols.difference_update([x for x in sols if x&m==m])
                sols.add(m)
                return
            for v in sorted(opts,key=lambda a:(a.bit_count(),a)):visit(v)
        visit(1<<i)
        return sols,len(done)

    @staticmethod
    def act(m,g):
        return sum(g[i] for i in bits(m))

    def canonical(self,m):
        return min(self.act(m,g) for g in self.sym)

    def shapes(self,verbose=False):
        types=set()
        for i,s in enumerate(self.words):
            if min(g[i] for g in self.sym) != 1<<i: continue
            sols,c=self.minimal(i)
            if verbose:print('anchor',''.join(map(str,s)),'nodes',c, 'minima',len(sols),sorted(Counter(m.bit_count() for m in sols).items()),flush=True)
            types.update(self.canonical(m) for m in sols)
        return sorted(types,key=lambda m:(m.bit_count(),m))

if __name__=='__main__':
    # For six ports use ports_audit.py or ports_min.py.
    for n in range(2,6):
        a=Pole(n)
        t=a.shapes(True)
        print(n,len(a.words),len(t),Counter(m.bit_count() for m in t))
