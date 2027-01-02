"""Five obstructions in a loopless subcubic multigraph. CPython >= 3.10.
Default: regenerate all cases and verify the compressed RUP records, no solver.
--make: produce the records in a fresh directory with python-sat installed.
--part K: handle only the cases with exactly K blocks of size three.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse, gzip, json, time

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

I = range(5)
R = range(3)
bits = [tuple(i for i in I if m & (1<<i)) for m in range(32)]
order = [32*len(bits[m])+m for m in range(32)]
renames = [tuple(sum(1<<p[i] for i in bits[m]) for m in range(32))
           for p in permutations(I)]
labels = sorted((m for m in range(1,31) if len(bits[m])>=2),
                key=order.__getitem__, reverse=True)

def blocks(s):
    return [{x for x,m in enumerate(s) if m & (1<<i)} for i in I]

def samples(k):
    # The first k blocks have size 3. Preserve ALL memberships in the sample.
    target = [3]*k + [4]*(5-k)
    perms = [q for q in renames if all(target[bits[q[1<<i]][0]]==target[i] for i in I)]
    def grow(lo, pre, ct):
        singles = [1<<i for i in I for _ in range(target[i]-ct[i])]
        yield tuple(pre+singles)
        for j in range(lo,len(labels)):
            m = labels[j]
            if not any(ct[i]<target[i] for i in bits[m]):
                continue
            if any(i<k and ct[i]==3 for i in bits[m]):
                continue
            if len(bits[m])==4 and (m in pre or sum(len(bits[a])==4 for a in pre)>=2):
                continue
            counts = ct.copy()
            for i in bits[m]:
                counts[i] += 1
            if any(all(counts[i]>target[i] for i in bits[a]) for a in pre):
                continue
            new = pre+[m]
            key = [order[a] for a in new]
            if any(sorted([order[q[a]] for a in new],reverse=True)>key for q in perms):
                continue
            yield from grow(j,new,counts)
    yield from grow(0,[],[0]*5)

def possible(s,P):
    if any(len(p)>8 for p in P):
        return False
    if any(len(p)==3 and p<=q for i,p in enumerate(P) for j,q in enumerate(P) if i!=j):
        return False
    for x,m in enumerate(s):
        if len(bits[m])<3:
            continue
        rest = [P[i] for i in bits[31^m]]
        def ok(W):
            return (len(W)<=4 and all(len(W-P[i])<=2 for i in bits[m])
                    and not any(len(p)==3 and p<=W for p in P))
        if any(ok(p) for p in rest):
            continue
        if len(rest)<2:
            return False
        D,E = rest
        # If both blocks survive, they must be disjoint and completely
        # adjacent. Any surviving representative has <=2 external neighbours.
        if len(D|E)>8:
            return False
        common = D&E
        if not any(ok(common.union(w)) and len(D-common-set(w))<=2
                   and len(E-common-set(w))<=2
                   for j in range(5-len(common)) for w in combinations(D^E,j)):
            return False
    return True

class Formula:
    def __init__(self,s,P,full):
        self.s,self.P,self.full = s,P,full
        self.V = V = range(len(s))
        self.edges = list(combinations(V,2))
        a = self.adj = [[0]*len(s) for _ in V]
        for k,(x,y) in enumerate(self.edges,1):
            a[x][y] = a[y][x] = k
        self.nvars = len(self.edges)+3*len(s)
        C = self.C = []
        def cover(t,covered):
            if covered==31:
                C.append([a[x][y] for x,y in combinations(t,2)])
                return
            i = bits[31^covered][0]
            for z in sorted(P[i]):
                if any(s[x] & ~s[z] == 0 for x in t):
                    continue
                cover(t+[z],covered|s[z])
        cover([],0)
        for p in P:
            out = [x for x in V if x not in p]
            if len(p)==3:
                C.extend([-a[x][y] for y in sorted(p)] for x in out)
            triples = list(combinations(out,3))
            for x in sorted(p):
                C.extend([-a[x][y],-a[x][z],-a[x][w]] for y,z,w in triples)
        r = self.row
        C.append([r(0,0)])
        for x in V:
            C.append([r(x,i) for i in R])
            for i,j in combinations(R,2):
                C.append([-r(x,i),-r(x,j)])
        for x,y in self.edges:
            for i in R:
                C.append([-a[x][y],-r(x,i),-r(y,i)])
        for idx,p in enumerate(P):
            if len(p)==3:
                for x,y,z in permutations(sorted(p)):
                    for i in R:
                        C.append([-r(x,i),-r(y,i),r(z,i)])
                if any(j!=idx and len(q)==3 and p&q for j,q in enumerate(P)):
                    x,y,z = sorted(p)
                    for i in R:
                        C.append([-r(x,i),-r(y,i)])
    def row(self,x,i):
        return len(self.edges)+3*x+i+1
    def refine(self,model):
        # Positive variable numbers, only a device to propose valid clauses.
        # The checker regenerates each clause from scratch.
        V,P,a,r = self.V,self.P,self.adj,self.row
        assert all(type(v) is int and 1<=v<=self.nvars for v in model)
        m = set(model)
        nbr = [{y for y in V if a[x][y] in m} for x in V]
        row = []
        for x in V:
            i, = [i for i in R if r(x,i) in m]
            row.append(i)
        for x in V:
            if len(nbr[x])>4:
                yield [-a[x][z] for z in sorted(nbr[x])[:5]]
            for y,z,w in combinations(sorted(nbr[x]),3):
                if z not in nbr[y] and w not in nbr[y] and w not in nbr[z]:
                    yield [-a[x][y],-a[x][z],-a[x][w],a[y][z],a[y][w],a[z][w]]
        for x,y in self.edges:
            f = sorted(nbr[x]&nbr[y])
            if len(f)>=4:
                yield [-a[k][h] for k in (x,y) for h in f[:4]]
            if len(f)>=3 and y in nbr[x]:
                yield [-a[x][y]]+[-a[k][h] for k in (x,y) for h in f[:3]]
        for i,p in enumerate(P):
            out = {x:nbr[x]-p for x in p}
            if self.full==31:
                for x in sorted(p):
                    if not out[x]:
                        yield [a[x][y] for y in V if y not in p]
            if len(p)!=3 and not (self.full & (1<<i)):
                continue
            if len(p)==3:
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            yield [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                if len({row[x] for x in p})==1:
                    for j in R:
                        touches = [(x,y) for x in sorted(p) for y in sorted(out[x]) if row[y]==j]
                        if len(touches)>2:
                            yield ([-r(x,row[x]) for x in sorted(p)]+[-a[x][y] for x,y in touches[:3]]
                                   +[-r(y,j) for x,y in touches[:3]])
            if len(p)==4:
                # A complete 2+2 block omits row j. A rainbow triple
                # through x in this block cannot have an external j-neighbour
                # at x: the two alternating continuations would disagree.
                rr = {row[x] for x in p}
                if len(rr)==2 and all(sum(row[x]==h for x in p)==2 for h in rr):
                    j, = set(R)-rr
                    for t in P:
                        if len(t)!=3 or len({row[z] for z in t})!=3:
                            continue
                        for x in sorted(p&t):
                            for y in sorted(out[x]-t):
                                if row[y]==j:
                                    yield [-a[x][y],-r(y,j)]+[-r(z,row[z]) for z in sorted(p|t)]
                delayed = {}
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            delayed[x] = [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                for x,d in delayed.items():
                    q = p-{x}
                    if len({row[y] for y in q})==2:
                        yield d+[-r(y,row[y]) for y in sorted(q)]
                    for y,e in delayed.items():
                        if x<y and y not in nbr[x]:
                            yield d+e+[a[x][y]]
            if len(p)>=5:
                later = {}
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            later[x] = [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                for size in (len(p)-3,len(p)-2):
                    for t in combinations(later,size):
                        if any(y in nbr[x] for x,y in combinations(t,2)):
                            continue
                        d = [v for x in t for v in later[x]]+[a[x][y] for x,y in combinations(t,2)]
                        q = p-set(t)
                        if len(q)==2:
                            yield d
                        elif len({row[x] for x in q})==2:
                            yield d+[-r(x,row[x]) for x in sorted(q)]
            if len(p) in (4,5) and all(len(out[x])==2 for x in p):
                # If p=4, one external edge sees all four. If p=5, the
                # outer contact sizes are 4,3,3. Only forbid the certified
                # contacts. The degree bound forces all remaining contacts absent.
                h = sorted((len(nbr[y]&p) for y in V if y not in p),reverse=True)
                if (len(p)==4 and 4 in h) or (len(p)==5 and h[:3]==[4,3,3]):
                    yield [-a[x][y] for x in sorted(p) for y in sorted(out[x])]

def make_record(F):
    from pysat.solvers import Glucose4
    with Glucose4(bootstrap_with=F.C,with_proof=True) as solver:
        cuts = []
        while solver.solve():
            model = [v for v in solver.get_model() if v>0]
            extra = list(F.refine(model))
            if not extra:
                return None
            cuts.append(model)
            solver.append_formula(extra)
        proof = []
        for line in solver.get_proof():
            if line and not line.startswith('d'):
                c = list(map(int,line.split()))
                assert c.pop()==0
                if c:
                    proof.append(c)
        return [cuts,proof]

def rup(n,clauses,proof):
    # Watch two literals per clause. Falsify the next proposed clause,
    # propagate all units, and require conflict. Ignore proof deletions.
    watch = [[] for _ in range(2*n+1)]
    units = []
    def add(c):
        if len(c)==1:
            units.append(c[0])
        elif c:
            watch[c[0]].append(c)
            watch[c[1]].append(c)
    for c in clauses:
        if not c:
            return
        add(list(dict.fromkeys(c)))
    def conflict(c):
        value = [0]*(2*n+1)
        queue = units+[-v for v in c]
        for v in queue:
            if value[v]:
                if value[v]<0:
                    return True
                continue
            value[v]=1
            value[-v]=-1
            w = watch[-v]
            j = 0
            while j<len(w):
                d = w[j]
                if d[0]==-v:
                    d[0],d[1] = d[1],d[0]
                assert d[1]==-v
                if value[d[0]]>0:
                    j+=1
                    continue
                for k in range(2,len(d)):
                    if value[d[k]]>=0:
                        d[1],d[k]=d[k],d[1]
                        watch[d[1]].append(d)
                        w[j]=w[-1]
                        w.pop()
                        break
                else:
                    if value[d[0]]<0:
                        return True
                    queue.append(d[0])
                    j+=1
        return False
    for c in proof:
        assert all(type(x) is int and 1<=abs(x)<=n for x in c)
        assert conflict(c), ('not RUP',c)
        add(list(dict.fromkeys(c)))
    assert conflict([]), 'no final contradiction'

def accelerate():
    import ctypes as ct
    from array import array
    import sys
    name = 'fast_five.dll' if sys.platform=='win32' else 'fast_five.so'
    check = ct.CDLL(str(Path(__file__).resolve().with_name(name))).verify
    check.argtypes = [ct.c_int,ct.c_int,ct.POINTER(ct.c_int),ct.c_int]
    check.restype = ct.c_int
    def fast(n,clauses,proof):
        data = array('i')
        assert data.itemsize==ct.sizeof(ct.c_int)
        for c in clauses:
            data.extend(c)
            data.append(0)
        for c in proof:
            assert all(type(v) is int and 1<=abs(v)<=n for v in c)
            data.extend(c)
            data.append(0)
        data.append(0)
        assert len(data)<2**31
        rc = check(n,len(data),(ct.c_int*len(data)).from_buffer(data),len(clauses))
        assert rc==1, ('RUP verification failed',rc)
    return fast

def propose(s,full):
    return make_record(Formula(s,blocks(s),full))

def run(k,create,pool):
    path = Path(__file__).with_name('matching_five_%d.jsonl.gz'%k)
    stats = Counter()
    start = time.time()
    with gzip.open(path, 'xt' if create else 'rt',encoding='ascii',compresslevel=4) as file:
        def excluded(s,full):
            P = blocks(s)
            if not possible(s,P):
                stats['fast']+=1
                return True
            if create:
                rec = pool.apply(propose,(s,full))
                file.write(json.dumps(rec,separators=(',',':'))+'\n')
            else:
                rec = json.loads(next(file))
            if rec is None:
                stats['open']+=1
                return False
            if not create:
                F = Formula(s,P,full)
                cuts,proof = rec
                for model in cuts:
                    F.C.extend(F.refine(model))
                try:
                    rup(F.nvars,F.C,proof)
                except AssertionError:
                    print('failed',s,full,stats,flush=True)
                    raise
            stats['rup']+=1
            stats['added']+=len(rec[1])
            return True

        def close(s,available,depth):
            stats['depth'+str(depth)]+=1
            if excluded(s,31):
                pass
            else:
                raise RuntimeError(('unresolved complete pattern',s))
            possible_masks = [m for m in available
                              if all(sum(a>>i&1 for a in s)<8 for i in bits[m])]
            full = (1<<k)-1
            while possible_masks:
                live = [m for m in possible_masks if not excluded(s+(m,),full)]
                newfull = 31
                for m in live:
                    newfull &= ~m
                if not live or excluded(s,newfull):
                    return
                possible_masks = live
                if full==newfull:
                    break
                assert (newfull|full)==newfull
                full = newfull
            for j,m in enumerate(possible_masks):
                close(s+(m,),possible_masks[j:],depth+1)

        for s in samples(k):
            stats['root']+=1
            # Save two positions via one label of size at least three,
            # or via two distinct edges with non-singleton labels.
            if len(s)>18-k:
                stats['size']+=1
                continue
            if not excluded(s,(1<<k)-1):
                stats['refine']+=1
                close(s,[m for m in range(1,31) if not m & ((1<<k)-1)],0)
            if stats['root']%20000==0:
                print(k,stats,round(time.time()-start,1),flush=True)
        if not create:
            assert file.readline()==''
    print('OK',k,stats,round(time.time()-start,1),flush=True)
    return stats

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--make',action='store_true')
    parser.add_argument('--part',type=int,choices=range(6))
    parser.add_argument('--fast',action='store_true',help='use locally compiled RUP verifier')
    args=parser.parse_args()
    if args.fast:
        rup=accelerate()
    for part in ([args.part] if args.part is not None else range(5,-1,-1)):
        if args.make:
            import multiprocessing
            with multiprocessing.Pool(1,maxtasksperchild=220) as pool:
                run(part,True,pool)
        else:
            run(part,False,None)

