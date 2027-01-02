"""Four obstructions in subcubic graphs. Python 3.10+.
Default: replay the bundled proof, standard library only.
To regenerate: python check_kelshi_overlap.py --make (CaDiCaL 3.1.1 on PATH).
No graph instances or outside services are needed.
"""
from itertools import combinations as pairs_of_size, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
import gzip, json, sys, time
from pathlib import Path

D=range(4)
R=range(3)
PAIRS=list(pairs_of_size(D,2))
PROOF=Path(__file__).with_name('kelshi_overlap_proof.json.gz')
MAKE=sys.argv[1:]==['--make']
if not __debug__: raise RuntimeError("Assertions must be enabled")
if MAKE:
    import subprocess
    archive={}
else:
    assert not sys.argv[1:], "Use --make to regenerate"
    archive=json.loads(gzip.decompress(PROOF.read_bytes()))
stats=Counter()
used=set()

def bits(m): return [i for i in D if m>>i&1]
def pairs(q): return pairs_of_size(q,2)

# Keep the actual membership of every retained edge. Every selected edge
# must be necessary for at least one of the four target counts.
def patterns():
    renames=[[sum(1<<p[i] for i in bits(m)) for m in range(16)] for p in permutations(D)]
    seen=set()
    for targets in combinations_with_replacement((3,4),4):
        def grow(step,w,counts):
            if any(targets[i]==3 and counts[i]>3 for i in D):return
            if step<6:
                i,j=PAIRS[step]
                cap=max(0,targets[i]-counts[i],targets[j]-counts[j])
                for cnt in range(cap+1):
                    a=counts.copy(); a[i]+=cnt; a[j]+=cnt
                    yield from grow(step+1,w+[(1<<i)|(1<<j)]*cnt,a)
                return
            if any(all(counts[i]>targets[i] for i in bits(mask)) for mask in w):return
            singles=[1<<i for i in D for _ in range(max(0,targets[i]-counts[i]))]
            s=tuple(sorted(w+singles))
            if s in seen:return
            seen.update(tuple(sorted(perm[m] for m in s)) for perm in renames)
            yield s
        # A triple mask cannot repeat. A mask 15 is a transversal by itself.
        for mask in range(16):
            w=[15^(1<<i) for i in bits(mask)]
            yield from grow(0,w,[sum(i in bits(m) for m in w) for i in D])

def cnf(s,stage):
    # 0: elementary conflicts.  1: row and incidence restrictions.
    # 2: the selected set is the full union, so four-element tests apply.
    all_edges=range(len(s))
    P=[tuple(x for x in all_edges if i in bits(s[x])) for i in D]
    ids={}; clauses=[]
    def v(*args):
        if args not in ids:ids[args]=len(ids)+1
        return ids[args]
    def adj(x,y):return v('adj',min(x,y),max(x,y))
    def row(x,k):return v('row',x,k)
    def add(*l):clauses.append(list(l))
    def atmost(q,n):
        for t in pairs_of_size(q,n+1):add(*(-e for e in t))
    # Every tuple choosing a representative from each support must have
    # a conflict among DISTINCT representatives. Equality is allowed.
    for t in sorted(set(tuple(sorted(set(q))) for q in product(*P))):
        add(*(adj(x,y) for x,y in pairs(t)))
    for x in all_edges:
        rest=[y for y in all_edges if y!=x]
        atmost([adj(x,y) for y in rest],4)
        for p in P:
            if x in p:atmost([adj(x,y) for y in rest if y not in p],2)
            elif len(p)==3:atmost([adj(x,y) for y in p],2)
    if stage==0:return clauses
    # No pair has four common neighbours. Adjacent pairs have at most two.
    # Add these clauses only on demand in refine(), to keep proofs small.
    # Three different triple masks would force either K4 or the triangle
    # with all three external spokes available (see the proof).
    if sum(m.bit_count()==3 for m in s)>=3:add()
    add(row(0,0))
    for x in all_edges:
        add(*(row(x,k) for k in R))
        atmost([row(x,k) for k in R],1)
    for x,y in pairs(all_edges):
        for k in R:add(-adj(x,y),-row(x,k),-row(y,k))
    for i,p in enumerate(P):
        out=[x for x in all_edges if x not in p]
        # When x belongs to the other three supports, every member of p
        # must be adjacent to x. That makes p the four neighbours of x.
        for x in out:
            if s[x].bit_count()==3:
                if len(p)!=4:add()
        if len(p)==3:
            for k in R:
                for x,y,z in permutations(p):add(-row(x,k),-row(y,k),row(z,k))
            # A monochromatic triple has at most two contacts in each
            # other row, by connectivity of its two-row component.
            for h in R:
                touches=[]
                for x in p:
                    for y in out:
                        t=v('touch',i,x,y,h);touches.append(t)
                        add(-adj(x,y),-row(y,h),t)
                # Prefix markers: at least one / two contacts so far.
                one=two=None
                for j,t in enumerate(touches):
                    a=v('one',i,h,j);b=v('two',i,h,j)
                    add(-t,a)
                    if j:
                        add(-one,a);add(-two,b);add(-one,-t,b)
                        for k in R:
                            if k!=h:add(-row(p[0],k),-row(p[1],k),-two,-t)
                    one,two=a,b
        if len(p)==3 or (stage==2 and len(p)==4):
            # A candidate with two same-row exterior neighbours can
            # be postponed. Two such candidates must meet if |p|=4.
            for x in p:
                for y,z in pairs(out):
                    for k in R:
                        add(-adj(x,y),-adj(x,z),-row(y,k),-row(z,k),v('free',i,x))
                if len(p)==3:add(-v('free',i,x))
            if len(p)==4:
                for x,y in pairs(p):add(-v('free',i,x),-v('free',i,y),adj(x,y))
    # For clarity and speed, only add violated common-neighbour bounds.
    return clauses,adj

def refine(n,adj,model):
    for x,y in pairs(range(n)):
        common=[z for z in range(n) if z not in (x,y) and adj(x,z) in model and adj(y,z) in model]
        if len(common)>=4:return [x,y,*common[:4]]
        if len(common)>=3 and adj(x,y) in model:return [x,y,*common[:3]]
    return None

def geometry(n,adj,t):
    assert len(t) in (5,6) and len(t)==len(set(t)) and set(t)<=set(range(n))
    x,y,*common=t
    return ([-adj(x,y)] if len(common)==3 else [])+[-adj(e,z) for e in (x,y) for z in common]

# Independent reverse unit propagation checker. Keep deleted clauses.
# An added clause is proved by assuming every literal false and deriving a
# contradiction by unit propagation. The final clause must be empty.
def check_rup(base,proof):
    watches=defaultdict(list)
    unit=[]
    def put(c):
        assert len(c)==len(set(c)) and all(x!=0 for x in c)
        if len(c)==1:unit.append(c[0]);return
        # Store two watched literals at positions 0 and 1. Watches persist
        # after the temporary assumptions for one RUP step are discarded.
        q=list(c)
        watches[q[0]].append(q);watches[q[1]].append(q)
    for c in base:
        if not c:return
        put(c)
    def contradiction(c):
        todo=unit.copy()
        todo.extend(-x for x in c)
        known=set()
        while todo:
            x=todo.pop()
            if -x in known:return True
            if x in known:continue
            known.add(x)
            pending=watches[-x];i=0
            while i<len(pending):
                q=pending[i]
                if q[0]!=-x:q[0],q[1]=q[1],q[0]
                assert q[0]==-x
                if q[1] in known:
                    i+=1;continue
                for j in range(2,len(q)):
                    if -q[j] not in known:
                        q[0],q[j]=q[j],q[0]
                        watches[q[0]].append(q)
                        pending[i]=pending[-1];pending.pop()
                        break
                else:
                    if -q[1] in known:return True
                    todo.append(q[1]);i+=1
        return False
    assert proof and proof[-1]==[]
    for c in proof:
        assert contradiction(c),('RUP failed',c)
        if not c:return
        put(c)
    raise ValueError("No empty clause")

def generate(base,ad,n):
    cuts=[]
    while True:
        nv=max(abs(l) for c in base for l in c)
        dimacs=f'p cnf {nv} {len(base)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in base)
        r=subprocess.run(['cadical','-q','--plain','--no-binary','-','-'],input=dimacs.encode(),stdout=subprocess.PIPE)
        lines=r.stdout.decode().splitlines()
        if r.returncode==10:
            model=[u for q in lines if q.startswith('v ') for u in map(int,q[2:].split()) if u>0]
            t=refine(n,ad,set(model)) if ad else None
            if t is None:return ['SAT',cuts,model]
            cuts.append(t);base.append(geometry(n,ad,t))
        else:
            assert r.returncode==20,lines[-3:]
            proof=[list(map(int,q.split()[:-1])) for q in lines if q and q[0] in '-0123456789']
            if not proof or proof[-1]:proof.append([])
            return ['UNSAT',cuts,proof]

def test(s,stage):
    key=str(stage)+'/'+''.join(format(x,'x') for x in s)
    used.add(key)
    if len(used)%500==0:print(len(used),"records",flush=True)
    if stage:base,ad=cnf(s,stage)
    else:base=cnf(s,stage);ad=None
    if MAKE and key not in archive:
        archive[key]=generate(base.copy(),ad,len(s))
    record=archive[key]
    for t in record[1]:base.append(geometry(len(s),ad,t))
    kind,cuts,data=record
    if kind=='UNSAT':
        check_rup(base,data)
        stats['rup']+=len(data)
        return False
    assert kind=='SAT'
    model=set(data)
    assert all(x>0 for x in model)
    assert all(any((abs(x) in model)==(x>0) for x in c) for c in base)
    assert not stage or refine(len(s),ad,model) is None
    return True

def run():
    start=time.time()
    pool=sorted(patterns())
    print('membership patterns',len(pool),flush=True)
    # A retained sample may hide further overlaps. No sample is skipped.
    for stage in (0,1):
        print("checking",stage,flush=True)
        pool=[s for s in pool if test(s,stage)]
        print('after stage',stage,len(pool),flush=True)
    for s in pool:
        print('remaining',s,flush=True)
        assert not test(s,2)
        for m in range(1,15):
            if any(sum(i in bits(f) for f in s)==3 for i in bits(m)):continue
            if m.bit_count()==3 and m in s:continue
            stats['extra']+=1
            y=tuple(sorted(s+(m,)))
            assert not test(y,0) or not test(y,1)
    print('extra cases',stats['extra'],'all eliminated')
    assert used==set(archive)
    if MAKE:
        PROOF.write_bytes(gzip.compress(json.dumps(archive,separators=(',',':')).encode(),mtime=0))
    print('OK',len(archive),'records,',stats['rup'],'proof lines,',round(time.time()-start,2),'seconds')
if __name__=='__main__':run()

