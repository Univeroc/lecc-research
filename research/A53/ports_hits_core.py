"""Enumerate good sets modulo S6, compare both Kempe cores. Python 3.11."""
from ports_gadgets import Pole,base,bits,json,rel,Counter
from itertools import combinations
ALL=(1<<31)-1
def core(p,m):
    old=None
    while m!=old:
        old=m
        for i in bits(old):
            if any(not any(t&m==t for t in r) for r in p.req[i]):
                m ^= 1<<i
    return m
def models(p,limit):
    out=set()
    for file in ['ports_graphs.json','ports_extra.json']:
        for m,g in json.loads((base/file).read_text()).items():
            if g[0]+sum(v<0 for v in g[2])<=limit:
                assert rel(p,g)==int(m)
                out.update(p.act(int(m),a) for a in p.sym)
    return sorted(out)
def hit_table(R):
    rows=[sum(1<<i for i,m in enumerate(R) if m>>j&1) for j in range(31)]
    def test(G):
        touched=0
        for k in bits(G):touched|=rows[k]
        return sum(1<<k for k,row in enumerate(rows) if row&touched==row)
    return test
def orbits(p,max_k):
    # Canonical augmentation: every k-set is a (k-1)-set plus a singleton.
    frontier=[0]
    perm=[tuple(g[i] for g in p.sym) for i in range(31)]
    import numpy as np
    P=np.array(perm,dtype=np.int64)
    for k in range(1,max_k+1):
        more=set()
        for m in frontier:
            powers=P[list(bits(m))].sum(axis=0) if m else np.zeros(len(p.sym),dtype=np.int64)
            for j in bits(ALL^m):
                more.add(int((powers|P[j]).min()))
        frontier=sorted(more)
        yield frontier

def run(n=8):
    p=Pole(6)
    masks=[sum(1<<i for i,w in enumerate(p.words) if len(set(w))==j) for j in (1,2,3)]
    tests={}
    for l in [6,8,10,12]:
        R=models(p,l)
        tests[l]=hit_table(R)
        print('limit',l,'models',len(R))
    surv={str(l):[] for l in tests}
    for frontier in orbits(p,n):
        print('size',frontier[0].bit_count(),'orbits',len(frontier),flush=True)
        stats={l:[0,0,0] for l in tests}
        for g in frontier:
            inner=None
            for l,test in tests.items():
                outer=core(p,test(g))
                if not outer&~g:break
                if inner is None:inner=core(p,ALL^g)
                shared=outer&inner
                if not shared:break
                for j,m in enumerate(masks):stats[l][j]+=int(bool(shared&m))
                surv[str(l)].append([g,outer,inner])
        print(stats,flush=True)
    assert {k:len(v) for k,v in surv.items()}=={'6':11,'8':4,'10':3,'12':3}
    return surv

def check(surv):
    from ports_count import system
    p=Pole(6)
    weights=json.loads((base/'ports_hits_weights.json').read_text())
    assert len(weights)==11
    for g,o,i in surv['6']:
        q=weights[str(g)]
        assert all(type(v)==int and v>=0 for v in q)
        assert all(len(r)==len(q) and sum(a*b for a,b in zip(r,q))>=rhs
                   for r,rhs in system(p,i))
    for key in ['8','10','12']:
        for g,o,i in surv[key]:
            assert g.bit_count()==8
            assert core(p,o)==o and all(not core(p,o^(1<<j)) for j in bits(o))
            eq=[(u,v) for u,v in combinations(range(6),2) if all(p.words[j][u]==p.words[j][v] for j in bits(o))]
            assert eq and o.bit_count() in (5,6) and p.canonical(o) in (0x1c3,0x366)
            print(key,hex(g),hex(o),hex(o&i),eq)
    assert [g for g,o,i in surv['6'] if g.bit_count()<8]==[0x7808101]
    assert [g for g,o,i in surv['8']]==[0x43b18,0xc6642,0xce640,0x108659]
    assert surv['10']==surv['12']==surv['8'][:3]
    print('PASS, all small good sets, forced pairs, eleven feasible inner multiplicity vectors')
if __name__=='__main__':
    data=run()
    assert data==json.loads((base/'ports_hits_data.json').read_text())
    check(data)
