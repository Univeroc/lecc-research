"""Exhaustive consistency check without SAT. Python >=3.10, standard library."""
from ports_closure import Pole,bits,Counter,permutations,combinations
from ports_gadgets import small,base,canonical,rel,counts
from ports_count import verify,system
import json

def load(name):
    return {int(k):v for k,v in json.loads((base/name).read_text()).items()}

def tables(p):
    # Encode a boundary set by A (constant), B (edge mask), C (perfect matching mask).
    pairs=list(combinations(range(6),2))
    def edge(t):return 1<<pairs.index(tuple(sorted(t)))
    def parts(w):
        return sorted((tuple(j for j,b in enumerate(w) if a==b) for a in set(w)),key=len)
    idx=[None]*15
    three=[]
    match=[]
    for i,w in enumerate(p.words):
        groups=parts(w)
        if len(groups)==2:idx[pairs.index(groups[0])]=i
        if len(groups)==3:
            three.append(i)
            match.append(sum(edge(g) for g in groups))
    assert len(set(match))==15 and p.words[0]==(0,)*6
    squares={u^v for u,v in combinations(match,2) if (u^v).bit_count()==4}
    assert len(squares)==45
    seen=set()
    reps=[]
    sym=[tuple(edge((perm[u],perm[v])) for u,v in pairs) for perm in permutations(range(6))]
    sq=[];pm=[];cov=[];unq=[];eb=[];ec=[]
    for m in range(1<<15):
        if m not in seen:
            reps.append(m)
            seen.update(p.act(m,g) for g in sym)
        q=t=c=h=b=d=0
        for r in squares:
            if r&m==r:q|=r
        for r in match:
            if r&m==r:t|=r
        for i in bits(m):
            h|=c&match[i]
            c|=match[i]
            b|=1<<idx[i]
            d|=1<<three[i]
        sq.append(q);pm.append(t);cov.append(c);unq.append(c^h);eb.append(b);ec.append(d)
    assert len(reps)==156
    # Exhaustive downward pruning after deleting a single state.
    def maximal(a,b,c):
        while True:
            x=a and bool(pm[b])
            y=b & cov[c] & (sq[b]|(pm[b] if x else 0))
            z=c
            f=unq[c]&~b
            if f:
                for j in bits(c):
                    if match[j]&f:z^=1<<j
            if (x,y,z)==(a,b,c):return (a,b,c)
            a,b,c=x,y,z
    def pointed(a,b,c):
        # Any state remaining after even one deletion cannot be an anchor.
        u,v,w=a,b,c
        if a:
            _,j,k=maximal(0,b,c)
            v&=~j;w&=~k
        for t in bits(c):
            i,j,k=maximal(a,b,c^(1<<t))
            u&=~i;v&=~j;w&=~k
            if not (u or v or w):return False
        for t in bits(b):
            i,j,k=maximal(a,b^(1<<t),c)
            u&=~i;v&=~j;w&=~k
            if not (u or v or w):return False
        return bool(u or v or w)
    raw=0
    found=set()
    for b in reps:
        for a in range(2):
            if (a and not pm[b]) or b&~(sq[b]|(pm[b] if a else 0)):continue
            for c in range(1<<15):
                if unq[c]&~b or b&~cov[c]:continue
                raw+=1
                if pointed(a,b,c):found.add(a|eb[b]|ec[c])
    print("partial symmetry, including empty",raw,"pointed",len(found))
    result=set()
    while found:
        m=found.pop()
        orbit={p.act(m,g) for g in p.sym}
        result.add(min(orbit))
        found.difference_update(orbit)
    return result

def small_tests(data):
    for n in range(2,6):
        p=Pole(n)
        assert p.shapes()==data[n]
        assert {canonical(p,g)[0] for g in small(n)}==set(data[n])
        print(n,len(p.words),len(data[n]),'verified')
    P=[8,[[0,1],[1,2],[2,3],[4,6],[5,7],[7,4],[0,4],[1,5],[2,6],[3,7]],[0,3,5,6]]
    S=[9,P[1]+[[6,8]],[0,3,5,8,8]]
    assert counts(Pole(4),P)==[2,2,0,0]
    assert counts(Pole(5),S)==[2,2,2]+[0]*7
    assert counts(Pole(2),[2,[[0,1],[0,1]],[0,1]])==[2]
    print("connected replacements verified")

def main():
    assert __debug__
    data=load("ports_min.json")
    small_tests(data)
    p=Pole(6)
    ms=tables(p)
    assert ms==set(data[6]) and len(ms)==len(data[6])==483
    bad=load('ports_cert.json')
    graphs=load('ports_graphs.json')
    assert len(bad)==190 and len(graphs)==15
    assert set(bad).isdisjoint(graphs) and set(bad)|set(graphs)<=ms
    for m,w in bad.items():verify(p,m,w)
    for m,g in graphs.items():assert rel(p,g)==m
    print("size total impossible witnesses other")
    for i in sorted({m.bit_count() for m in ms}):
        print(i,*(sum(m.bit_count()==i for m in s) for s in [ms,bad,graphs,ms-set(bad)-set(graphs)]))
    print("PASS 483 supports, 190 integer certificates, 15 verified witnesses")
if __name__=='__main__':main()
