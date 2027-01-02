"""Independent check of the last 2440 root-free projections.
Construct alternating cycles by matching exposed *vertices* instead of ordering
path pieces. Put the root in a gap or on a cycle with no marked edge.
Use only standard Python 3.10+. No graph-order assumption."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import product
HERE=Path(__file__).resolve().parent
X,Y,Z,A=1,2,4,8
GAP,ROOT=-1,-2

@lru_cache(None)
def pairs(vertices):
    if not vertices:
        return ((),)
    return tuple(((vertices[0],v),)+rest for j,v in enumerate(vertices[1:],1)
                 for rest in pairs(vertices[1:j]+vertices[j+1:]))

def cases():
    for line in (HERE/'p0_b9_marked.out').read_text(encoding='utf-8-sig').splitlines():
        if not line.startswith('T '):
            continue
        _,info,k,*masks=line.split()
        rows,lists=zip(*(map(int,s.split(':')) for s in info.strip(',').split(',')))
        assert len(rows)==9 and set(lists)<={11,13,14}
        V=[tuple(e for e in range(9) if (int(v)>>e)&1) for v in masks]
        assert len(V)==int(k) and all(len(set(rows[e] for e in v))==len(v)>0 for v in V)
        E=tuple(tuple(v for v,t in enumerate(V) if e in t) for e in range(9))
        assert all(len(w)==2 for w in E)
        yield rows,lists,V,E

@lru_cache(None)
def can(seq,root,c):
    # Enumerate by the last edge colour for each fixed starting colour.
    # A pair of adjacent parallel edges is an ordinary 2-cycle.
    if root and not seq: return True
    for q in (X,Y,Z,A):
        if not q&seq[0]:continue
        last={q}
        for S in seq[1:]:
            last={b for b in (X,Y,Z,A) if b&S and any(a!=b for a in last)}
        for w in last:
            if not root and w!=q:return True
            if root and (X not in (q,c) or X not in (w,c) or Y not in (q,w,c)):return True
    return False

def paths(rows,lists,V,E,i):
    other=[e for e in range(9) if rows[e]!=i]
    exposed=tuple(v for v,t in enumerate(V) if sum(e in other for e in t)==1)
    assert len(exposed)%2==0
    # Distinct edges, including parallel ones. The path-pairing arcs are
    # labelled 9,10,... and each represents a positive unmarked gap.
    for match in pairs(exposed):
        links={e:E[e] for e in other}
        links.update({9+j:pair for j,pair in enumerate(match)})
        incidence=[[] for _ in V]
        for e,(u,v) in links.items():
            incidence[u].append(e)
            incidence[v].append(e)
        seen=set()
        cycles=[]
        for start in other:
            if start in seen:continue
            e=start
            u=links[e][0]
            C=[]
            while e not in seen:
                seen.add(e)
                C.append(e)
                u=u^links[e][0]^links[e][1]
                x,y=incidence[u]
                e=x if e==y else y
            assert e==start
            cycles.append(C)
        assert len(seen)==len(links)
        # Root absent means its actual cycle contains no marked edge,
        # or the matching containing the root is itself the fixed row.
        for place,bl,br in [(None,0,0)]+(list(product(range(9,9+len(match)), (0,2), (0,2))) if i else []):
            words=[]
            for C in cycles:
                w=[]
                for k,e in enumerate(C):
                    if e<9:w.append(e)
                    elif e==place:
                        # On either side of the root the two adjacent
                        # marked edges may touch. Match plan deletes c
                        # conservatively at root endpoints as well.
                        before=1 if rows[C[k-1]]==0 else bl
                        after=1 if rows[C[(k+1)%len(C)]]==0 else br
                        w.extend([GAP]*before+[ROOT]+[GAP]*after)
                    else:
                        d=1 if rows[C[k-1]]==rows[C[(k+1)%len(C)]] else 2
                        w.extend([GAP]*d)
                words.append(w)
            yield words

def compatible(case,i):
    rows,L,V,E=case
    rem=[e for e in range(9) if rows[e]!=i]
    own=[e for e in range(9) if rows[e]==i]
    plans=[]
    for c in ((X,Y) if not i else (X,Y,Z)):
        for val in product(*[[c,A] if L[e]&c else [A] for e in own]):
            blocked={v:q for e,q in zip(own,val) for v in E[e]}
            S={GAP:7^c}
            for e in rem:
                u,v=E[e]
                S[e]=L[e]&~(blocked.get(u,c)|blocked.get(v,c))
            plans.append((c,S))
    def admissible(words):
        both=False
        for W in words:
            if ROOT in W:
                j=W.index(ROOT)
                seq=W[j+1:]+W[:j]
                missing=[rows[e] for e in seq if e>=0 and not X&L[e]]
                if len(missing)==3 and missing[0]==missing[2]!=missing[1]:both=True
            else:
                R=list(rows)
                for e in W:
                    if e>=0:R[e]=3-i-R[e]
                for h in set(rows)-{i}:
                    for p in ([X,Y] if h==0 else [X,Y,Z]):
                        if all(L[e]&p for e in rem if R[e]==h):return False
                if len({rows[e] for e in W if e>=0 and not X&L[e]})==2:both=True
        return not i or both
    for words in paths(*case,i):
        if not admissible(words): continue
        paths0=[]
        for w in words:
            if ROOT in w:
                j=w.index(ROOT)
                paths0.append((w[j+1:]+w[:j],True))
            else:paths0.append((w,False))
        if not any(all(can(tuple(S[e] for e in seq),root,c) for seq,root in paths0) for c,S in plans):
            return True
    return False
if __name__=='__main__':
    data=list(cases())
    assert len(data)==2440
    print('input',len(data),flush=True)
    for i in range(3):
        data=[c for c in data if compatible(c,i)]
        print('row',i,'remaining',len(data),flush=True)
    print('surviving row types',Counter(t[1] for t in data))
    assert not data
