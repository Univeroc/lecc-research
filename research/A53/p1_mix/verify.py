"""Independent small-state closure and exact counting on the delay family."""
from family import P,build,boxes,legal,show,solutions,triangle
from itertools import product,combinations
from collections import Counter
from math import prod
import json
F={show(t) for t in product(P,repeat=3) if not triangle(show(t))}
assert F==set("113 121 123 212 223 311 321 322 323".split())
def kempe(E,L,A):
    colors=sorted(set().union(*map(set,L)))
    for a,b in combinations(colors,2):
        remaining={e for e,c in enumerate(A) if c in (a,b)}
        while remaining:
            part={min(remaining)}
            while True:
                used=set().union(*(E[e] for e in part))
                more={e for e in remaining-part if set(E[e])&used}
                if not more:break
                part|=more
            remaining-=part
            if all(a+b-A[e] in L[e] for e in part):
                B=tuple(a+b-c if e in part else c for e,c in enumerate(A))
                legal(E,L,B)
                yield B,(a,b,sorted(part))
def mix(E,A,B,n):
    # Direct 2-choice backtracking, independent of implication graphs.
    return solutions(E,[sorted({a,b}) for a,b in zip(A,B)],n)
def small(E,L,n):
    O=set(solutions(E,L,n))
    Q={c:boxes(E,c) for c in O}
    A={c for c in O if '212' in Q[c]}
    D={c for c in O if Q[c]&{'123','321'}}
    prev=A|D
    history=[len(prev)]
    while True:
        new=prev.copy()
        for a in prev:
            new.update(z for z,t in kempe(E,L,a))
        for a,b in combinations(prev,2):
            got=set(mix(E,a,b,n))
            assert got=={c for c in O if all(z in (x,y) for x,y,z in zip(a,b,c))}
            new.update(got)
        assert new<=O
        if prev==new:break
        prev=new
        history.append(len(prev))
    print('small',len(O),len(A),len(D),history,sum(bool(Q[c]-F) for c in A|D))
    print('boxes',sorted((show(c),sorted(Q[c])) for c in A|D))
    return O,Q
def tests():
    print('F',sorted(F))
    small([(0,1),(1,2),(2,0)],[P]*3,3)
    E=[(0,3),(0,3),(3,4),(4,1),(4,2),(1,2)]
    L=[tuple(map(int,l)) for l in ['124','124','234','124','234','234']]
    O,Q=small(E,L,5)
    a=(1,2,4,1,2,3); b=(1,2,4,1,3,2)
    assert '321' in Q[a] and '331' in Q[b] and b in dict(kempe(E,L,a))
    print('test swap',dict(kempe(E,L,a))[b],triangle('331'))
def count(E,L,n,target='',fixed=None):
    # Vertex tables on incident edge indices. Sum out one edge variable at a time.
    import functools
    fixed=fixed or {}
    domains=[(fixed[e],) if e in fixed else l for e,l in enumerate(L)]
    fs=[]
    for i in range(n):
        S=tuple(e for e,p in enumerate(E) if i in p)
        h=int(target[i]) if i<len(target) else 0
        fs.append((S,{t:1 for t in product(*(domains[e] for e in S)) if h not in t and len(set(t))==len(t)}))
    rem=set(range(len(E)))
    while rem:
        hood={e:set() for e in rem}
        for S,f in fs:
            for e in S:hood[e].update(S)
        e=min(rem,key=lambda e:(len(hood[e]),e))
        rem.remove(e)
        T=tuple(sorted(hood[e]-{e}))
        R=T+(e,)
        here=[([R.index(x) for x in S],f) for S,f in fs if e in S]
        fs=[(S,f) for S,f in fs if e not in S]
        new=Counter()
        for t in product(*(domains[j] for j in R)):
            val=1
            for idx,f in here:
                val*=f.get(tuple(t[j] for j in idx),0)
                if not val:break
            if val:new[t[:-1]]+=val
        fs.append((T,new))
    return prod(f.get((),0) for s,f in fs)
def family_test(k):
    r=build(k)
    E,L,n=r['E'],r['L'],r['n']
    W=['212','123','321']
    frozen={22+(6*k+1)*i+6*k:(5 if k%2 else 1) for i in range(8)}
    cnt=[count(E,L,n,w,frozen) for w in W]
    assert cnt==[2**(16*k)]*3
    assert count(E,L,n,'',frozen)==sum(cnt)
    full=[count(E,L,n,w) for w in W]
    print('family',k,'all',count(E,L,n),'starts',full,sum(full),'restricted',cnt)
    for s,A in r['starts'].items():
        assert all(not (boxes(E,B)-F) for B,_ in kempe(E,L,A))
    z=tuple(r['prepared']); q=tuple(r['escape'])
    assert q in dict(kempe(E,L,z))
    print('full start exit',dict(kempe(E,L,z))[q])
def near(n):
    R=[json.loads(l) for l in open(f'near{n}.out') if l.startswith('{')][-1]
    E=R['E'];L=[tuple(i+1 for i in range(4) if mask>>i&1) for mask in R['L']]
    O=set(solutions(E,L,n));Q={z:boxes(E,z) for z in O}
    A=[z for z in sorted(O) if '212' in Q[z]]
    D=[z for z in O if {'123','321'}&Q[z]]
    assert D and all(not (Q[z]-F) for z in A+D)
    T=next(solutions(E,[P]*len(E),n,enumerate(P)))
    K={a:dict(kempe(E,L,a)) for a in A}
    direct={a:sorted(z for z in K[a] if Q[z]-F) for a in A}
    B=[a for a in A if not direct[a]]
    assert len(B)==R['blocked'] and len(A)==R['A'] and sum(map(len,direct.values()))==R['escapes']
    aa=next(a for a in A if direct[a]);b=direct[aa][0];w=next(iter(Q[b]))
    print('near',n,E,list(map(show,L)),show(T))
    print('O A D blocked',len(O),len(A),len(D),len(B),'exit',show(aa),K[aa][b],show(b),w,triangle(w))
    # All Kempe distances from A to first escape.
    dist={a:1 for a in A if direct[a]}
    for i in range(2,len(A)+1):
        more={a:i for a in A if a not in dist and any(b in dist for b in K[a])}
        if not more:break
        dist.update(more)
    print('distances',sorted(Counter(dist.values()).items()),'infinite',len(A)-len(dist))
    C=set(A+D)
    fr=C.copy();sizes=[len(C)]
    while fr:
        fr={y for z in fr for y,t in kempe(E,L,z)}-C
        C|=fr
        if fr:sizes.append(len(C))
    assert C==O
    print('Kempe-only cumulative sizes',sizes)
    print('mixed escape',next(((show(a),show(b),show(c),sorted(Q[c])) for a,b in combinations(sorted(A+D),2) for c in mix(E,a,b,n) if Q[c]-F),None))
if __name__=='__main__':
    tests()
    for k in [1,2]:family_test(k)
    for n in [11,13]:near(n)
