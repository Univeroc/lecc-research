from fractions import Fraction
from math import perm

def choose(palette, forbidden):
    def score(p):
        total=Fraction()
        for event in forbidden:
            if any((p[i]!=a if i<len(p) else a in p) for i,a in event):
                continue
            t=sum(i>=len(p) for i,a in event)
            total+=Fraction(1,perm(len(palette)-len(p),t))
        return total
    p=[]
    while len(p)<len(palette):
        q=min((p+[a] for a in palette if a not in p),key=score)
        assert score(q)<=score(p)
        p=q
    return p
from itertools import combinations, permutations

def construct(E, row, lists, palette):
    k=len(palette)
    assert len(set(palette))==k and len(E)==len(row)==len(lists)
    pairs=[(e,f) for e,f in combinations(range(len(E)),2) if set(E[e]) & set(E[f])]
    assert all(row[e]!=row[f] for e,f in pairs)
    maps=[]
    for L in lists:
        assert len(L)==k
        maps.append(dict(zip(sorted(L-set(palette)), sorted(set(palette)-L))))
    forbidden=set()
    for e,f in pairs:
        for c in maps[e].keys() & maps[f].keys():
            a,b=maps[e][c],maps[f][c]
            if a==b:continue
            forbidden.add(tuple(sorted(((row[e],a),(row[f],b)))))
    for p in [choose(palette,forbidden)]:
        if any(p[i]==a and p[j]==b for (i,a),(j,b) in forbidden):continue
        out=[next((c for c,a in m.items() if a==p[i]),p[i]) for m,i in zip(maps,row)]
        assert all(c in L for c,L in zip(out,lists))
        assert all(out[e]!=out[f] for e,f in pairs)
        return len(forbidden),out
    return len(forbidden),None

if __name__=='__main__':
    from verify_skew_lists import E,L,F
    for _,r in F:
        n,out=construct(E,r,L,[3,4,5])
        assert n==0 and out
    print(out)
    print(construct([(0,1),(0,1),(0,1)],[0,1,2],[{1,2,3},{0,2,3},{0,1,3}],[0,1,2]))

