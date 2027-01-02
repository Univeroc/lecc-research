"""Five-colour P0 support compression, using just the altered edges."""
from itertools import product
from pathlib import Path
from collections import Counter

P = frozenset("xyz")

def compress(edges):
    # edges = [(u,v,'abx'),(v,w,'axy'),...]. Give only the marked edges
    # of one connected component. Unmarked edges stay unchanged.
    L = [set(t) for _,_,t in edges]
    assert all(len(t)==3 and t<=P.union('ab') and t-P for t in L)
    n = len(L)
    adj = [{j for j in range(n) if i!=j and set(edges[i][:2]) & set(edges[j][:2])} for i in range(n)]
    double = [i for i,t in enumerate(L) if len(t-P)==2]
    if not double:
        return None
    # For every choice giving a strict decrease, test all proper marked
    # colourings. A lift leaves every genuine base colour untouched.
    options = [sorted(P-L[i])+['Q'] for i in double]
    for second in product(*options):
        if set(second)=={'Q'}:
            continue
        image = [sorted((t & P)|{'A'}) for t in L]
        for i,q in zip(double,second):
            image[i].append(q)
        count = 0
        for sol in product(*image):
            if any(sol[i]==sol[j] for i in range(n) for j in adj[i] if i<j):
                continue
            count += 1
            selected = [i for i,c in enumerate(sol) if c not in L[i]]
            # Direct independent choice among each edge's original outside colours.
            if not any(all(t[i]!=t[j] for i in selected for j in adj[i]
                           if i<j and j in t)
                       for choice in product(*(sorted(L[i]-P) for i in selected))
                       for t in [dict(zip(selected,choice))]):
                break
        else:
            return ([''.join(t) for t in image], count)
    return None  # inconclusive, no conclusion about P0

if __name__=='__main__':
    rows=Path(__file__).with_name('P0_B9_PATTERNS.txt').read_text(encoding='utf-8').splitlines()
    table=Counter()
    for s in rows:
        if '|' not in s or 'b' not in s: continue
        ds=[t for t in s.split() if 'ab' in t]
        table[len(ds),len(set(ds))]+=1
    print('double edges, different bases, rows:',sorted(table.items()))
    for k in (1,2,3,4):
        for c in 'ab':
            path=[(0,1,'ayz')]+[(i,i+1,'abx') for i in range(1,k+1)]+[(k+1,k+2,c+'xy')]
            res=compress(path)
            print(k,c,res)
            if k%2==0 or c=='a': assert res is not None
    print('parallel',compress([(0,1,'abx'),(0,1,'aby'),(0,2,'axz'),(1,3,'bxz')]))
