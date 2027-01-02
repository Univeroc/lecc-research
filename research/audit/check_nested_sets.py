"""Set-based cross-check of the recursive step. Shares only M and B as input."""
import ast
from pathlib import Path
from collections import Counter
from itertools import permutations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
source=Path(__file__).with_name("verify_nested_triangles.py").read_text(encoding="utf8")
def datum(name):
    node, = [s.value for s in ast.parse(source).body if isinstance(s, ast.Assign)
             and isinstance(s.targets[0],ast.Name) and s.targets[0].id==name]
    return node
def words(s):
    return frozenset(tuple(map(int,w)) for w in s.split())
table = datum("M").generators[0].iter.func.value.func.value
M = [words(t) for t in ast.literal_eval(table).strip().splitlines()]
B = words(ast.literal_eval(datum("B").args[0]))
K=(0,1,2)
P=list(permutations(K))
G=frozenset(product(K,repeat=3))
def byport(allowed):
    return tuple(frozenset((y,z) for x,y,z in allowed if x==a) for a in K)
def order(S):
    return tuple(sorted(S,key=lambda s:tuple(sorted(s))))
def orient(forbid):
    return {order(byport({(t[i],t[j],t[k]) for t in G-forbid})) for i,j,k in P}
def shift(u,p,q):
    return order([frozenset((p[a],q[b]) for a,b in s) for s in u])
def star(L):
    return frozenset(t for t in G if len({a[b] for a,b in zip(L,t)})==3)
def all_lists(t=()):
    if len(t)==9:
        yield t[:3],t[3:6],t[6:]
        return
    for c in range(max(t,default=-1)+2):
        if c not in t[(len(t)//3)*3:]:
            yield from all_lists(t+(c,))
def okset():
    S=set()
    for t in M:
        for i,j,k in P:
            for p,q,r in product(P,repeat=3):
                s=frozenset((p[x[i]],q[x[j]],r[x[k]]) for x in t)
                S.add(s)
    D=set(S)
    while S:
        S={s-{w} for s in S for w in s}-D
        D.update(S)
    return D

@lru_cache(None)
def across(a,b):
    return frozenset((k,i) for i,j in a for r,k in b if j==r)
def failures(a,b,c):
    return frozenset((i,j,k) for i,j,k in G if across(a[i],b[j]).isdisjoint(c[k]))
def realstar(ss):
    raw=list(all_lists())
    assert len(raw)==2971
    t={order(byport(star(L))) for L in raw}
    for a in t:
        assert any(all(x<=y for x,y in zip(p,a)) for b in ss for p in permutations(b))
    print("real palettes",len(raw),"ordered star tables after sorting",len(t))
    return raw

def marked(ss,D,raw):
    # Enumerate actual colour equalities across one ordinary star at a time.
    # Trace every join from the first slot to the last, retaining both ends.
    def joins(a,b,c):
        return [frozenset((u,x) for x,y in s for r,z in t if y==r
                          for w,u in h if z==w) for s in a for t in b for h in c]
    count=Counter()
    for i,j,k in [(0,1,2),(1,0,2),(2,0,1)]:
        a=byport({(t[i],t[j],t[k]) for t in G-B})
        for b,c in product(ss,repeat=2):
            F=failures(a,b,c)
            if F in D:
                continue
            count[len(F)]+=1
            assert all(F-{w} in D for w in F)
            assert j==0
            N=[a,b,c]
            ind={0,1}
            for h in [2,1,0]:
                # Wire after h. A matched pair with distinct names must
                # have a free row or a free column.
                paths=joins(N[h-2],N[h-1],N[h])
                for u in ind:
                    for slot in [0,1]:
                        assert sum(not any(x==y or (x,y)[slot]==u
                                           for x,y in t) for t in paths)<len(F)
                if h==0:
                    break
                t=N[h]
                next_set=set()
                for L in raw:
                    actual=byport(star(L))
                    if not all(x<=y for x,y in zip(t,actual)):
                        continue
                    test=N.copy()
                    test[h]=actual
                    if len(failures(*test))==len(F):
                        needed={L[2][r] for r in ind}
                        assert needed<=set(L[1])
                        next_set.add(frozenset(L[1].index(name) for name in needed))
                assert len(next_set)==1
                ind=next_set.pop()
            assert ind=={0,1}
    assert count=={6:12,7:12}
    print("real-name forced paths",dict(count))

def verify():
    D=okset()
    assert len(D)==45370
    stars=[G-star(L) for L in [("012","012","012"),("012","013","023")]]
    reps=[byport(G-t) for t in stars]
    ss={shift(a,p,q) for a in reps for p,q in product(P,repeat=2)}
    assert len(ss)==42
    raw=realstar(ss)
    marked(ss,D,raw)
    unmarked={a for t in M for a in orient(t)}
    assert all(failures(a,b,c) in D for a in unmarked for b,c in product(ss,repeat=2))
    all_x=unmarked|orient(B)
    all_y={shift(a,K,p) for a in all_x for p in P}
    all_z={shift(a,p,q) for a in all_x for p,q in product(P,repeat=2)}
    @lru_cache(None)
    def conflict(s):
        # Count each failing third outer index with its multiplicity.
        return tuple(z for z in all_z for h in z if s.isdisjoint(h))
    for first,limit in [(reps,2),(all_x,1)]:
        dist=Counter()
        for x,y in product(first,all_y):
            count=Counter(z for s in x for t in y for z in conflict(across(s,t)))
            assert max(count.values(),default=0)<=limit
            dist[0]+=len(all_z)-len(count)
            dist.update(count.values())
        print("multiple",limit,dict(sorted(dist.items())))
    print("Set checks passed.")

if __name__=="__main__":
    verify()
