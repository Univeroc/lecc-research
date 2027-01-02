"""Small independent check of Dave Goel's six boundary forms for crossing
components of size at most two. Python 3.11+, standard library, no downloads.
All triples are represented by local name indices. Distinct columns never
compare their indices directly. Only the explicit ties are propagated.
"""
from itertools import permutations, product
from functools import lru_cache
from collections import Counter

I = range(3)
orders = list(permutations(I))
names = (0, 1, 2)
# parity (2 means both), number of tied positions, three row bit masks
forms = [(0, 3, (1, 2, 4)), (1, 3, (3, 6, 4)), (2, 2, (1, 2, 3)),
         (2, 0, (1, 1, 1)), (0, 1, (1, 6, 6)), (1, 1, (6, 1, 1)),
         (1, 1, (1, 7, 6)), (0, 1, (6, 7, 1)), (2, 2, (6, 3, 5))]

def check(b):
    if not b:
        raise RuntimeError("failed finite check")

def inject(q):
    return len(q) == len({a for a, b in q}) == len({b for a, b in q})

def pack(R):
    return R[0] | R[1] << 3 | R[2] << 6

def less(R, S):
    return all(not x & ~y for x, y in zip(R, S))

def tieproduct(d, t):
    return frozenset((a, c) for a, b in d for i, c in t if b == i)

@lru_cache(None)
def tables(A, B, reverse=False):
    raw = set()
    for (p, n, r), a, b in product(forms, orders, orders):
        edges = [0]*3
        for i, j in product(I, I):
            if r[i] >> j & 1:
                edges[a[i]] |= 1 << b[j]
        d = frozenset((B[b[i]], A[a[i]]) if reverse else (A[a[i]], B[b[i]])
                      for i in range(n))
        for e in I[:2] if p == 2 else [p]:
            raw.add((e, d, tuple(edges)))
    return tuple(sorted(raw))

@lru_cache(None)
def accept(e, d):
    # d here is between the exterior position sets, not the column labels
    mins = [pack(r) for p, q, r in tables(names, names) if p == e and q <= d]
    return tuple(any(u & v == v for v in mins) for u in range(512))

def elementary():
    T = tables(names, names)
    n = 0
    for e, d, R in T:
        check(all(R))
        for i, j in permutations(I, 2):
            if R[i].bit_count() == R[j].bit_count() == 1 and R[i] != R[j]:
                check((i, R[i].bit_length()-1) in d)
        if not e:
            for b in orders:
                if d <= frozenset(enumerate(b)):
                    check(any(R[i] >> b[i] & 1 for i in I))
        for f, t, S in T:
            bits = [0, S[0], S[1], S[0]|S[1], S[2], S[0]|S[2], S[1]|S[2], S[0]|S[1]|S[2]]
            check(accept(e^f, tieproduct(d,t))[pack([bits[v] for v in R])])
            n += 1
    print("forms incl. ordering and parity",len(T),"compositions",n,flush=True)

def columns():
    normal = (names,names)
    K = [normal+normal]
    for c in [((3,1,2),(3,1,2)), ((0,1,3),(3,1,2)), ((0,3,4),(2,3,4))]:
        K.extend([c+normal,normal+c])
    return K

def physical(col):
    A,V,B,Y = col
    return tuple(sum(1 << (3*v+y) for v,y in product(I,I)
                     if A[x] != V[v] and B[b] != Y[y]
                     and set(names)-{A[x], V[v], B[b], Y[y]})
                 for x,b in product(I,I))

@lru_cache(4096)
def unions(J):
    vals = [0]
    for r in J:
        vals += [v|r for v in vals]
    return vals

def matmul(M,N):
    u = unions(N)
    return tuple(u[v] for v in M)

@lru_cache(None)
def tensor(F,G):
    return tuple(sum(G[j] << (3*k) for k in I if F[i] >> k & 1)
                 for i,j in product(I,I))

@lru_cache(None)
def close(M,C):
    U = 0
    for b in I:
        mask = sum(7 << (3*v) for v in I if C[v] >> b & 1)
        for i in I:
            z = M[3*i+b] & mask
            U |= ((z|(z>>3)|(z>>6)) & 7) << (3*i)
    return U

@lru_cache(None)
def bridges(A,B,V,Y,t):
    out = []
    for f,d,C in tables(V,B,True):
        q = t | d
        if inject(q):
            ext = frozenset((i,j) for i,j in product(I,I) if (A[i],Y[j]) in q)
            out.append((f,ext,C))
    return out

def test():
    K = columns()
    n = Counter()
    for left in K:
        A,U,B,Z = left
        J = physical(left)
        for e,d,C in tables(U,B):
            if all(i == j for i,j in d):
                q = frozenset((i,j) for i,j in product(I,I) if A[i]==Z[j])
                check(accept(e,q)[close(J,C)])
                n["one"] += 1
        for right in K:
            D,V,H,Y = right
            N = physical(right)
            for (e,t,F),(g,u,G) in product(tables(U,D),tables(Z,H)):
                if not inject(t|u):
                    continue
                M = matmul(matmul(J,tensor(F,G)),N)
                n["prefix"] += 1
                for f,d,C in bridges(A,B,V,Y,t|u):
                    check(accept(e^g^f,d)[close(M,C)])
                    n["two"] += 1
        print("column",K.index(left)+1,dict(n),flush=True)
    return n

def examples():
    from itertools import combinations,product
    P=(1,2,3)
    def feasible(E,colors):
     if not E:return True
     edge=min(E,key=lambda e:len(set(E[e])-colors.get(e[0],set())-colors.get(e[1],set())))
     u,v=edge
     for c in E[edge]:
      if c in colors.get(u,set()) or c in colors.get(v,set()):continue
      if feasible({e:t for e,t in E.items() if e!=edge},{**colors,u:colors.get(u,set())|{c},v:colors.get(v,set())|{c}}):return True
     return False
    base={(0,1):P,(1,2):P,(2,3):P,(0,2):P,(1,3):P}
    R={a:[b for b in P if feasible({**base,(-1,0):[a],(3,4):[b]}, {})]for a in [1,2,4]}
    print('R',R)
    assert R=={1:[1],2:[2],4:[1,2,3]}
    # Simultaneous renaming reduces all P,Q intersections to sizes 0,1,2.
    # Four fresh names outside P union Q suffice for the two short lists.
    for k in range(3):
     Q=tuple(range(4-k,7-k))
     H={(i,i+1):P if i<2 else Q for i in range(7)}
     H.update({(i,i+4):P for i in range(3)})
     choices=list(combinations(range(1,11-k),2))
     cnt=0
     for A,B in product(choices,repeat=2):
      assert feasible({**H,(8,0):A,(8,7):B},{})
      cnt+=1
     print(k,Q,cnt)

if __name__ == "__main__":
    examples()
    elementary()
    print("passed",dict(test()))
