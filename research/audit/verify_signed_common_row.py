"""Graph-only sufficient certificate using ordinary matchings and row differences.

See LECC_SIGNED_COMMON_ROW.md. Integer data; rational rank via Fraction.
Run with python -X utf8 audit/verify_signed_common_row.py
"""
from collections import Counter
from itertools import combinations
from check_signed_pairs import by_matchings, colorings, pairs, pivots, require, stars

EXAMPLES = [
    [(0,3),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(1,8),(2,5),(2,7),(2,9),(3,4),(3,6),(3,8),(4,6),(4,7),(5,8),(5,9),(6,9),(7,8)],
    [(0,3), (0,5), (0,6), (0,7), (1,2), (1,4), (1,6), (1,7), (2,4), (2,6), (2,7), (3,5), (3,6), (3,7), (4,5), (4,5)],
    [(0,6), (0,7), (0,8), (0,9), (1,2), (1,4), (1,5), (1,8), (2,3), (2,6), (2,9), (3,4), (3,5), (3,6), (4,7), (4,9), (5,7), (5,9), (6,8), (7,8)],
    [(0,1), (0,2), (0,4), (0,7), (0,9), (1,3), (1,7), (1,8), (1,9), (2,5), (2,7), (2,8), (2,9), (3,4), (3,5), (3,6), (3,8), (4,5), (4,6), (4,7), (5,6), (5,8), (6,7), (6,9), (8,9)],
    [(0,1), (0,2), (0,3), (0,4), (0,6), (0,9), (1,2), (1,3), (1,5), (1,6), (1,8), (2,4), (2,5), (2,8), (2,9), (3,4), (3,5), (3,7), (3,9), (4,6), (4,7), (4,8), (5,7), (5,8), (5,9), (6,7), (6,8), (6,9), (7,8), (7,9)],
]


def rank(A):
    return len(pivots(A, 0)[0])


def powers(n):
    for p in range(2,n+1):
        q = 1
        while n%p == 0:
            q *= p
            n //= p
        if q != 1:
            yield q


def data(E, both=True):
    S = stars(E)
    k, m = len(S[0]), len(E)
    F = colorings(E,S)
    require(F and sum(t for t,r in F)==0, "needs a zero signed sum")
    if both:
        B = dict((r,t) for t,r in by_matchings(E,S))
        require(len(B)==len(F) and len({t*B[r] for t,r in F})==1, "ordinary signs")
    w = Counter()
    for t, r in F:
        for i in range(k):
            w[tuple(j for j in range(m) if r[j]==i)] += t
    active = {M:v for M,v in w.items() if v}
    C = {M:[k*int(j in M)-1 for j in range(m)] for M in w}
    N = pairs(m, F)
    require(all(N[i][j]==sum(v for M,v in active.items() if i in M and j in M)
                for i in range(m) for j in range(m)), "matching weights")
    R = {(i,j):[sum(v*C[M][l] for M,v in active.items() if i in M and j in M)
               for l in range(m)] for i,j in combinations(range(m),2)}
    return k, F, N, R, C, active


def subtree(m, links, M):
    # A breadth-first tree rooted at the first member of M; prune unused leaves.
    graph = [[] for _ in range(m)]
    for i,j in links:
        graph[i].append(j)
        graph[j].append(i)
    root = M[0]
    parent = {root:None}
    queue = [root]
    for u in queue:
        for v in graph[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    if any(i not in parent for i in M):
        return None
    used = set(M)
    H = []
    for v in reversed(queue[1:]):
        if v in used:
            u = parent[v]
            used.add(u)
            H.append(tuple(sorted((u,v))))
    return sorted(H)


def validate(E, k, F, N, R, w, q, M, H):
    require(q in set(powers(k-1)), "prime power")
    require(w[M] != 0, "matching coefficient")
    require(sorted(v for j in M for v in E[j])==list(range(len(E)*2//k)), "perfect matching")
    for i,j in H:
        require(N[i][j]%q, "inactive link")
    require(subtree(len(E),H,M) is not None, "not connected")
    d = rank(N+[R[t] for t in H])-rank(N)
    require(d <= k-2, "rank too high")
    # Independent enumeration of the ordinary colorings on the residual graph.
    D = [e for i,e in enumerate(E) if i not in M]
    T = colorings(D, stars(D))
    res = sum(t for t,_ in T)
    require(abs(res)==abs(w[M]) and res, "residual sum")
    return d, res


def solve(E):
    k,F,N,R,C,w = data(E)
    n = len(E)*2//k
    a = rank(N)
    b = rank(list(C.values()))
    c = rank([C[M] for M in w])
    print("vertices",n,"k",k,"decompositions",len(F),
          "rank_nu",a,"all_gap",b-a,"active_gap",c-a)
    for q in powers(k-1):
        links = [t for t in R if N[t[0]][t[1]]%q]
        for M in sorted(w):
            H = subtree(len(E),links,M)
            if H is None or rank(N+[R[t] for t in H])-a > k-2:
                continue
            d,res = validate(E,k,F,N,R,w,q,M,H)
            print(" q",q,"M",M,"weight",w[M],"residual",res,"gap",d,"tree",H)
            return
    raise AssertionError("missing witness")


if __name__=='__main__':
    for edges in EXAMPLES:
        solve(edges)
