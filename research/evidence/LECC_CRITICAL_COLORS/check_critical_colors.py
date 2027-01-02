from collections import defaultdict
from itertools import combinations
from functools import lru_cache

def check(k, leaves, m):
    # A rooted binary tree with exactly 'leaves' leaves
    old = [(i, j) for i in range(leaves - 1) for j in (2*i+1, 2*i+2)]
    V = set(range(2*leaves-1))
    tips = set(range(leaves-1, 2*leaves-1))
    T, S, ends = defaultdict(dict), defaultdict(set), {0: (-1, 0)}
    for i, (u, v) in enumerate(old):
        x = u
        for j in range(3*(m-1)):
            y = v if j == 3*(m-1)-1 else len(V)
            V.add(y)
            a = 3*i + j % 3
            T[x][y] = T[y][x] = a
            S[x].add(a)
            S[y].add(a)
            ends[y] = (x, y)
            x = y
    D = set().union(*S.values())
    assert len(D) == 3*len(old)
    deg = defaultdict(int)
    for x in V:
        assert len(S[x]) == len(T[x]) <= k
        for u in ends[x]:
            deg[u] += 1
        # All private slots of the root go to its free end -1
        deg[x if x else -1] += k-len(S[x])
    assert max(deg.values()) <= k
    adj = []
    for x, y in combinations(sorted(V), 2):
        if set(ends[x]) & set(ends[y]):
            adj.append((x,y))
            assert S[x] & S[y] == ({T[x][y]} if y in T[x] else set())
    def reach(r, omit=-1):
        Z, order = {r: -1}, [r]
        for x in order:
            for y, a in T[x].items():
                if a != omit and y not in Z:
                    Z[y] = a
                    order.append(y)
        return Z
    states = [reach(x) for x in sorted(V)]
    assert all(len(z) == len(V) and all(z[x] != z[y] for x,y in adj)
               for z in states)
    rows, max_mass_count = [], 0
    for a in sorted(D):
        blocks = {frozenset(reach(x,a)) for x in V}
        assert len(blocks) == m
        for B in blocks:
            missed = {r for r,z in enumerate(states)
                      if all(z[x] != a for x in B)}
            assert missed == B
            max_mass_count = max(max_mass_count, len(B & tips))
            rows.append(B)
        if len(V) <= 13:
            # Only the reduced main-edge problem with forced slots removed
            @lru_cache(None)
            def good(mask):
                def visit(i, used):
                    if not i:
                        return True
                    b = i & -i
                    y = b.bit_length()-1
                    for c in S[y] - {a}:
                        if any(set(ends[y]) & set(ends[w]) and d == c for w,d in used):
                            continue
                        if visit(i-b, used+[(y,c)]):
                            return True
                    return False
                return visit(mask, [])
            mins = {frozenset(x for x in V if (s>>x)&1)
                    for s in range(1,1<<len(V))
                    if not good(s) and all(good(s^(1<<x))
                    for x in V if (s>>x)&1)}
            assert mins == blocks
    assert max_mass_count == leaves-1
    # Dual certificate: one row per tip whose complements are disjoint
    cover = []
    for v in tips:
        a = next(iter(T[v].values()))
        B = frozenset(reach(0,a))
        assert B in rows
        cover.append(B)
    assert min(sum(x in B for B in cover) for x in V) == leaves-1
    return len(V) <= 13

count = small = 0
for k in (3,4,7):
    for leaves in (2,3,4,7):
        for m in (2,3,5):
            small += check(k,leaves,m)
            count += 1
print("tree checks", count, "reduced subset checks", small)
