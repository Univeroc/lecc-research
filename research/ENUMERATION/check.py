"""A fixed positive colouring certificate and structural obstructions. Python 3.10+."""
from itertools import combinations
import sys

# edge id, endpoints, actual list, ordinary row, list colour
DATA = """
 1  1  2 234 2 3
 2  2  3 234 3 4
 3  3  4 234 2 3
 4  1 18 234 3 2
 5  1 19 234 1 4
 6  2 20 234 1 2
 7  4 22 234 3 2
 8  4 23 234 1 4
 9  3 24 234 1 2
10  5  6 134 1 4
11  6  7 134 3 1
12  7  8 134 1 4
13  5 19 134 3 3
14  5 20 134 2 1
15  6 17 134 2 3
16  8 23 134 3 3
17  8 24 134 2 1
18  7 21 134 2 3
19  9 10 124 2 1
20 10 11 124 3 2
21 11 12 124 2 1
22  9 20 124 3 4
23  9 17 124 1 2
24 10 18 124 1 4
25 12 24 124 3 4
26 12 21 124 1 2
27 11 22 124 1 4
28 13 14 123 1 2
29 14 15 123 3 3
30 15 16 123 1 2
31 13 17 123 3 1
32 13 18 123 2 3
33 14 19 123 2 1
34 16 21 123 3 1
35 16 22 123 2 3
36 15 23 123 2 1
"""

# (a,b) -> vertices of a simple path. Interior edges allow both colours.
PATHS = {
    (1, 2): [2, 20, 9, 10, 11, 12, 24, 8],
    (1, 3): [2, 20, 5, 6, 7, 8, 24, 12],
    (1, 4): [1, 19, 5, 6, 7, 8, 23, 15],
    (2, 3): [5, 20, 2, 3, 24, 12],
    (2, 4): [5, 19, 1, 2, 3, 4, 23, 15],
    (3, 4): [10, 18, 1, 2, 3, 4, 22, 16],
}
if not __debug__:
    raise SystemExit("Run without -O or -OO.")
Q = {1, 2, 3, 4}
V = set(range(1, 25))
E, L, row, actual, edge_id = {}, {}, {}, {}, {}
inc = {v: set() for v in V}
for line in DATA.strip().splitlines():
    n, u, v, label, r, c = line.split()
    n, u, v = int(n), int(u), int(v)
    key = frozenset([u, v])
    assert n == len(E) + 1 and key <= V and len(key) == 2 and key not in edge_id
    E[n] = (u, v)
    edge_id[key] = n
    inc[u].add(n)
    inc[v].add(n)
    L[n] = set(map(int, label))
    assert len(label) == len(L[n]) == 3 and L[n] < Q
    row[n], actual[n] = int(r), int(c)
assert len(E) == 36 and set.union(*L.values()) == Q
assert all(len(s) == 3 for s in inc.values())

def colour_check(col, lists):
    assert col.keys() == E.keys()
    assert all(col[e] in lists[e] for e in E)
    assert all(len({col[e] for e in s}) == len(s) for s in inc.values())

ordinary = {e: {1, 2, 3} for e in E}
colour_check(row, ordinary)
colour_check(actual, L)

def path_ids(vs):
    return [edge_id[frozenset([u, v])] for u, v in zip(vs, vs[1:])]

odd = [1, 19, 5, 20, 2, 1]
assert odd[0] == odd[-1] and len(set(odd)) == len(odd)-1
assert len(path_ids(odd)) % 2 == 1
print("Input: simple cubic, n=24 m=36, odd cycle", odd, "both colourings OK")

def reached(start, adj):
    seen, stack = {start}, [start]
    while stack:
        for w in adj(stack.pop()):
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return seen

def other(v, e):
    x, y = E[e]
    return x + y - v

# Every prohibited cut is itself a deletion set in this loop.
trials, trivial = 0, 0
for size in range(4):
    for gone in combinations(E, size):
        trials += 1
        unseen = V.copy()
        parts = []
        while unseen:
            u = min(unseen)
            comp = reached(u, lambda v: (other(v, e) for e in inc[v] if e not in gone))
            parts.append(len(comp))
            unseen -= comp
        if len(parts) > 1:
            assert size == 3 and sorted(parts) == [1, 23], (gone, parts)
            trivial += 1
assert (trials, trivial) == (7807, 24)
print("Cuts: checked", trials, "deletions; disconnected", trivial, "all 1+23")

# K: I is forced into Z for every matching, even before maximality.
for a in sorted(Q):
    I = {v for v in V if all(a not in L[e] for e in inc[v])}
    bad = {v for v in I if sum(other(v, e) in I for e in inc[v]) >= 2}
    assert bad
    # The displayed solution itself has four maximal classes outside K.
    F = {e for e in E if actual[e] == a}
    Z = {v for v in V if not (inc[v] & F)}
    assert len(F) == 9 and Z == I | {17+(a%4), 21+(a%4)}
    assert all(a not in L[e] or u not in Z or v not in Z for e, (u,v) in E.items())
    print("K", a, "forced", sorted(I), "b>=2 at", sorted(bad), "maximal class size", len(F))

# Recover maximal same-list blocks as line-graph components.
def line(e):
    u, v = E[e]
    return (inc[u] | inc[v]) - {e}

B = {i: {e for e in E if i not in L[e]} for i in Q}
for i, block in B.items():
    assert len(block) == 9
    assert reached(min(block), lambda e: line(e) & block) == block
at = {v: {i for i in Q if inc[v] & B[i]} for v in V}
J = sum(len(s)-1 for s in at.values())
cost = sum(3-len(L[e] & L[f]) for s in inc.values() for e, f in combinations(s, 2))
assert (J, cost) == (16, 24)
print("Blocks: 4 x 9 edges; score", (J, cost, len(E)))

# D1: actual symbol supports, one component for each true colour.
H = {i: set().union(*(s for s in at.values() if i in s)) - {i} for i in Q}
assert all(H[i] == Q-{i} for i in Q)
support = {c: {i for i in Q if c in L[min(B[i])]} for c in Q}
for S in support.values():
    assert reached(min(S), lambda i: H[i] & S) == S
for i in Q:
    for j in H[i]:
        assert len(support[j] & support[i]) == 2
print("D1: H=K4, every difference pair has two common blocks")

# D2: t=0 inside each block, plus one certified cross-edge in H_ab.
assert set(PATHS) == set(combinations(sorted(Q), 2))
for (a, b), vs in PATHS.items():
    assert len(set(vs)) == len(vs)
    es = path_ids(vs)
    assert es[0] in B[a] and es[-1] in B[b]
    assert L[es[0]] & {a,b} == {b} and L[es[-1]] & {a,b} == {a}
    assert (len(es)-2) % 2 == 1 and all({a,b} <= L[e] for e in es[1:-1])
    singles = {e for e in E if len(L[e] & {a,b}) == 1}
    assert singles == B[a] | B[b]
    def certified(e):
        nbr = {f for f in line(e) & singles if L[e] & {a,b} == L[f] & {a,b}}
        if e in (es[0], es[-1]):
            nbr |= {es[0], es[-1]} - {e}
        return nbr
    assert reached(es[0], certified) == singles
    print("D2", a, b, "edge ids", es, "connected", len(singles))

# D3: U_v=S forces all rows for every global r and every bijection pi.
for i in sorted(Q):
    S = Q-{i}
    W = {v for v in V if inc[v] & B[i] and inc[v] - B[i]}
    assert len(W) == 6
    for v in W:
        outside = inc[v] - B[i]
        assert len(outside) == 2 and S & set.union(*(L[e] for e in outside)) == S
    slots = sum(len(inc[v] - B[i]) for v in W)
    assert len(W) > 2 and slots > 3
    print("D3", i, "one forced group", sorted(W), "outside incidences", slots)
print("PASS: list-colourable; K, D1, D2 and D3 all fail")

# Optional second construction. Only positive SAT models are used.
if "--sat" in sys.argv:
    from pysat.solvers import Solver
    for kind, lists in [("ordinary", ordinary), ("list", L)]:
        x = {(e, c): 4*(e-1)+c for e in E for c in lists[e]}
        with Solver(name="m22") as solver:
            for e in E:
                solver.add_clause([x[e,c] for c in sorted(lists[e])])
                for c, d in combinations(sorted(lists[e]), 2):
                    solver.add_clause([-x[e,c], -x[e,d]])
            for edges in inc.values():
                for e, f in combinations(sorted(edges), 2):
                    for c in lists[e] & lists[f]:
                        solver.add_clause([-x[e,c], -x[f,c]])
            assert solver.solve()
            positive = {z for z in solver.get_model() if z > 0}
            chosen = {e: c for (e,c), var in x.items() if var in positive}
            colour_check(chosen, lists)
            print("SAT", kind, "".join(str(chosen[e]) for e in E))
