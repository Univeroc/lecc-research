"""P0 B=9: find a counterexample to a fixed set of repair rules, then audit it.
Python 3.11.  Default search/audit uses only the standard library.
Add --solvers for independent NetworkX, Z3 and PySAT checks.
"""
from collections import Counter
from itertools import combinations, permutations, product
from time import perf_counter
import sys

P = {1, 2, 3}
X, Y, Z = 3, 1, 2
TESTS = ((0, X), (0, Y), (1, Y), (1, Z), (2, Y), (2, Z))
DIRECT = tuple(p for p in permutations((X, Y, Z)) if p[0] != Z)
N = ((1, 2, 3), (4, 5, 6, 7), (8, 9, 10, 11))
V = range(8)
I = range(1, 12)


def abstract():
    # Restricted template: all x holes in rows 0 and i are on root path i.
    # Word 0 = a missing x in row 0, word i = one in row i.
    cases = []
    for row, col in product(range(3), (X, Y, Z)):
        count = [1 + int(col == X and j == row) for j in range(3)]
        def words(i):
            W = {w for w in permutations([0]*count[0] + [i]*count[i])}
            return sorted(w for w in W if (0, i) in combinations(w, 2)
                          and (i, 0) in combinations(w, 2))
        for w1, w2 in product(words(1), words(2)):
            cases.append((row, col, w1, w2))
    print("extra cells: 9, surviving words:", cases)
    assert cases == [(0, X, (0, 1, 0), (0, 2, 0))]


def matchings(vs):
    if not vs:
        yield ()
        return
    a, *tail = vs
    for j, b in enumerate(tail):
        for rest in matchings(tail[:j] + tail[j+1:]):
            yield ((a, b),) + rest


def walk(E, ids, end):
    """Start at 0, end at 1 for a path or at 0 for a cycle."""
    left, v, seq = set(ids), 0, []
    while True:
        j = min(j for j in left if v in E[j])
        seq.append(j)
        left.remove(j)
        v = sum(E[j]) - v
        if v == end:
            return tuple(seq)


def ordinary(E):
    """Count ordinary proper 3-edge colourings fixing edge 0 to 0 and 4 to 1."""
    used = [set() for _ in V]
    def visit(j):
        if j == 12:
            return 1
        a, b = E[j]
        total = 0
        for q in ((0,) if j == 0 else (1,) if j == 4 else range(3)):
            if q not in used[a] | used[b]:
                used[a].add(q)
                used[b].add(q)
                total += visit(j + 1)
                used[a].remove(q)
                used[b].remove(q)
        return total
    return visit(0)


def fixed(L, t, outside=4):
    i, c = t
    return {j: c if c in L[j] else outside for j in N[i]}


def residual(E, L, F, bans):
    unavailable = [set() for _ in V]
    for v, c in bans:
        unavailable[v].add(c)
    for j, c in F.items():
        for v in E[j]:
            if c in unavailable[v]:
                return None
            unavailable[v].add(c)
    return {j: L[j] - unavailable[a] - unavailable[b]
            for j, (a, b) in enumerate(E) if j and j not in F}


def transfer(R, path, cycle):
    """Count exact completions, including the last-first inequality on cycles."""
    if R is None:
        return 0
    A = Counter((c, c) for c in R[path[0]])
    for j in path[1:]:
        B = Counter()
        for (a, b), mult in A.items():
            for c in R[j] - {b}:
                B[a, c] += mult
        A = B
    return sum(num for (a, b), num in A.items() if not cycle or a != b)


def counts(E, L, paths, i, F):
    # Each complement in the selected graph is one cycle or one path.
    bans = ((), ((0, X),), ((1, X),), ((0, Y), (1, Y)))
    return tuple(transfer(residual(E, L, F, B), paths[i], i == 0) for B in bans)


def check_spare_colour():
    # Standalone cycles, edge 0 and the last edge meet at the tested vertex.
    # Only a finite stress test. The arbitrary-size argument is in the report.
    for size, lengths in ((4, (2, 4, 6)), (5, (2, 4))):
        triples = [set(t) for t in combinations(range(1, size+1), 3)]
        total, positive = 0, 0
        for n in lengths:
            for L in product(triples, repeat=n):
                if sum(Z not in Q for Q in L) < 2:
                    continue
                R = [Q - {Z} for Q in L]
                R[0] -= {X}
                R[-1] -= {X}
                local = len(R[0] | R[-1]) >= 2
                assert local == bool(transfer(R, range(n), True))
                total += 1
                positive += local
        print("cycle tests (palette, total, escape):", size, total, positive)


def collisions(E, L, p):
    bad = [j for j in I if p[j//4] not in L[j]]
    return [v for v in V if sum(v in E[j] for j in bad) >= 2]


def search():
    stats = Counter()
    hist = Counter()
    for M2 in matchings(list(V)):
        stats["M2"] += 1
        E = ((0, 1), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6), (7, 0)) + M2
        paths = tuple(walk(E, set(I) - set(N[i]), int(i != 0)) for i in range(3))
        if tuple(map(len, paths)) != (8, 7, 7):
            continue
        stats["Hamilton"] += 1
        if ordinary(E) != 1:
            continue
        stats["unique"] += 1
        for pair in combinations(N[0], 2):
            b, = set(N[0]) - set(pair)
            def row(i):
                p = paths[3-i]  # root path in M0 union Mi
                lo, hi = sorted(map(p.index, pair))
                for d, e, f in permutations(N[i], 3):
                    if lo < p.index(d) < hi:
                        yield d, e, f
            for A, B in product(row(1), row(2)):
                stats["placements"] += 1
                miss = [4]*12
                for j, c in zip(pair + (b,) + A + B, (X, X, Y, X, Y, Z, X, Y, Z)):
                    miss[j] = c
                L = [set()] + [P | {4} for _ in I]
                for j in I:
                    L[j].remove(miss[j])
                if not all(collisions(E, L, p) for p in DIRECT):
                    continue
                stats["direct_blocked"] += 1
                def simple(i, c):
                    virtual = ((0, c), (1, c)) if i == 0 else ()
                    R = residual(E, L, fixed(L, (i, c)), virtual)
                    return min(map(len, R.values())) >= 2
                if any(simple(*t) for t in TESTS):
                    continue
                stats["threshold_blocked"] += 1
                failures = sum(not any(counts(E, L, paths, t[0], fixed(L, t))[1:])
                               for t in TESTS)
                hist[failures] += 1
                if failures == 6:
                    print("prefix:", dict(stats), "blocked histogram:", dict(sorted(hist.items())))
                    return E, L, paths
    raise AssertionError("no witness")


def audit(E, L, paths):
    print("E:", E)
    print("lists:", *(''.join(map(str, sorted(L[j]))) for j in I))
    assert len(set(tuple(sorted(e)) for e in E)) == 12
    assert all(a != b for a, b in E) and all(sum(v in e for e in E) == 3 for v in V)
    assert sum(len(L[j]-P) for j in I) == 9
    assert all(len(L[j]) == 3 for j in I)
    for i in (1, 2):
        p = paths[3-i]
        holes = [k for k, j in enumerate(p, 1) if X not in L[j]]
        print("P", i, p, "x holes:", holes)
        assert [k % 2 for k in holes] == [0, 1, 0]
    print("direct collisions:", [(p, collisions(E, L, p)) for p in DIRECT])
    at = [[j for j in I if v in E[j]] for v in V]
    # Independent check: no path reductions, no virtual colours, no SAT.
    sols = {}
    for g in product(*(sorted(L[j]) for j in I)):
        if all(len({g[j-1] for j in A}) == len(A) for A in at):
            u, v = ({g[j-1] for j in A} for A in at[:2])
            sols[g] = (X not in u, X not in v, Y not in (u | v))
    esc = {g for g in sols if any(sols[g])}
    print("grid, legal, escape:", 3**11, len(sols), len(esc))
    print("escape bits:", sorted(Counter(sols.values()).items()))
    assert (len(sols), len(esc)) == (120, 70)
    def select(F):
        return {g for g in sols if all(g[j-1] == c for j, c in F.items())}
    for t in TESTS:
        i, c = t
        F = fixed(L, t)
        A = select(F)
        cnt = counts(E, L, paths, i, F)
        assert cnt == (len(A), 0, 0, 0) and not A & esc
        # Modified rule: keep all allowed c edges, let defects use their whole lists.
        J = [j for j in N[i] if c not in L[j]]
        flex = 0
        for values in product(*(sorted(L[j]) for j in J)):
            D = F | dict(zip(J, values))
            can = any(counts(E, L, paths, i, D)[1:])
            assert can == bool(select(D) & esc)
            flex += can
        print(t, "exact:", cnt, "flexible choices:", flex, "/", 3**len(J))
    witness = tuple(map(int, "11232332444"))
    assert witness in esc and sols[witness][2]
    assert all(witness[j-1] == 1 for j in (1, 2)) and witness[2] == 2
    print("witness:", witness, "alternate z=4, (0,1) escapes:",
          len(select(fixed(L, (0, 1), outside=2)) & esc))
    all_z = fixed(L, (0, Z))
    assert all(q == Z for q in all_z.values())
    zsol = select(all_z)
    assert counts(E, L, paths, 0, all_z) == (8, 1, 1, 0)
    print("N0=2:", len(zsol), "escapes:", sorted(zsol & esc))
    return sols


def solvers(E, L, sols):
    from importlib.metadata import version
    import networkx as nx
    import z3
    from pysat.solvers import Solver
    print("versions:", *(version(p) for p in ("networkx", "z3-solver", "python-sat")))
    H = nx.Graph(E)
    assert nx.is_connected(H) and H.number_of_edges() == 12
    assert nx.is_regular(H) and H.degree[0] == 3
    s = z3.Solver()
    a = z3.IntVector("row", 12)
    for h in a:
        s.add(0 <= h, h < 3)
    for v in V:
        s.add(z3.Distinct([a[j] for j, e in enumerate(E) if v in e]))
    factors = set()
    while True:
        result = s.check()
        if result == z3.unsat:
            break
        assert result == z3.sat
        m = s.model()
        rows = tuple(m[h].as_long() for h in a)
        factors.add(rows)
        s.add(z3.Or([h != v for h, v in zip(a, rows)]))
    assert factors == {tuple(p[j//4] for j in range(12)) for p in permutations(range(3))}
    for k, h in combinations(range(3), 2):
        G = nx.Graph([e for j, e in enumerate(E) if j//4 in (k, h)])
        assert nx.is_connected(G) and all(G.degree[v] == 2 for v in V)
    print("Z3 labelled / unordered:", len(factors), len(factors)//6, "three Hamilton cycles")
    # Exactly one allowed colour per edge. Forbid equal colours on incident edges.
    def atom(j, c):
        return 4*(j-1) + c
    with Solver(name="g3") as s:
        for j in I:
            s.add_clause([atom(j, c) for c in sorted(L[j])])
            for c in (P | {4}) - L[j]:
                s.add_clause([-atom(j, c)])
            for c, d in combinations(sorted(L[j]), 2):
                s.add_clause([-atom(j, c), -atom(j, d)])
        for j, k in combinations(I, 2):
            if set(E[j]) & set(E[k]):
                for c in L[j] & L[k]:
                    s.add_clause([-atom(j, c), -atom(k, c)])
        models = set()
        while s.solve():
            M = set(s.get_model())
            g = tuple(next(c for c in L[j] if atom(j, c) in M) for j in I)
            models.add(g)
            s.add_clause([-atom(j, g[j-1]) for j in I])
    assert models == set(sols)
    n = []
    for t in TESTS:
        S = [g for g in models if all(g[j-1] == c for j, c in fixed(L, t).items())]
        assert all(3 in {g[6], g[7]} and 3 in {g[3], g[8]} and
                   1 in {g[6], g[7], g[3], g[8]} for g in S)
        n.append(len(S))
    print("PySAT: identical model sets,", len(models), "fixed completions:", n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    start = perf_counter()
    abstract()
    edges, lists, paths = search()
    solutions = audit(edges, lists, paths)
    check_spare_colour()
    if "--solvers" in sys.argv:
        solvers(edges, lists, solutions)
    print("OK, seconds:", round(perf_counter()-start, 3))
