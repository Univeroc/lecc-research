"""Python 3, stdlib. Place next to the existing check_row_palette.py."""
from collections import Counter, defaultdict
from itertools import combinations, product

P = {3, 4}
Q = {1, 2, 3, 4}
pairs = (Q - P, P)


def compress(S):
    return S - {4} | {3} if 4 in S and 3 not in S else S.copy()


def incidence(E, edges):
    inc = defaultdict(list)
    for i in sorted(edges):
        u, v = E[i]
        assert u != v
        inc[u].append(i)
        inc[v].append(i)
    return inc


def parts(E, edges):
    """Decompose degree <= 2 into ordered components; parallel edges have IDs."""
    inc = incidence(E, edges)
    assert all(len(ss) <= 2 for ss in inc.values())
    left = set(edges)
    for start in sorted(inc, key=lambda v: (len(inc[v]), v)):
        vs, es = [start], []
        while True:
            opts = left.intersection(inc[vs[-1]])
            if not opts:
                break
            i = min(opts)
            left.remove(i)
            es.append(i)
            vs.append(sum(E[i]) - vs[-1])
        if es:
            yield vs, es
    assert not left


def J(E, L):
    return sum(L[i] != L[j] for ss in incidence(E, range(len(E))).values()
               for i, j in combinations(ss, 2))


def check(E, L, z):
    assert len(z) == len(L) == len(E)
    assert all(x in S for x, S in zip(z, L))
    assert all(len({z[i] for i in es}) == len(es)
               for es in incidence(E, range(len(E))).values())


def read_back(E, L, new):
    """No old solution is supplied."""
    check(E, [compress(s) for s in L], new)
    z = list(new)
    stats = []
    for vs, es in parts(E, [i for i, c in enumerate(new) if c in P]):
        flip = any(z[i] not in L[i] for i in es)
        if flip:
            for i in es:
                z[i] = 7 - z[i]
        stats.append((len(es), sum(len(L[i] & P) == 1 for i in es), flip))
    check(E, L, z)
    return z, stats


def solve_groups(E, m, group):
    """Direct alternating test on a fully specified grouping, independent of CNF."""
    z = [0] * len(E)
    for g in (0, 1):
        S = {i for i in range(len(E)) if group[i] == g}
        if any(len(b) > 2 for b in incidence(E, S).values()):
            return None
        for vs, es in parts(E, S):
            if vs[0] == vs[-1] and len(es) % 2:
                return None
            for first in sorted(pairs[g]):
                colors = [first if k % 2 == 0 else sum(pairs[g]) - first
                          for k in range(len(es))]
                if all(m[i] != c for i, c in zip(es, colors)):
                    for i, c in zip(es, colors):
                        z[i] = c
                    break
            else:
                return None
    check(E, [Q - {c} for c in m], z)
    return z


def formula(E, m, fixed):
    """fixed maps edge IDs to group 0 or 1. Other edges must form a matching."""
    I = set(range(len(E)))
    H = I - set(fixed)
    assert all(len(b) == 1 for b in incidence(E, H).values())
    base = dict(fixed)
    pref = [int(c not in P) for c in m]
    deg = [Counter(v for i, h in fixed.items() if h == g for v in E[i])
           for g in (0, 1)]
    if any(n > 2 for d in deg for n in d.values()):
        return None, set(), [()]
    free = set()
    for i in sorted(H):
        poss = [g for g in (0, 1) if all(deg[g][v] < 2 for v in E[i])]
        if not poss:
            return None, set(), [()]
        if len(poss) == 2:
            free.add(i)
            base[i] = pref[i]
        else:
            base[i] = poss[0]
    clauses = []
    new_m = [4 if c == 3 else c for c in m]

    # Compare omissions: equality and parity are unchanged under complement.
    def pin(i, k, cond):
        return k, cond, (m[i], new_m[i])

    for g in (0, 1):
        ends = {v: i for i in free if base[i] != g for v in E[i]}
        for vs, es in parts(E, {i for i in I if base[i] == g}):
            n = len(es)
            cycle = vs[0] == vs[-1]
            marks = []
            if vs[0] in ends:
                e = ends[vs[0]]
                marks.append(pin(e, -1, -(e+1)))
            for k, i in enumerate(es):
                if pref[i] != g:
                    marks.append(pin(i, k, None))
            if vs[-1] in ends:
                e = ends[vs[-1]]
                marks.append(pin(e, n, -(e+1)))
            if cycle:
                assert vs[0] not in ends
                if not marks:
                    if n % 2:
                        clauses.append(tuple(i+1 for i in es if i in free))
                    continue
                k, _, pair = marks[0]
                marks.append((k+n, None, pair))
            for (s, a, u), (t, b, v) in zip(marks, marks[1:]):
                if any((x != y) != bool((t-s) % 2) for x, y in zip(u, v)):
                    terms = {k for k in (a, b) if k is not None}
                    terms.update(es[j % n]+1 for j in range(s+1, t) if es[j % n] in free)
                    clauses.append(tuple(sorted(terms)))
    count = Counter(x for clause in clauses for x in clause)
    assert all(count[i+1] <= 1 and count[-i-1] <= 2 for i in free)
    return base, free, clauses


def hall(clauses):
    """Sufficient only. Pure/unit simplification, then distinct representatives."""
    pending, chosen = list(clauses), set()
    while pending:
        if () in pending:
            return None
        names = set().union(*pending)
        x = next((c[0] for c in pending if len(c) == 1), None)
        if x is None:
            x = next((a for a in sorted(names) if -a not in names), None)
        if x is None:
            break
        chosen.add(x)
        pending = [tuple(y for y in c if y != -x) for c in pending if x not in c]
    owner = {}
    def place(i, seen):
        for x in pending[i]:
            y = abs(x)
            if y in seen:
                continue
            seen.add(y)
            if y not in owner or place(owner[y], seen):
                owner[y] = i
                return True
        return False
    for i in range(len(pending)):
        if not place(i, set()):
            return None
    for y, i in owner.items():
        chosen.add(y if y in pending[i] else -y)
    assert not any(-x in chosen for x in chosen)
    assert all(chosen.intersection(c) for c in clauses)
    return {x-1 for x in chosen if x > 0}


def construct(E, m, fixed):
    base, free, clauses = formula(E, m, fixed)
    switches = hall(clauses)
    if switches is None:
        return None
    group = [base[i] ^ int(i in switches) for i in range(len(E))]
    z = solve_groups(E, [4 if c == 3 else c for c in m], group)
    assert z is not None
    old, stats = read_back(E, [Q - {c} for c in m], z)
    return len(free), clauses, switches, z, old, stats


def family(q, t):
    # The generator also returns a complete colouring. Discard it immediately.
    import check_row_palette as row
    g, unused, tables = row.example(q, t)
    del unused
    E = list(g)
    L = [tables[e] for e in E]
    rows = list(g.values())
    n = 3*q*t
    F = set()
    for j in range(n):
        block = set(range(3*n + 6*j, 3*n + 6*j + 6))
        freq = Counter(v for e in E if block.intersection(e) for v in e if v not in block)
        p, = [x for x, f in freq.items() if f == 3]
        block.add(p)
        ports = [i for i, e in enumerate(E) if len(set(e) & block) == 1]
        assert len(ports) == 3 and all(L[i] == L[ports[0]] for i in ports)
        special = [i for i, e in enumerate(E) if set(e) <= block and L[i] != L[ports[0]]]
        assert len(special) == 3
        F.update(special)
    assert len(F) == 3*n and all(len(b) == 1 for b in incidence(E, F).values())
    return E, rows, L, F


def exterior(rows, tables, F):
    return [None if i in F else r if r in tables[i] else 4 for i, r in enumerate(rows)]


def family_test(q, t):
    E, rows, L, F = family(q, t)
    R = [L, [compress(s) for s in L]]
    z = [exterior(rows, T, F) for T in R]
    inc = incidence(E, range(len(E)))
    for i in sorted(F):
        others = set().union(*(inc[v] for v in E[i])) - {i}
        res = [T[i] - {w[j] for j in others} for T, w in zip(R, z)]
        assert res[0] and res[1] and res[0] - P == res[1] - P
        z[0][i], z[1][i] = min((x, y) for x, y in product(*res) if x == y or {x, y} == P)
    for T, w in zip(R, z):
        check(E, T, w)
    assert all(x == y or {x, y} == P for x, y in zip(*z))
    old, stats = read_back(E, L, z[1])
    assert all({c for c, h in zip(old, rows) if h == r} == set(range(1, q+1))
               for r in (1, 2, 3))
    j0, j1 = (J(E, T) for T in R)
    assert j0 - j1 >= 24*t
    print("q,t,V,E,F,J0,J1,flips,changed,multiple pins flipped:",
          q, t, len(inc), len(E), len(F), j0, j1, sum(b for _, _, b in stats),
          sum(k for k, _, b in stats if b), sum(b and s >= 2 for _, s, b in stats))


def row_formula_test():
    E, rows, L, F = family(4, 1)
    m = [next(iter(Q - s)) for s in L]
    inc = incidence(E, range(len(E)))
    # Determine only the colour pairs outside row 2, without solving either list instance.
    fixed = {}
    for i, r in enumerate(rows):
        if r == 2:
            continue
        g = int(r == 3 or r not in L[i])
        if i in F:
            ns = set().union(*(inc[v] for v in E[i])) - {i}
            d, = {m[j] for j in ns}
            if d <= 2:
                g = 0
        fixed[i] = g
    free, clauses, switch, new, old, stats = construct(E, m, fixed)
    assert all({c for c, j in zip(old, rows) if j == r} == Q for r in (1, 2, 3))
    assert any(s >= 3 and w for _, s, w in stats)
    print("row 2: optional, clauses, switches (0-based), flipped (length, pins):",
          free, len(clauses), sorted(switch), [(n, s) for n, s, b in stats if b])


def cube():
    E = [(j+i, j+(i+1) % 4) for j in (0, 4) for i in range(4)] + [(i, i+4) for i in range(4)]
    m = [2, 4, 4, 3, 3, 2, 2, 1, 2, 3, 1, 2]
    fixed = {i: (i % 2) ^ (i // 4) for i in range(8)}
    free, K, xs, new, old, stats = construct(E, m, fixed)
    assert free == 4 and xs == {10} and (5, 2, True) in stats
    print("cube: clauses, new, old:", K, ''.join(map(str, new)), ''.join(map(str, old)))


def exhaustive():
    # Independent per-group check, enumerating *all* assignments on H.
    cases = [
        ([(0, 1), (0, 1)], {0}),
        ([(0, 1), (1, 2), (2, 0)], {0}),
        ([(0, 1), (1, 2), (2, 3), (3, 0)], {0, 2}),
        ([(0, 1), (1, 2), (2, 0), (2, 3)], {0, 3}),
    ]
    checks, ok, rejected = 0, 0, 0
    for E, H in cases:
        ids = sorted(set(range(len(E))) - H)
        for m in product(range(1, 5), repeat=len(E)):
            other = [4 if c == 3 else c for c in m]
            for b in product((0, 1), repeat=len(ids)):
                fixed = dict(zip(ids, b))
                base, free, K = formula(E, m, fixed)
                any_ok = False
                for a in product((0, 1), repeat=len(H)):
                    c = {**fixed, **dict(zip(sorted(H), a))}
                    direct = all(solve_groups(E, w, c) is not None for w in [m, other])
                    if base is None:
                        pred = False
                    else:
                        switches = {i+1 for i in free if base[i] != c[i]}
                        pred = all(c[i] == base[i] for i in H - free) and all(
                            any((abs(x) in switches) == (x > 0) for x in clause) for clause in K)
                    assert direct == pred, (E, m, fixed, c, base, K)
                    any_ok |= direct
                    checks += 1
                    ok += int(direct)
                if hall(K) is not None:
                    assert any_ok and construct(E, m, fixed) is not None
                else:
                    rejected += 1
    print("direct checks, compatible, simplifier/matching refusals:", checks, ok, rejected)


def pole_check():
    # Same port colour on all four tips of the Petersen four-pole.
    # The remaining 8-cycle is checked together with the port edges and two chords.
    ring = [1, 2, 7, 9, 4, 3, 8, 6]
    E = list(zip(ring, ring[1:] + ring[:1])) + [(2, 3), (9, 6)] + [
        (v, 10+i) for i, v in enumerate((1, 4, 7, 8))]
    n = 0
    for S in map(set, combinations(range(1, 7), 3)):
        T = compress(S)
        for a, b in product(S, T):
            if a != b and {a, b} != P:
                continue
            def words(R, c):
                x, y = sorted(R - {c})
                return [[x, y] * 4 + [c] * 6, [y, x] * 4 + [c] * 6]
            u, v = next((u, v) for u, v in product(words(S, a), words(T, b))
                        if all(x == y or {x, y} == P for x, y in zip(u, v)))
            check(E, [S]*len(E), u)
            check(E, [T]*len(E), v)
            n += 1
    print("four-pole paired cases:", n)


def witness():
    A = []
    for i in range(4):
        p, q = 6*i, 24+i
        A += [(p+1,p+2), (p+3,p+4), (p+5,q), (q,p)]
    B = [(0,7),(1,9),(2,6),(3,8),(4,16),(5,22),(10,17),(11,23),
         (12,19),(13,21),(14,18),(15,20)]
    M = [(2*i,2*i+1) for i in range(12)] + [(24,25),(26,27)]
    E = A + B + M
    fixed = {i:int(i >= 16) for i in range(28)}
    m = [3]*16 + [1,2]*6 + [4,4,4,3,3,4,4,4,3,3,3,3] + [1,2]
    return E, m, fixed


def test_witness():
    E, m, fixed = witness()
    inc = incidence(E, range(42))
    assert len(inc) == 28 and all(len(es) == 3 for es in inc.values())
    assert len({tuple(sorted(e)) for e in E}) == 42
    (vs, es), = parts(E, fixed)
    assert len(es) == 28 and vs[0] == vs[-1] and len(set(vs)) == 28
    # Every cut of size <= 3 isolates a vertex. Check small edge deletions only.
    def reach(removed, start):
        found, stack = {start}, [start]
        while stack:
            v = stack.pop()
            for i in inc[v]:
                if i not in removed:
                    u = sum(E[i]) - v
                    if u not in found:
                        found.add(u)
                        stack.append(u)
        return found
    for k in (1, 2, 3):
        for X in combinations(range(42), k):
            s = reach(X, 0)
            if len(s) < 28:
                assert k == 3 and len(s) in (1, 27)
                if len(s) == 1:
                    assert len(reach(X, 1)) == 27
    adj = {v: {sum(E[i])-v for i in es} for v, es in inc.items()}
    for v, w in combinations(adj, 2):
        assert len(adj[v] & adj[w]) <= (0 if w in adj[v] else 1)
    path = [0, 1, 9, 8, 7, 0]
    assert all(b in adj[a] for a, b in zip(path, path[1:]))
    base, free, K = formula(E, m, fixed)
    assert len(free) == 12 and Counter(map(len, K)) == {3:4, 2:12}
    for assignment in product((0, 1), repeat=12):
        group = [base[i] ^ (assignment[i-28] if i in free else 0) for i in range(42)]
        assert solve_groups(E, m, group) is None
    fixed[0] = 1
    free_count, _, chosen, z, old, stats = construct(E, m, fixed)
    assert free_count == 10 and chosen == {31, 36, 37}
    assert sum(s for _, _, s in stats) == 3
    L = [Q - {c} for c in m]
    assert (J(E, L), J(E, [compress(s) for s in L])) == (68, 56)
    print("28 vertices: 4096 assignments excluded; after changing edge 0:")
    for word in (m, z, old):
        print(''.join(map(str, word)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by running without -O")
    exhaustive()
    cube()
    test_witness()
    pole_check()
    family_test(4, 1)
    family_test(5, 2)
    row_formula_test()
    print("OK")
