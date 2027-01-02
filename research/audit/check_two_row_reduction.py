"""Construct the smaller LECC instance and lift ANY solution. Python 3.10+.

Vertices, ordinary ranks, true colours and edge IDs are integers. Edge IDs
are list positions, including for parallel edges. T is {edge_id: true_name}.
reduce_instance(k, edges, T) returns an object with .smaller and .lift(phi).
The small backtracker and examples at the bottom are tests only.
"""
from collections import defaultdict, Counter
from dataclasses import dataclass
from itertools import combinations, product


def check(b, msg):
    if not b:
        raise ValueError(msg)


@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    row: int
    L: frozenset

    def __post_init__(self):
        object.__setattr__(self, "L", frozenset(self.L))

    def ends(self):
        return self.u, self.v

    def other(self, v):
        check(v in self.ends(), "wrong incidence")
        return self.v if v == self.u else self.u


def validate(k, E, phi=None):
    used = defaultdict(set)
    if phi is not None:
        check(len(phi) == len(E), "wrong solution size")
    for i, e in enumerate(E):
        check(e.u != e.v and len(e.L) == k and 0 <= e.row < k, "bad edge")
        a = e.row if phi is None else phi[i]
        check(phi is None or a in e.L, "colour outside list")
        for v in e.ends():
            check(a not in used[v], "improper colouring")
            used[v].add(a)


def measure(E):
    names = defaultdict(set)
    for e in E:
        for v in e.ends():
            names[v].update(e.L)
    return len(E), sum(map(len, names.values()))


def forbidden(A, mid, B):
    bad = set()
    for a in A:
        cur = {a}
        for D in mid:
            cur = D - cur if len(cur) == 1 else D
        if len(cur) == 1:
            for b in cur & B:
                bad.add((a, b))
    return bad


def fill_path(ds, cycle):
    """Independent DP with back pointers, allowing prescribed singleton ends."""
    for a in sorted(ds[0]):
        prev = [{a: None}]
        for D in ds[1:]:
            choices = {}
            for x in sorted(D):
                for y in prev[-1]:
                    if x != y:
                        choices[x] = y
                        break
            prev.append(choices)
        for last in prev[-1]:
            if cycle and last == a:
                continue
            seq = [last]
            for table in reversed(prev[1:]):
                seq.append(table[seq[-1]])
            return seq[::-1]
    raise ValueError("no path extension")


class Reduction:
    def __init__(self, k, E, T, boxes=None):
        # In the extended theorem, boxes maps all ports of each chosen
        # path to proposed sets. The other paired paths use ordinary gadgets.
        # {} turns on exact checks for components with no ports.
        exact = boxes is not None
        self.boxes = {i: frozenset(X) for i, X in (boxes or {}).items()}
        self.groups = defaultdict(list)
        self.k, self.E, self.T = k, tuple(E), dict(T)
        validate(k, self.E)
        E, T = self.E, self.T
        check(k >= 3 and T and set(T) <= set(range(len(E))), "bad k or T")
        taken = defaultdict(set)
        for i, a in T.items():
            check(a in E[i].L, "illegal precolour")
            for v in E[i].ends():
                check(a not in taken[v], "improper precolour")
                taken[v].add(a)
        self.P = P = set(taken)
        check(all(len(taken[v]) == k-2 for v in P), "wrong T degree")
        self.smaller, self.keep, self.parts = [], [], []
        self.port, self.D, self.stats = {}, {}, Counter()
        self.vertex = max(v for e in E for v in e.ends()) + 1
        self.colour = max(a for e in E for a in e.L) + 1
        inc = defaultdict(list)
        for i, e in enumerate(E):
            if i in T:
                continue
            inside = P.intersection(e.ends())
            if not inside:
                self.keep.append((i, self.add(e), e.L))
                continue
            self.D[i] = d = e.L - taken[e.u] - taken[e.v]
            check(d and (exact or len(d) >= 2), "internal list too short")
            if len(inside) == 1:
                check(d == e.L or i in self.boxes, "damaged port")
                self.port[i] = e.other(next(iter(inside)))
            for v in inside:
                inc[v].append(i)
        check(set(self.boxes) <= set(self.port), "unknown box port")
        for i, X in self.boxes.items():
            check(X and X <= self.D[i], "bad port set")
            self.groups[self.port[i]].append(i)
        degree = Counter(v for e in E for v in e.ends())
        for z, ids in self.groups.items():
            other = degree[z]-len(ids)
            for size in range(1, len(ids)+1):
                for J in combinations(ids, size):
                    union = set().union(*(self.boxes[i] for i in J))
                    check(len(union) >= other+size, "exterior Hall bound")
        # Split exterior incidences into private leaves. Walk from either end
        # of each open path first, then from an arbitrary edge of each cycle.
        starts = [(i, z) for i, z in self.port.items()]
        starts += [(ids[0], v) for v, ids in inc.items() if len(ids) == 1]
        starts += [(i, E[i].u) for i in self.D]
        left = set(self.D)
        for i, v in starts:
            if i not in left:
                continue
            cycle = v in P and len(inc[v]) == 2
            part = []
            while i in left:
                left.remove(i)
                part.append(i)
                v = E[i].other(v)
                if v not in P or len(inc[v]) < 2:
                    break
                s, t = inc[v]
                i = t if s == i else s
            self.parts.append((part, cycle))
            ports = [j for j in part if j in self.port]
            if any(j in self.boxes for j in ports):
                check(all(j in self.boxes for j in ports), "partial box")
                for vals in product(*(sorted(self.boxes[j]) for j in ports)):
                    fixed = dict(zip(ports, vals))
                    fill_path([{fixed[j]} if j in fixed else self.D[j]
                               for j in part], False)
                self.stats["box"] += 1
            elif exact and not ports:
                fill_path([self.D[j] for j in part], cycle)
                self.stats["closed"] += 1
            elif any(len(self.D[j]) < 2 for j in part):
                raise ValueError("singleton needs a box")
            elif cycle:
                check(len(part) % 2 == 0 or len(self.D[part[0]]) > 2 or
                      any(self.D[j] != self.D[part[0]] for j in part),
                      "uniform binary odd cycle")
                self.stats["cycle"] += 1
            elif len(part) >= 2 and part[0] in self.port and part[-1] in self.port:
                self.pair(part)
            else:
                self.stats["open"] += 1
        check(not left, "unvisited edge")
        validate(k, self.smaller)
        check(measure(self.smaller) < measure(E), "no strict descent")

    def add(self, e):
        self.smaller.append(e)
        return len(self.smaller)-1

    def new_vertex(self):
        self.vertex += 1
        return self.vertex-1

    def fresh(self):
        self.colour += 1
        return self.colour-1

    def pair(self, path):
        k = self.k
        i, j = path[0], path[-1]
        z, w = self.port[i], self.port[j]
        r, s = self.E[i].row, self.E[j].row
        A, B = self.D[i], self.D[j]
        def star(X, Y):
            p = self.new_vertex()
            self.keep.append((i, self.add(Edge(z, p, r, X)), A))
            self.keep.append((j, self.add(Edge(w, p, s, Y)), B))

        def join(X):
            h = self.add(Edge(z, w, r, sorted(X)[:k]))
            self.keep.extend([(i, h, A), (j, h, B)])

        if len(path) == 2:
            self.stats["short"] += 1
            star(A, B)
            return
        F = forbidden(A, [self.D[h] for h in path[1:-1]], B)
        if not F:
            self.stats["free"] += 1
            return
        if len(F) == 2:
            diag = all(a == b for a, b in F)
            check(diag == (r != s), "two forbidden pairs and incompatible ranks")
            self.stats["diag" if diag else "cross"] += 1
            if diag:
                star(A, B)
            else:
                join(A)
            return
        check(len(F) == 1, "impossible forbidden set")
        (a, b), = F
        X, Y = A-{a}, B-{b}
        if r != s:
            self.stats["token"] += 1
            t = self.fresh()
            star(X | {t}, Y | {t})
        elif X != Y:
            self.stats["join"] += 1
            join(X | Y)
        else:
            self.stats["bundle" if a != b else "bundle_tokens"] += 1
            t, u = (a, b) if a != b else (self.fresh(), self.fresh())
            p, q = self.new_vertex(), self.new_vertex()
            self.keep.append((i, self.add(Edge(z, p, r, X | {t})), A))
            self.keep.append((j, self.add(Edge(w, q, r, X | {u})), B))
            W = {t, u} | set(sorted(X)[:k-2])
            for h in range(k):
                if h != r:
                    self.add(Edge(p, q, h, W))

    def lift(self, phi):
        validate(self.k, self.smaller, phi)
        sol = self.T.copy()
        used = defaultdict(set)
        for i, h, legal in self.keep:
            if phi[h] in legal:
                sol[i] = phi[h]
                for v in self.E[i].ends():
                    if v not in self.P:
                        check(phi[h] not in used[v], "conflicting reservations")
                        used[v].add(phi[h])
        for i, z in self.port.items():
            if i not in sol and i not in self.boxes:
                sol[i] = min(self.D[i] - used[z])
                used[z].add(sol[i])
        for z, ids in self.groups.items():
            owner = {}

            def place(i, seen):
                for a in sorted(self.boxes[i] - used[z]):
                    if a in seen:
                        continue
                    seen.add(a)
                    if a not in owner or place(owner[a], seen):
                        owner[a] = i
                        return True
                return False

            for i in ids:
                check(place(i, set()), "failed Hall extension")
            sol.update({i: a for a, i in owner.items()})
        for path, cycle in self.parts:
            ds = [{sol[i]} if i in sol else self.D[i] for i in path]
            sol.update(zip(path, fill_path(ds, cycle)))
        out = tuple(sol[i] for i in range(len(self.E)))
        validate(self.k, self.E, out)
        return out


def reduce_instance(k, edges, T, boxes=None):
    return Reduction(k, edges, T, boxes)


def solutions(E, fixed=None):
    """Test oracle only. Enumerate full list solutions by backtracking."""
    used, sol = defaultdict(set), [None] * len(E)
    fixed = fixed or {}

    def rec(i):
        if i == len(E):
            yield tuple(sol)
            return
        e = E[i]
        for a in sorted(e.L - used[e.u] - used[e.v]):
            if i in fixed and a != fixed[i]:
                continue
            sol[i] = a
            used[e.u].add(a)
            used[e.v].add(a)
            yield from rec(i+1)
            used[e.u].remove(a)
            used[e.v].remove(a)
    return rec(0)


def exercise(name, k, E, T, expected, *, all_maps=True, tie=False):
    R = reduce_instance(k, E, T)
    check(Counter(expected) == R.stats, (expected, R.stats))
    n = 0
    for phi in solutions(R.smaller):
        out = R.lift(phi)
        check(all(out[i] == a for i, a in T.items()), "lost precolour")
        check(all(out[i] == phi[h] for i, h, _ in R.keep
                  if i not in R.port), "changed exterior")
        n += 1
        if not all_maps:
            break
    check(n, "no test solution")
    if tie:
        check(len(E) == len(R.smaller) and
              measure(E)[1]-measure(R.smaller)[1] == 2*(k-2), "tie")
    print(name, measure(E), "->", measure(R.smaller), "lifts", n,
          "all" if all_maps else "first")
    return n


def chains(k, specs, exterior=True):
    """Even numbers of internal vertices. Several paths can share BOTH ends.
    Each spec is (left row, other row, left list, internal 2-lists, right list).
    Use only internally odd numbers of middle edges here.
    """
    E, T, p = [], {}, 2
    S = set(range(100, 100+k-2))
    for r, s, A, mid, B in specs:
        check(len(mid) % 2 == 1, "even number of internal vertices required")
        E.append(Edge(0, p, r, A))
        for h, d in enumerate(mid):
            E.append(Edge(p+h, p+h+1, s if h % 2 == 0 else r, S | d))
            if h % 2 == 0:
                for a, t in zip(sorted(S), sorted(set(range(k)) - {r, s})):
                    T[len(E)] = a
                    E.append(Edge(p+h, p+h+1, t, S | d))
        p += len(mid)+1
        E.append(Edge(p-1, 1, r, B))
    if exterior:
        for t in range(k):
            if all(t != spec[0] for spec in specs):
                E.append(Edge(0, 1, t, set(range(k))))
    return E, T


def obstruction():
    """Two passes in one enumeration of a ten-edge wire.

    First ignore the two terminal constraints. No single edge can be selected.
    At a base vertex every incident edge is such a single, so both base
    vertices are uncovered. Then enforce the terminal constraints too.
    """
    Q = set(range(4))
    E = []
    for j, miss in enumerate([3, 2, 1, 0]):
        E.append(Edge(2*j, 2*j+1, 0, Q-{miss}))
        if j < 3:
            for r, d in enumerate([(0, 1), (0, 1), (1, 2)][j], start=1):
                E.append(Edge(2*j+1, 2*j+2, r, Q-{d}))
    validate(3, E)
    choices = {}

    def visit(i):
        if i == len(E):
            def ok(e):
                x, y = choices.get(e.u), choices.get(e.v)
                if (x in e.L and y is None) or (y in e.L and x is None):
                    return False
                if x in e.L and y in e.L and x != y:
                    return False
                return True
            if not all(map(ok, E[1:-1])):
                return 1, 0
            check(not selected.intersection({0, 3, 6, 9}), "selected single")
            return 1, int(bool(choices) and ok(E[0]) and ok(E[-1]))
        cnt, good = visit(i+1)
        e = E[i]
        if e.u not in choices and e.v not in choices:
            for a in e.L:
                selected.add(i)
                choices[e.u] = choices[e.v] = a
                t, g = visit(i+1)
                cnt, good = cnt+t, good+g
                del choices[e.u], choices[e.v]
                selected.remove(i)
        return cnt, good

    selected = set()
    cnt, good = visit(0)
    check(good == 0, "wire admits a nonempty precolouring")
    for a, b in product(E[0].L, E[-1].L):
        sol = next(solutions(E, {0: a, len(E)-1: b}))
        validate(3, E, sol)
    print("wire: partial labelled matchings", cnt, "nonempty passing", good,
          "terminal pairs extend", 9)
    R = reduce_instance(3, E, {1: 3, 4: 3, 7: 0}, {0: E[0].L, 9: E[9].L})
    check(not R.smaller, "wire retained")
    R.lift(())


def lifted_obstruction():
    """K4 with six wires, each of 60 real edges expanded by K3,3 minus one."""
    Q = set(range(4))
    E, T, boxes = [], {}, {}
    used = defaultdict(set)
    for h, (u, v) in enumerate(combinations(range(4), 2)):
        r = (u ^ v) - 1
        s, t = (r+1) % 3, (r+2) % 3
        p = 4+6*h
        xs = [u, *range(p, p+6), v]
        old = [(0, r, 3), (1, s, 0), (1, t, 1), (2, r, 2), (3, s, 0),
               (3, t, 1), (4, r, 1), (5, s, 1), (5, t, 2), (6, r, 0)]
        for j, (pos, row, miss) in enumerate(old):
            a, b, L = xs[pos], xs[pos+1], Q-{miss}
            w = 40+6*(10*h+j)
            chosen = j in (1, 4, 7)
            if j in (0, 9):
                z = u if j == 0 else v
                available = sorted(L-used[z]) or sorted(L)
                c = available[0]
                used[z].add(c)
                boxes[len(E)+(j == 9)] = L-{c}
            else:
                c = {1: 3, 2: 3, 3: 3, 4: 3, 5: 3, 6: 3, 7: 0, 8: 0}[j]
            for x, y, d in [(a, w, 0), (w+3, b, 0)] + [
                (w+i, w+3+l, (i+l) % 3)
                for i, l in product(range(3), repeat=2) if i or l]:
                if d == (0 if chosen else 1):
                    T[len(E)] = c
                E.append(Edge(x, y, (row+d) % 3, L))
    R = reduce_instance(3, E, T, boxes)
    check(not R.smaller and R.stats["box"] == 6, "lifted wire retained")
    R.lift(())
    print("K4 wire lift", len(E), "edges -> 0", R.stats, "verified")


def mixed_hall():
    # One box path cut from each of two independent wires, and a third
    # path compressed to a single shared edge with a two-pair restriction.
    specs = [(0, 1, {0, 1, 2}, [{0, 1}], {0, 1, 2}),
             (1, 2, {0, 1, 3}, [{0, 1}], {0, 1, 3}),
             (2, 0, {0, 1, 4}, [{0, 1}], {0, 1, 4})]
    E, T = chains(3, specs, exterior=False)
    boxes = {4: {0, 3}, 7: {0, 3}, 8: {1, 4}, 11: {1, 4}}
    R = reduce_instance(3, E, T, boxes)
    check(len(R.smaller) == 1 and R.stats == Counter(box=2, cross=1), "mixed")
    results = [R.lift(phi) for phi in solutions(R.smaller)]
    check(len(results) == 3, "mixed solution count")
    print("mixed Hall and direct replacement", len(results), "lifts")


def test():
    # Independent Cartesian enumeration, including empty F, nonbinary
    # interiors, and endpoints with only a partial overlap.
    from itertools import combinations
    full = [set(a) for a in combinations(range(4), 3)]
    small = full + [set(a) for a in combinations(range(4), 2)]
    n = 0
    for m in (1, 2, 3):
        for A, B in product(full, repeat=2):
            for mid in product(small, repeat=m):
                seqs = product(A, *mid, B)
                good = {(q[0], q[-1]) for q in seqs
                        if all(a != b for a, b in zip(q, q[1:]))}
                F = forbidden(A, mid, B)
                check(F == set(product(A, B))-good and len(F) <= 2, "DP mismatch")
                if len(F) == 2:
                    check(all(d == {a for a, b in F} for d in mid) and
                          all((a == b) == (m % 2 == 0) for a, b in F), "binary")
                n += 1
    print("path relations checked against Cartesian enumeration", n)
    a, b, c = {0, 1, 2}, {0, 1, 3}, {0, 2, 3}
    count = 0
    for k in (3, 4, 5, 8):
        D = set(range(k-1))
        E, T = chains(k, [(0, 1, D | {k-1}, [{k-1, k}], D | {k})])
        cnt = exercise("tie-k"+str(k), k, E, T, ["bundle"], tie=True,
                       all_maps=(k <= 4))
        if k <= 4:
            count += cnt
    for label, specs, expected in [
        ("equal bad colours", [(0, 1, b, [{0, 1}, {1, 2}, {2, 0}], b)],
         ["bundle_tokens"]),
        ("shared exterior", [(0, 1, a, [{0, 1}], b),
                             (1, 2, a, [{2, 3}], {0, 3, 4}),
                             (2, 0, a, [{3, 4}], c)], ["cross", "join", "free"]),
        ("two equal-size bundles", [(0, 1, a, [{2, 3}], b),
                                    (1, 0, b, [{1, 2}], c)], ["bundle"]*2)
    ]:
        E, T = chains(3, specs)
        count += exercise(label, 3, E, T, expected)
    # Two length-four paths. Pair their middle vertices by T across paths.
    E, T = [], {}
    for h, B in enumerate([a, b]):
        p = 2+3*h
        for u, v, r, L in [(0, p, h, a), (p, p+1, 1-h, {1, 2, 9}),
                           (p+1, p+2, h, {1, 2, 9}), (p+2, 1, 1-h, B)]:
            E.append(Edge(u, v, r, L))
    for p in range(2, 5):
        T[len(E)] = 9
        E.append(Edge(p, p+3, 2, {0, 1, 9}))
    E.append(Edge(0, 1, 2, c))
    count += exercise("shared and crossed T", 3, E, T, ["diag", "token"])
    # Truncated K3,3. Only edge 01 carries the name 9. Two paths share z=2.
    pairs = [(0, 1, 0), (1, 2, 1), (2, 0, 2), (0, 5, 1), (1, 6, 2),
             (2, 7, 0), (3, 5, 0), (3, 6, 1), (3, 7, 2),
             (4, 5, 2), (4, 6, 0), (4, 7, 1)]
    E = [Edge(u, v, r, {0, 1, 9} if i == 0 else a)
         for i, (u, v, r) in enumerate(pairs)]
    count += exercise("G8", 3, E, {0: 9}, ["short"]*2)
    E = [Edge(0, 1, 0, {0, 1, 9})] + [
        Edge(p, p+2, r, a) for p in range(2) for r in (1, 2)]
    count += exercise("coincident ends", 3, E, {0: 9}, ["short"]*2)
    E = [Edge(0, 1, 0, {0, 1, 9}), Edge(0, 1, 1, {0, 1, 9}),
         Edge(0, 1, 2, {0, 1, 9}), Edge(2, 3, 0, {0, 1, 9}),
         Edge(2, 4, 1, a)]
    count += exercise("parallel cycle and one-ended path", 3, E, {0: 9, 3: 9},
                      ["cycle", "open"])
    # K4 with a damaged port. Forcing the first edge to 0 is impossible.
    E = [Edge(0, 1, 0, a), Edge(0, 2, 1, a), Edge(1, 2, 2, a),
         Edge(0, 3, 2, b), Edge(1, 3, 1, b), Edge(2, 3, 0, {1, 2, 3})]
    validate(3, E, (1, 0, 2, 3, 0, 1))
    check(not any(solutions(E, {0: 0})), "damaged port counterexample")
    try:
        reduce_instance(3, E, {0: 0})
    except ValueError as exc:
        check(str(exc) == "damaged port", exc)
    else:
        raise AssertionError("accepted a damaged port")
    print("exhaustive test lifts", count, "K4 damaged port correctly rejected")
    obstruction()
    lifted_obstruction()
    mixed_hall()


if __name__ == "__main__":
    test()
