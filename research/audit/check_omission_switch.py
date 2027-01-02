"""Matching omissions in cubic multigraphs. Python 3.10+, NetworkX.

An ordinary third row C is a matching of F=G-D covering all nonterminals.
Each path of F-C of even positive length has one binary choice of A-gap.
The test is sufficient. Failure never asserts that the lists are bad.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx


def need(p, msg):
    if not p:
        raise ValueError(msg)


def parts(E, ids):
    adj = defaultdict(list)
    for i in sorted(ids):
        for x in E[i]:
            adj[x].append(i)
    need(all(len(t) <= 2 for t in adj.values()), "degree above two")
    starts = sorted(adj, key=lambda x: (len(adj[x]), x))
    left = set(ids)
    for v in starts:
        if not any(i in left for i in adj[v]):
            continue
        vs, es = [v], []
        while True:
            e = next((i for i in adj[vs[-1]] if i in left), None)
            if e is None:
                break
            left.remove(e)
            es.append(e)
            u, w = E[e]
            vs.append(w if vs[-1] == u else u)
        yield vs, es, vs[-1] == vs[0]
    need(not left, "unwalked edge")


def matching(E, ids, vertices, optional=()):
    """Minimize the number of optional vertices used, first cover all others."""
    g = nx.Graph()
    g.add_nodes_from(vertices)
    for i in ids:
        u, v = E[i]
        if u in vertices and v in vertices:
            w = sum(-1 if x in optional else len(vertices)+1 for x in E[i])
            g.add_edge(u, v, weight=w)
    M = nx.max_weight_matching(g)
    got = {x for uv in M for x in uv}
    if set(vertices)-got-set(optional):
        return None
    return len(set(optional)-got)


def sat2(opposite, clauses):
    """Each (x,y) prohibits x and y together. x=y represents a unit clause."""
    g = nx.DiGraph()
    g.add_nodes_from(opposite)
    for x, y in clauses:
        g.add_edge(x, opposite[y])
        g.add_edge(y, opposite[x])
    cond = nx.condensation(g)
    blocks = cond.graph["mapping"]
    order = {b: i for i, b in enumerate(nx.topological_sort(cond))}
    if any(blocks[x] == blocks[y] for x, y in opposite.items()):
        return None
    S = {x for x, y in opposite.items() if order[blocks[x]] > order[blocks[y]]}
    need(not any(x in S and y in S for x, y in clauses), "2SAT result")
    return S


class Test:
    def __init__(self, edges, D, C):
        self.E = E = tuple(edges)
        self.D, self.C = D, C = set(D), set(C)
        self.F = F = set(range(len(E)))-D
        ends = lambda I: {u for i in I for u in E[i]}
        self.V = V = ends(range(len(E)))
        self.T = T = ends(D)
        self.U = U = ends(C)
        need(D <= set(range(len(E))) and C <= F, "edge indices")
        need(all(u != v for u, v in E), "loop")
        need(set(Counter(u for uv in E for u in uv).values()) == {3}, "not cubic")
        need(len(T) == 2*len(D) and len(U) == 2*len(C), "matching")
        need(V-U <= T, "uncovered nonterminal")
        self.mate = {u: v for i in D for u, v in [E[i], E[i][::-1]]}
        self.free = V-U
        self.op = op = {}
        self.routes = []
        for vs, es, circle in parts(E, F-C):
            need(not circle or len(es) % 2 == 0, "odd cycle in F-C")
            if len(es) % 2 == 0 and not circle:
                x, y = vs[0], vs[-1]
                op[x], op[y] = y, x
                self.routes.append((x, es))
            else:
                self.routes.append((None, es))
        self.forbid = [(u, v) for i in D for u, v in [E[i]] if u in op and v in op]
        self.base, self.b = self.orient()
        self.M = matching(E, F, V, T)
        need(self.M is not None, "C covers nonterminals")
        self.bound = min(len(op)//4, self.b+(self.M-len(self.free))//2)

    def orient(self):
        # Each option has its opposite and at most one D-neighbour. A chain
        # may use either of its exposed ends. On a cycle either direction works.
        op, mate = self.op, self.mate
        left, X = set(op), set()
        b = 0
        starts = sorted(op, key=lambda x: (mate[x] in op, mate[x] in self.free, x))
        for x in starts:
            if x not in left:
                continue
            if mate[x] in self.free:
                b += 1
            while x in left:
                X.add(x)
                left.remove(x)
                left.remove(op[x])
                x = mate[op[x]]
        need(not any(self.mate[x] in X for x in X), "double gap")
        need(sum(self.mate[x] in self.free for x in X) == b, "chain accounting")
        return X, b

    def rows(self, X):
        B = set()
        for x, es in self.routes:
            start = 0 if x in X else 1
            B.update(es[start::2])
        A = self.F-self.C-B
        for M in A, B:
            need(len({v for e in M for v in self.E[e]}) == 2*len(M), "row conflict")
        need(self.V-{v for e in A for v in self.E[e]} == X, "wrong gaps")
        return A, B

    def collisions(self, X):
        need(not any(self.mate[x] in X for x in X), "opposite gaps")
        _, B = self.rows(X)
        receivers = {self.mate[x] for x in X}
        return [(vs[0], vs[-1]) for vs, es, cyc in parts(self.E, B | self.C)
                if not cyc and vs[0] in receivers and vs[-1] in receivers]

    def filtered(self):
        # Monotone sound deletion of pairs. Check necessary matching after
        # allowing BOTH parities of a route whose bit is not forced yet.
        Q, op, E = list(self.forbid), self.op, self.E
        for x, y in combinations(sorted(op), 2):
            if op[x] == y:
                continue
            assumed = Q + [(op[x], op[x]), (op[y], op[y])]
            if sat2(op, assumed) is None:
                continue
            possible = set(self.C)
            for t, es in self.routes:
                if t is None:
                    possible.update(es[1::2])
                    continue
                for j, s in enumerate((t, op[t])):
                    if sat2(op, assumed + [(op[s], op[s])]) is not None:
                        possible.update(es[j::2])
            flip = self.U ^ {self.mate[x], self.mate[y]}
            if matching(E, possible, flip) is not None:
                Q.append((x, y))
        X = sat2(op, Q)
        if X is not None:
            need(not self.collisions(X), "unsafe certificate")
        return X, Q

    def paint(self, X, L, a):
        """Construct an actual partial solution losing one D edge per collision."""
        E = self.E
        need(all(len(t) == 3 and ((a not in t) == (i in self.D))
                 for i, t in enumerate(L)), "wrong omitted lists")
        A, B = self.rows(X)
        skip = {v for _, v in self.collisions(X)}
        D_at = {v: i for i in self.D for v in E[i]}
        active = {self.mate[x]: x for x in X if self.mate[x] not in skip}
        H = B | self.C
        K = {i: set(L[i])-{a} for i in H}
        sol = {i: a for i in A}
        paths, out, W = [], {}, {}
        for vs, es, circle in parts(E, H):
            if circle:
                j = next((j for j in range(len(es)) if K[es[j]] != K[es[j-1]]), 0)
                es = es[j:]+es[:j]
                sol[es[0]] = min(K[es[0]]-K[es[-1]] or K[es[0]])
                for i, p in zip(es[1:], es):
                    sol[i] = min(K[i]-{sol[p]})
                need(sol[es[0]] != sol[es[-1]], "cycle failed")
                for j, v in enumerate(vs[:-1]):
                    # Keep the original cyclic order of vertices for lookup.
                    if v in X:
                        W[v] = {sol[i] for i in es if v in E[i]}
                continue
            if vs[-1] in active:
                vs, es = vs[::-1], es[::-1]
            need(vs[-1] not in active, "two starts")
            for j, v in enumerate(vs[:-1]):
                out[v] = es[j]
            paths.append((vs, es))
        for y, x in active.items():
            protected = W[x] if x in W else K[out[x]]
            e = out[y]
            sol[e] = next(t for t in sorted(K[e]) if protected | {t} != set(L[D_at[x]]))
        for vs, es in paths:
            sol.setdefault(es[0], min(K[es[0]]))
            for j in range(1, len(es)):
                x, e, prev = vs[j], es[j], sol[es[j-1]]
                choices = K[e]-{prev}
                if x in X and self.mate[x] in active:
                    t = sol[out[self.mate[x]]]
                    choices = {b for b in choices if {prev, b, t} != set(L[D_at[x]])}
                sol[e] = min(choices)
        for i in self.D:
            if any(v in skip for v in E[i]):
                continue
            used = {v for j, v in sol.items() if set(E[j]).intersection(E[i])}
            sol[i] = min(set(L[i])-used)
        need(set(range(len(E)))-set(sol) == {D_at[y] for y in skip}, "unplanned loss")
        seen = defaultdict(set)
        for i, b in sol.items():
            need(b in L[i], "out of list")
            for v in E[i]:
                need(b not in seen[v], "improper colour")
                seen[v].add(b)
        return sol


def check_lists(t, X):
    L = [({1, 2, 3} if i in t.D else {0, 1, 2})
         for i in range(len(t.E))]
    n = len(t.E)-len(t.collisions(X))
    for scheme in [L, [({1, 2, 3, 4}-{i % 4+1} if i in t.D
                       else {0, i % 3+1, i % 3+2}) for i in range(len(t.E))]]:
        need(len(t.paint(X, scheme, 0)) == n, "wrong deficit")


def one_shore(n):
    need(n >= 4 and n % 2 == 0, "n")
    E, D, rows = [], set(), [set(), set(), set()]
    for i, s in product(range(n), range(3)):
        y = 2*n + 3*i + s
        rows[s].add(len(E))
        E.append((i, y))
        rows[(s+1) % 3].add(len(E))
        E.append((n+(i+s) % n, y))
        if i % 2 == 0:
            rows[(s+2) % 3].add(len(E))
            D.add(len(E))
            E.append((y, y+3))
    for C in rows:
        t = Test(E, D, C-D)
        need(t.M == n == len(t.free) == len(t.base), "imbalance")
        need(t.b == t.bound == 0 and not t.collisions(t.base), "one shore")
        check_lists(t, t.base)
    print("one shore", n, "terminals", 3*n, "three C rows passed")


def check_previous():
    # Use only the old graph and D as input. Enumerate C by matchings,
    # independently of the older complete-labelled-colouring enumeration.
    from check_omitted_third_row import E, D
    T = {v for i in D for v in E[i]}
    V = {v for e in E for v in e}
    F = set(range(len(E)))-D
    def visit(C, candidates):
        if not candidates:
            if V-T <= {v for i in C for v in E[i]} and all(
                    not cyc or len(es) % 2 == 0 for _, es, cyc in parts(E, F-C)):
                yield C
            return
        i = min(candidates)
        yield from visit(C, candidates-{i})
        yield from visit(C | {i}, {j for j in candidates if not set(E[i]) & set(E[j])})

    counts, example, counter = Counter(), None, None
    for C in visit(set(), F):
        t = Test(E, D, C)
        p = all((E[i][0] in t.free) == (E[i][1] in t.free) for i in D)
        opts = [(x, t.op[x]) for x in t.op if x < t.op[x]]
        eligible = [set(s) for s in product(*opts) if not any(
            x in s and y in s for x, y in t.forbid)]
        need(min(sum(t.mate[x] in t.free for x in s) for s in eligible) == t.b,
             "chain lower bound")
        need(len(t.collisions(t.base)) <= t.bound, "deficiency bound")
        check_lists(t, t.base)
        good = next((s for s in eligible if not t.collisions(s)), None)
        X, _ = t.filtered()
        counts[p, good is not None, X is not None] += 1
        if X is not None:
            check_lists(t, X)
            if example is None:
                example = sorted(C), sorted(X)
        elif counter is None and good is not None:
            counter = sorted(C), sorted(good)
    print("16 vertices (symmetric, exact normalized success, 2SAT pass)", counts)
    print("positive C, X", example, "conservative rejection C, X", counter)
    need(sum(counts.values()) == 360 and counts[False, True, True] == 324
         and counts[False, True, False] == 12 and counts[True, False, False] == 12,
         "regression")


if __name__ == "__main__":
    for n in (4, 10):
        one_shore(n)
    # K4 and the 2-vertex cubic multigraph. In the second case F is
    # a parallel two-cycle. Include all even path orientations on K4.
    for E, D, C in [([(0, 1)]*3, {0}, set()),
                    (list(combinations(range(4), 2)), {0, 5}, {1, 4})]:
        t = Test(E, D, C)
        check_lists(t, t.base)
        X, _ = t.filtered()
        need(X is not None, "small graph")
        check_lists(t, X)
    print("parallel cycle and K4 passed")
    check_previous()
