"""Backward induction for the cycle and matching model. Python 3.11+, standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import inf

from check_two_colour_paired import Q, compress, read_back, solve_groups
from check_kelshi_descent import E as E28, m as m28, links as R28, regular, extra


def graph42():
    E = [(7*r+i, 7*r+(i+1) % 7) for r in range(6) for i in range(7)]
    E += [(6,20), (13,27), (34,41), (1,7), (0,8), (19,3), (26,10), (29,5),
          (36,12), (24,16), (14,30), (22,32), (37,25), (35,4), (2,33),
          (9,39), (38,28), (18,31), (40,11), (23,15), (17,21)]
    m = [x for x in (3,4,4,3,4,3) for _ in range(7)] + [1,2]*10 + [1]
    reg = [tuple(7*i+j for j in (0,2,4)) for i in range(6)]
    alt = [tuple(7*i+j for j in (1,3,5,6)) for i in range(6)]
    return E, m, set(range(42,63)), reg, alt


def graph28():
    return E28, m28, R28, regular, extra


class Game:
    """States retain remaining block IDs and all available edge IDs per block."""
    def __init__(self, graph):
        self.E, self.m, self.links, reg, alt = graph
        E, m, R = self.E, self.m, self.links
        self.reg = set().union(*reg)
        self.alt = set().union(*alt)
        self.pool = tuple(frozenset(a+b) for a,b in zip(reg,alt))
        self.initial = tuple(enumerate(self.pool))
        assert len(self.reg) + len(self.alt) + len(R) == len(E)
        assert self.reg | self.alt | R == set(range(len(E)))
        assert all(m[i] in (1,2) for i in R)
        assert all(m[i] in (3,4) for i in self.reg | self.alt)
        assert all(z == 3 for z in Counter(v for e in E for v in e).values())
        assert len(set(tuple(sorted(e)) for e in E)) == len(E)
        mate = {u: sum(E[i])-u for i in R for u in E[i]}
        assert len(mate) == 2*len(R) and set(mate) == set().union(*E)
        for row in self.pool:
            assert len(row) == 7
            assert all(n == 2 for n in Counter(v for i in row for v in E[i]).values())
            todo, seen = [E[min(row)][0]], set()
            while todo:
                v = todo.pop()
                if v not in seen:
                    seen.add(v)
                    todo.extend(sum(E[i])-v for i in row if v in E[i])
            assert len(seen) == len(row)
        self.ban = {i: frozenset(j for j in self.reg | self.alt if m[i] != m[j]
                                 and any(mate[u] in E[j] for u in E[i]))
                    for i in self.reg | self.alt}
        self.values = lru_cache(None)(self._values)

    def step(self, state, e):
        assert any(e in row for _, row in state)
        return tuple((i, row-self.ban[e]) for i, row in state if e not in row)

    def after(self, choices):
        state = self.initial
        for e in choices:
            state = self.step(state, e)
        return state

    def _values(self, state):
        if not state:
            return 0, 0
        # Process the first remaining block. Either leave a blank for d, or
        # commit to an actual option for V. No blank is permitted for V.
        d, V = 1+self.values(state[1:])[0], inf
        for e in state[0][1]:
            child = self.step(state, e)
            dd, vv = self.values(child)
            if e in self.reg:
                d = min(d, dd)
            V = min(V, int(e in self.alt)+vv)
        return d, V

    def optimal(self, state):
        if not state:
            return ()
        v = self.values(state)[1]
        assert v < inf
        for e in sorted(state[0][1]):
            child = self.step(state, e)
            if v == int(e in self.alt)+self.values(child)[1]:
                return (e,) + self.optimal(child)
        raise AssertionError("unreachable")

    def verify_colours(self, choices):
        assert not self.after(choices)
        marked = set(choices) | self.links
        groups = [int(i in marked) for i in range(len(self.E))]
        z = solve_groups(self.E, [4 if c == 3 else c for c in self.m], groups)
        assert z is not None
        old, _ = read_back(self.E, [Q - {a} for a in self.m], z)
        return z, old

    def test_alternate_bellman(self, state):
        d, v = self.values(state)
        if d == 0:
            assert v == 0
            return
        nxt = [self.values(self.step(state, e)) for _, row in state for e in row & self.alt]
        assert v == 1 + min((w for _, w in nxt), default=inf)
        assert all(dd >= d-1 for dd, _ in nxt)
        assert d <= v


def test28():
    a = Game(graph28())
    assert a.values(a.initial) == (1, 1)
    for frozen in ((30,33,34), (30,33,35)):
        s = a.after(frozen)
        print("frozen", frozen, s, a.values(s))
    assert a.values(a.after((30,33,34))) == (1, 1)
    assert a.values(a.after((30,33,35))) == (1, inf)
    a.verify_colours((30,33,34,15))
    # Fixed-order sets of commitments; histories differing only in order not counted.
    for name, opts in [("backup only", extra), ("either type", a.pool)]:
        counts, distinct = Counter(), set()
        for t in product(*[[None, *sorted(r)] for r in opts]):
            D = [e for e in t if e is not None]
            if any(y in a.ban[x] for x,y in combinations(D,2)):
                continue
            s = a.after(D)
            assert s == a.after(reversed(D))
            distinct.add(s)
            counts[a.values(s)] += 1
            a.test_alternate_bellman(s)
        print(name, sum(counts.values()), len(distinct), dict(counts))
        if name == "backup only":
            assert len(distinct) == 64 and counts == {(0,0):610, (1,1):15}
        else:
            assert len(distinct) == 141 and counts == {(0,0):2433, (1,1):279, (1,inf):1}
    # Same number and same IDs of residual tasks, different best next backup.
    for D in ((4,12), (4,13)):
        s = a.after(D)
        print("available", D, s, a.values(s),
              [e for _,r in s for e in sorted(r & a.alt)
               if a.values(a.step(s, e))[1] == 0])
    assert all(a.values(a.after(d)) == (1,1) for d in [(4,12), (4,13)])
    assert a.values(a.after((4,12,8))) == (0,0)
    assert a.values(a.after((4,13,8))) == (1,1)
    # Explicit order sensitivity of the *width*, not the optimum.
    assert a.values(a.after((6,)))[0] == 0 and a.values(a.after((4,)))[0] == 1
    assert a.values(a.after((4,0)))[0] == a.values(a.after((6,0)))[0] == 0


def test42():
    a = Game(graph42())
    E = a.E
    cycle = [41,40,11,10,26,27,21,17,18,31,32,22,23,15,16,24,25,37,36,12,13,
             7,1,2,33,34,28,38,39,9,8,0,6,5,29,30,14,20,19,3,4,35]
    assert sorted(cycle) == list(range(42))
    H = a.reg | {42,43,44}
    assert {frozenset(E[i]) for i in set(range(63))-H} == {
        frozenset(e) for e in zip(cycle,cycle[1:]+cycle[:1])}
    assert len({v for i in H for v in E[i]}) == 2*len(H) == 42
    print("42 root", a.values(a.initial), a.optimal(a.initial))
    a.verify_colours(a.optimal(a.initial))
    D = (19,26,29,36)
    s = a.after(D)
    assert s == ((0,frozenset((0,1))), (1,frozenset((7,8))))
    for ds in (D, D+(1,), D+(8,), D+(1,8)):
        t = a.after(ds)
        a.test_alternate_bellman(t)
        print("42 committed", ds, a.values(t))
    assert a.values(s) == (1,2)
    assert a.values(a.step(s,1)) == a.values(a.step(s,8)) == (1,1)
    assert a.values(a.after(D+(1,8))) == (0,0)
    # Direct component tests without filtering by a.ban or by the two surviving masks.
    solutions = []
    for x,y in product(range(7),range(7,14)):
        marked = set(D+(x,y)) | a.links
        groups = [int(i in marked) for i in range(63)]
        if solve_groups(E,a.m,groups) is not None:
            solutions.append((x,y))
    assert solutions == [(1,8)]
    z, old = a.verify_colours(D+(1,8))
    print("42 direct:", solutions)
    print("new", ''.join(map(str,z)))
    print("old", ''.join(map(str,old)))


def forced_closure(g, state):
    """Exact on the domain in section 5. Return a plan, or None if infeasible."""
    from collections import deque
    reg = {i: set(C & g.reg) for i, C in state}
    owner = {x: i for i, C in state for x in C}
    reserve = {}
    for i, C in state:
        def neighbors(x):
            return {y for y in g.ban[x] if y in owner and owner[y] != i}
        assert all(not(neighbors(x) & g.reg) for x in reg[i])
        alt = C & g.alt
        if alt:
            reserve[i] = next(x for x in sorted(alt)
                              if all(neighbors(x) <= neighbors(y) for y in alt))
    forced = set()
    pending = deque(i for i in reg if not reg[i])
    while pending:
        i = pending.popleft()
        if i not in reserve or g.ban[reserve[i]] & forced:
            return None
        e = reserve[i]
        forced.add(e)
        for j in g.ban[e]:
            if j in owner and j in reg[owner[j]]:
                t = owner[j]
                reg[t].remove(j)
                if not reg[t]:
                    pending.append(t)
    plan = tuple(reserve[i] if not reg[i] else min(reg[i]) for i, _ in state)
    assert all(y not in g.ban[x] for x, y in combinations(plan, 2))
    return plan


def test_closure():
    # Each row can have two regular and two backup options. The second backup
    # is dominated. The middle block loses its two options to different sources.
    class Example:
        reg = {0,1,2,3}
        alt = {4,5,6,7,8,9,10,11}

    b = Example()
    b.ban = {i: set() for i in range(12)}
    def add(i, j):
        b.ban[i].add(j)
        b.ban[j].add(i)
    for e in (4,5):
        add(e,0)
    for e in (6,7):
        add(e,1)
    for e in (8,9):
        add(e,2)
    add(5,3)
    add(9,3)
    state = tuple((i,frozenset(xs)) for i,xs in enumerate([[4,5],[6,7],[0,1,8,9],[2,3,10,11]]))
    b.values = lru_cache(None)(lambda s: Game._values(b,s))
    b.step = lambda s,e: Game.step(b,s,e)
    assert forced_closure(b,state) == (4,6,8,3) and b.values(state) == (2,3)
    for x,y in product((4,5),(8,9)):
        add(x,y)
    b.values.cache_clear()
    assert forced_closure(b,state) is None and b.values(state)[1] == inf
    print("forced closure: success and obstruction checked")


def chain(n):
    assert n >= 2 and n%2 == 0
    E, m, regulars, alts, D = [], [], [], [], []
    for i in range(n):
        o = 21*i
        for u in (0,7,14):
            c = 3+(i%2) if u == 0 else 4-(i%2)
            E.extend((o+u+j,o+u+(j+1)%7) for j in range(7))
            m.extend([c]*7)
            regulars.append(tuple(o+u+j for j in (0,2,4)))
            alts.append(tuple(o+u+j for j in (1,3,5,6)))
        D.extend([o+12,o+15])
    R, spare = [], []
    for i in range(n):
        o, p = 21*i, 21*((i+1)%n)
        spare.append((o+6, o+13))
        if i%2 == 0:
            spare.append((o+20, p+20))
        R.extend((o+u,o+v) for u,v in [(3,15),(5,12),(17,9),(19,4),(10,1)])
        R.extend([(o+11,p+8),(p+18,o+14)])
        if i+1<n:
            R.extend([(o+7,o+16),(o,p+2)])
        else:
            R.extend([(o,o+16),(o+7,p+2)])
    E.extend(spare+R)
    m.extend(1+(j%2) for j in range(len(spare)+len(R)))
    g = Game((E,m,set(range(21*n,len(E))),regulars,alts))
    C = []
    for i in range(n):
        o, p = 21*i, 21*((i+1)%n)
        C += [o+x for x in (2,1,10,11)] + [p+x for x in (8,9,17,18)]
        C += [o+x for x in (14,20,19,4,3,15,16)]
        C += [o+x for x in ((7,13,12,5,6,0) if i+1<n else (0,6,5,12,13,7))]
    assert sorted(C) == list(range(21*n))
    assert {frozenset(e) for e in zip(C,C[1:]+C[:1])} == {
        frozenset(E[i]) for i in range(len(E)) if i not in g.reg and E[i] not in spare}
    g.verify_colours([7*i for i in range(3*n)])
    s = g.after(D)
    for i, (j, options) in enumerate(s):
        assert j == 3*i
        assert options == ({21*i,21*i+1} if i+1 < n else {21*i+1})
    assert len(s) == n
    active = set().union(*(t for _,t in s))
    assert {tuple(sorted((x,y))) for x in active for y in active & g.ban[x]} == {
        (21*i,21*(i+1)+1) for i in range(n-1)}
    plan = g.optimal(s)
    assert plan == tuple(21*i+1 for i in range(n))
    assert forced_closure(g, s) == plan
    root = g.values(s)
    assert root == (1,n)
    for i,e in enumerate(plan):
        assert g.values(s) == (1,n-i)
        assert forced_closure(g, s) == plan[i:]
        s = g.step(s,e)
    assert g.values(s) == (0,0)
    g.verify_colours(D+list(plan))
    if n>=4:
        assert g.values(g.after(D+[22])) == (2,n-1)
    print("chain: rings, vertices, initial conditional (d,V), terminal", 3*n,21*n,root,g.values(s))
    return g


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    test28()
    test42()
    test_closure()
    for n in (2,4,12):
        chain(n)
    print("OK")
