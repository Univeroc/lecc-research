"""Check the obstruction to a fixed local pairing of marked terminals.

Enumerate ordinary edge colourings of the graph after deleting the matching.
No external packages. Each F edge is identified by its index. Python 3.11.
"""
from itertools import combinations, product

E = [(5,13), (14,15), (10,18), (16,17), (6,7), (9,8), (12,11),
     (18,2), (8,14), (12,15), (1,13), (16,11), (10,17), (0,3), (4,9),
     (9,15), (6,13), (4,11), (10,5), (7,1), (18,0), (17,3), (14,12), (2,16)]
T = frozenset(range(8))
PORTS = T | {8}
R = [0]*7 + [1]*8 + [2]*9
V = range(19)
ALL = {0,1,2}


def adj(edges, n):
    inc = [[] for _ in range(n)]
    for i, (v,w) in enumerate(edges):
        assert v != w
        inc[v].append(i)
        inc[w].append(i)
    return inc


def check_full():
    # Join two identical copies, respecting every original missing label.
    edges = E + [(x+19,y+19) for x,y in E] + [(x,x+19) for x in range(9)]
    rows = R + R + [0]*5 + [1]*3 + [2]
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    for inc in adj(edges,38):
        assert len(inc) == 3 and {rows[i] for i in inc} == ALL
    print("full witness:",38,"vertices,",len(edges),"edges, ordinary rows verified")


def assignments():
    inc = adj(E,19)
    assert {v for v in V if len(inc[v]) == 2} == PORTS
    ns = [set(inc[v]+inc[w])-{i} for i,(v,w) in enumerate(E)]
    row = [-1]*len(E)

    def visit(todo):
        if not todo:
            yield tuple(row)
            return
        free = {i: ALL - {row[j] for j in ns[i]} for i in todo}
        i = min(todo,key=lambda j: len(free[j]))
        for col in free[i]:
            row[i] = col
            yield from visit(todo-{i})
        row[i] = -1

    yield from visit(set(range(len(E))))


def classify(row):
    # Row zero is reserved. The residual rows already certify even cycles.
    st = [[] for _ in V]
    seen = set()
    for i,(v,w) in enumerate(E):
        if row[i] != 0:
            st[v].append(w)
            st[w].append(v)
    high = frozenset(v for v in PORTS if len(st[v]) == 2)
    assert all(len(st[v]) == (1 if v in PORTS-high else 2) for v in V)
    pairs = set()
    for v in PORTS-high:
        if v in seen:
            continue
        prev,cur = v,st[v][0]
        while len(st[cur]) == 2:
            nxt, = [w for w in st[cur] if w != prev]
            prev,cur = cur,nxt
        pairs.add(frozenset((v,cur)))
        seen.update((v,cur))
    assert seen == PORTS-high
    return high, frozenset(pairs)


def pairings(ports):
    if not ports:
        yield ()
        return
    v = min(ports)
    for w in ports-{v}:
        for q in pairings(ports-{v,w}):
            yield ((v,w),)+q


def run():
    check_full()
    rows = list(assignments())
    assert tuple(R) in rows
    states = {classify(r) for r in rows}
    admissible = set()
    for s in combinations(T,4):
        ins = frozenset(s)
        for high, pairs in states:
            if high <= T-ins and all(len(p & ins) <= 1 for p in pairs):
                admissible.add(ins)
                break
    counts = [sum(frozenset(s) in admissible for s in product(*q)) for q in pairings(T)]
    print("ordinary assignments", len(rows), "distinct terminal descriptions", len(states))
    print("allowable sets",len(admissible),"of 70,",len(counts),"pairings, min/max",
          min(counts),max(counts),"of 16")
    assert len(admissible)==30 and len(counts)==105 and min(counts)==5 and max(counts)==12
    assert frozenset({0,2,6,7}) in admissible and frozenset({1,3,4,5}) in admissible
    print("complementary choices verified, so the two copies are compatible")


if __name__ == "__main__":
    run()
