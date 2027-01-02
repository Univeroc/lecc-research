"""Build explicit lifts for the stress tests in LECC_SIX_PORT_LIFT.md.
Python 3.11. No third party packages required. Does not solve LECC.
"""
from collections import defaultdict, Counter, deque
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction

def require(ok):
    if not ok:
        raise AssertionError("check failed")

# Four-pole. Condition the actual port values; decide internal feasibility
# without using Petersen matching parity. Use one bit per color. Once the
# two paths are filled, a bundle is feasible iff the two used sets agree.
A = [0, 1, 2, 3]
B = [5, 7, 4, 6]
RIM = list(zip(A, A[1:])) + list(zip(B, B[1:]))
SPOKES = [(i, i+4) for i in range(4)]


@lru_cache(None)
def pole(k, inputs):
    used = [set() for _ in range(8)]
    for i, c in zip((A[0], A[-1], B[0], B[-1]), inputs):
        used[i].add(c)
    def rec(j, word):
        if j == len(RIM):
            if any(used[x] != used[y] for x, y in SPOKES):
                return None
            tail = tuple(c for x, _ in SPOKES for c in range(k)
                         if c not in used[x])
            return word + tail
        x, y = RIM[j]
        for c in range(k):
            if c in used[x] or c in used[y]:
                continue
            used[x].add(c)
            used[y].add(c)
            if all(len(used[a]) < 2 or len(used[b]) < 2 or
                   used[a] == used[b] for a, b in SPOKES):
                result = rec(j+1, word+(c,))
                if result is not None:
                    return result
            used[x].remove(c)
            used[y].remove(c)
        return None
    return rec(0, ())


def check_pole(k):
    # All four-port assignments modulo renaming. Include every possible
    # equality pattern; canonical form uses 0 first, then 1 etc.
    seen = set()
    for x in product(range(k), repeat=4):
        labels = {}
        pat = tuple(labels.setdefault(c, len(labels)) for c in x)
        if pat in seen:
            continue
        seen.add(pat)
        result = pole(k, pat)
        expect = (pat[0] == pat[1] and pat[2] == pat[3])
        require((result is not None) == expect)
    require(len(seen) == (14 if k == 3 else 15))
    return len(seen)


def rim_witness(pal, a, b):
    label = list(dict.fromkeys([a, b, *pal]))
    require(len(label) == len(pal))
    x = int(a != b)
    return [label[i] for i in pole(len(label), (0, 0, x, x))]


def reachable(nbr, starts):
    dist = dict.fromkeys(starts, 0)
    queue = deque(dist)
    while queue:
        v = queue.popleft()
        for w in nbr[v]:
            if w not in dist:
                dist[w] = dist[v]+1
                queue.append(w)
    return dist


def check_lift(k, t, shape):
    # Input with parallel edges and nearly equal, or equal, mother lists.
    rows = tuple(range(k))
    fresh = tuple(range(-k, 0))
    if shape == 'bundle':
        base = [(0, 1, i) for i in rows]
    elif shape == 'K4':
        base = [(u, w, i) for i in rows for u, w in
                [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))][i % 3]]
    else:
        raise ValueError(shape)
    m = len(base)
    def mother_list(j):
        # Missing the private value k except on one edge. This exercises
        # a real color occurring only once; the list still contains row i.
        return tuple(range(k)) if j else tuple([0]+list(range(2, k+1)))
    count = Counter(c for j in range(m) for c in mother_list(j))
    require(count[k] == 1)
    Q = {c: (c, *fresh[:-1]) for c in count}
    V, edges, incidents = [], [], defaultdict(list)
    def vertex():
        v = len(V)
        V.append(v)
        return v
    def add(a, b, table, row, actual):
        require(a != b and len(set(table)) == k and row in rows and actual in table)
        eid = len(edges)
        edges.append((a, b, tuple(table), row, actual))
        incidents[a].append(eid)
        incidents[b].append(eid)
        return eid
    def layer(n, pal):
        # Only in these tests n <= 1000, connected cycle already suffices.
        require(n <= 1000)
        l = [vertex() for _ in range(n)]
        r = [vertex() for _ in range(n)]
        return l+r, [(l[j], r[(j+i)%n], pal, i, pal[i]) for j in range(n) for i in rows]
    X, xedges = layer(t*k*m, fresh)
    Y = {}
    yedges = {}
    for c in count:
        Y[c], yedges[c] = layer(t*count[c], Q[c])
    mother_parts = []
    groups = []
    segments = []
    boxes = []
    opportunities = defaultdict(list)

    def attach(first, second, path, typ):
        # A segment returns just its two endpoints. The wiring between
        # consecutive segments is added exactly once by splice().
        _, _, P, i, p = first
        _, _, T, j, q = second
        require(path[0] == T and path[-1] == P)
        u = [vertex() for _ in range(8)]
        pairs = [(vertex(), vertex()) for _ in path[:-1]]
        points = set(u)
        for pos, ((x, y), R, S) in enumerate(zip(pairs, path, path[1:])):
            points.update([x, y])
            require(len(set(S)-set(R)) == 1)
            out = next(a for a in S if a != q)
            new_row = (j+1) % k
            rem = sorted(set(R)-{q, out})
            bundle = [add(x, y, R, r, a)
                      for r, a in zip([r for r in rows if r not in (j,new_row)], rem)]
            dest = pairs[pos+1] if pos+1 < len(pairs) else (u[B[0]], u[B[-1]])
            for src, end in zip((x, y), dest):
                add(src, end, S, new_row, out)
            for c in set(R)-set(S):
                if c < 0 and typ in (1, 2):
                    opportunities[c].append((new_row, bundle[0]))
            q, j = out, new_row
        template = RIM + [s for s in SPOKES for _ in range(k-2)]
        ee = [add(u[a], u[b], P, row, actual)
              for (a, b), row, actual in zip(template, rim_witness(rows, i, j),
                                             rim_witness(P, p, q))]
        if typ == 2:
            boxes.append((P[0], i, j, u, pairs[-1], ee))
        segments.append((typ, points))
        return (u[A[0]], u[A[-1]]), pairs[0], set(u).union(pairs[-1])

    def splice(spec, parts):
        a, b, pal, row, actual = spec
        for first, last in parts:
            add(a, first, pal, row, actual)
            a = last
        add(a, b, pal, row, actual)

    for _ in range(k*t):
        mv = [vertex() for _ in range(1+max(max(u, v) for u, v, i in base))]
        keep = set(mv)
        for j, (u, v, i) in enumerate(base):
            start = len(edges)
            P = mother_list(j)
            spec = (mv[u], mv[v], P, i, i)
            parts = []
            for c in P:
                f, h = yedges[c].pop(), xedges.pop()
                path = [Q[c]]
                for d, a in zip(fresh[:-1], [a for a in P if a != c]):
                    path.append(tuple(a if z == d else z for z in path[-1]))
                require(set(path[-1]) == set(P))
                path[-1] = P
                first, f1, w = attach(spec, f, path, 1)
                keep.update(w)
                parts.append(first)
                f2, h2, _ = attach(f, h, [fresh, Q[c]], 2)
                h3, f3, _ = attach(h, f, [Q[c], fresh], 3)
                splice(f, [f1, f2, f3])
                splice(h, [h2, h3])
            splice(spec, parts)
            groups.append((range(start, len(edges)), P))
        require(len(keep) == len(mv)+10*k*m)
        mother_parts.append(keep)
    require(not xedges and not any(yedges.values()))
    require(len(set.union(*mother_parts)) == sum(map(len, mother_parts)))
    N = t*k*k*m
    require(len(V) == (2 if shape == 'bundle' else 4)*k*t+4*t*k*m+N*(2*k+26))
    require(len(edges)*2 == k*len(V))
    mult = Counter(tuple(sorted((x, y))) for x, y, *_ in edges)
    require(max(mult.values()) == k-2)
    for x in V:
        es = [edges[i] for i in incidents[x]]
        require(len(es) == len(set(e[3] for e in es)) == len(set(e[4] for e in es)) == k)
        require(len(set().union(*(e[2] for e in es))) <= k+1)
    # Use the finished edge data rather than the order of construction.
    diam = []
    for color in [None, *count, *fresh]:
        S = {j for j, e in enumerate(edges) if color is None or color in e[2]}
        nbr = defaultdict(set)
        for j in S:
            a, b = edges[j][:2]
            nbr[a].add(b)
            nbr[b].add(a)
        anchors = Y[color] if color in count else X
        require(set(reachable(nbr, [anchors[0]])) == set(nbr))
        dist = reachable(nbr, anchors)
        # The expansion argument needs same-group paths, not just
        # connectivity of the support in the entire graph.
        anchor_set = set(anchors)
        counted = 0
        for ids, table in groups:
            local = defaultdict(set)
            for e in ids:
                if e in S:
                    a,b = edges[e][:2]
                    local[a].add(b)
                    local[b].add(a)
            must_occur = (color is None or color < 0 or color in table)
            require(bool(local) == must_occur)
            if not local:
                continue
            counted += 1
            require(len(local) <= 13*k*k)
            starts = anchor_set.intersection(local)
            require(set(reachable(local, starts)) == set(local))
        require(counted == (k*t*count[color] if color in count else k*t*m))
        require(len(nbr) <= 13*k*k*counted)
        diam.append(max(dist.values()))
        if color is None:
            continue
        inc = 0
        for r in rows:
            picked = {j for j in S if edges[j][3] == r}
            old = len(picked)
            # Construct every improved matching and verify its incidence.
            if color < 0:
                for chosen, edge in opportunities[color]:
                    if chosen == r:
                        picked.add(edge)
            else:
                for c, left, right, u, (x, y), internal in boxes:
                    if c != color or right == r:
                        continue
                    picked.difference_update(internal)
                    witness = rim_witness(rows, left, r)
                    picked.update(e for e, a in zip(internal, witness) if a == r)
                    for v in (x, y):
                        require(len(nbr[v]) == 1)
                        port, = [e for e in incidents[v] if e in S]
                        picked.add(port)
            require(picked <= S)
            require(len({x for e in picked for x in edges[e][:2]}) == 2*len(picked))
            inc += len(picked)-old
        require(inc == (N if color < 0 else (k-1)*k*t*count[color]))
    # Two-point boundary probes, all single encounters, all mother subgraphs.
    # No claim that this enumerates all cuts of the final graph.
    def cut(shore):
        return sum(1 for a in shore for e in incidents[a]
                   if any(v not in shore for v in edges[e][:2]))
    require(all(cut(p) == 4 for _, p in segments))
    require(all(cut({x,y}) == 2*k-2*z for (x,y), z in mult.items()))
    # The two private leaves are joined by a bundle in the ambient graph.
    # It is omitted from our non-induced obstruction, but is not in the cut.
    require(all(cut(p) == 2*k*m for p in mother_parts))
    print("whole", shape, "k", k, "t", t, "V", len(V), "E", len(edges),
          "colors", len(count)+k, "max anchor distance", max(diam),
          "disjoint copies", len(mother_parts))


def test_omitted_connector(k):
    # For each ordered pair of endpoint colors, use distinct values on
    # either side of a deleted connector. Check every possible far-port
    # color of the two independent blocks. For an intact connector the
    # only possible equalities were checked in check_pole().
    colors = tuple(range(k))
    for left, right, q1, q2 in product(colors, repeat=4):
        for c, q in ((left, q1), (right, q2)):
            witness = rim_witness(colors, c, q)
            require(len(witness) == 6+4*(k-2))
            taken = [set() for _ in range(8)]
            for point, a in zip((A[0], A[-1], B[0], B[-1]), (c, c, q, q)):
                taken[point].add(a)
            for (a, b), item in zip(RIM+[s for s in SPOKES for _ in range(k-2)], witness):
                taken[a].add(item)
                taken[b].add(item)
            require(all(len(s) == k for s in taken))


def arithmetic():
    require(303**3*3**100 < 2**199)
    require(2*(Fraction(1,20)+Fraction(1,19)+3*Fraction(2,3)**100) < 1)
    for k in range(3, 501):
        require(4*k+1+11+2*(2*k+13)+4 < 100*k)
        require(2*k*k+30*k+2 <= 13*k*k and 20*(k-1) >= 13*k)
    print("integer probability bounds OK")


if __name__ == "__main__":
    arithmetic()
    for k in range(3, 10):
        print("four-port equality patterns", k, check_pole(k))
        test_omitted_connector(k)
    for k in (3, 4, 5, 7):
        check_lift(k, 1, 'bundle')
    check_lift(3, 2, 'K4')
    check_lift(4, 1, 'K4')
