"""One vacancy in a cubic 50-vertex instance, with independent exhaustion.

Standard library, Python 3. Edges are numbered from 0. A dot is the hole.
"""

from itertools import combinations, permutations, product
from collections import Counter, deque


def require(p, why):
    if not p:
        raise ValueError(why)


def graph():
    edges = [(0, 8), (0, 10), (0, 14), (1, 9), (1, 12), (1, 13),
             (2, 8), (2, 9), (3, 9), (3, 15), (4, 10), (4, 11),
             (5, 11), (5, 12), (6, 13), (6, 14), (7, 14), (7, 15)]
    for s in range(3):
        yield 48, 11 + 16 * s, frozenset({0, 1, 2})
        for u, v in edges:
            absent = 1 + ([3, 2, 2, 2, 3, 3, 1, 1][u] - 1 + s) % 3
            yield 16 * s + u, 16 * s + v, frozenset(range(4)) - {absent}
    for u, v in [(8, 23), (31, 5), (45, 49), (42, 12), (2, 36), (38, 19),
                 (18, 47), (6, 24), (21, 39), (49, 10), (28, 4), (35, 13),
                 (3, 34), (40, 20), (44, 22), (37, 15), (26, 49), (7, 29)]:
        yield u, v, frozenset({1, 2, 3})


def decode(s):
    return tuple(-1 if x == "." else int(x) for x in s)


G = tuple(graph())
V = set(range(50))
U = {48} | {16 * s + u for s in range(3) for u in range(8)}
W = V - U - {49}
I, O = set(range(57)), set(range(57, 75))
inc = {v: {i for i, (a, b, _) in enumerate(G) if v in (a, b)} for v in V}
adj = [(inc[a] | inc[b]) - {i} for i, (a, b, _) in enumerate(G)]
near = decode(".01230130100102030210231021020020301032031203203003010201111111222222333333")
rows = decode("121002102120201212101202012101121221202210012121220120121121012000210000000")
full = decode("210203103101010030203200120120023001311130302020303010210221111222222333333")


def proper(x, holes=0, ordinary=False):
    require(len(x) == len(G) and x.count(-1) == holes, "domain")
    for i, c in enumerate(x):
        if c != -1:
            require(c in (range(3) if ordinary else G[i][2]), ("colour", i, c))
    for v, star in inc.items():
        colours = [x[i] for i in star if x[i] != -1]
        require(len(colours) == len(set(colours)), ("clash", v))


def shape():
    pairs = {frozenset((u, v)) for u, v, _ in G}
    require(len(G) == len(pairs) == 75 and all(len(p) == 2 for p in pairs), "simple")
    require(all(len(inc[v]) == 3 for v in V), "cubic")
    neighbours = {v: set().union(*(p for p in pairs if v in p)) - {v} for v in V}
    odd = [16, 30, 22, 44, 37, 15, 3, 34, 40, 20, 26]
    require(all(y in neighbours[x] for x, y in zip(odd, odd[1:] + odd[:1])), "odd")
    for p, q in combinations(sorted(V), 2):
        want = V - {p, q}
        seen = {min(want)}
        Q = list(seen)
        while Q:
            for w in (neighbours[Q.pop()] & want) - seen:
                seen.add(w)
                Q.append(w)
        require(seen == want, ("cut", p, q))
    girth = len(V) + 1
    for u, v, _ in G:
        Q = deque([u])
        dist = {u: 0}
        while Q:
            a = Q.popleft()
            for b in neighbours[a] - dist.keys():
                if a == u and b == v:
                    continue
                dist[b] = 1 + dist[a]
                Q.append(b)
        girth = min(girth, dist[v] + 1)
    require(girth == 6, "girth")
    require({F for _, _, F in G} == {frozenset(range(4)) - {c} for c in range(4)}, "lists")
    require((len(U), len(W)) == (25, 24), "sides")
    require(all(G[i][0] in U and G[i][1] in W for i in I), "bipartite interior")
    require(Counter(len(inc[w] & I) for w in W) == {2: 15, 3: 9}, "right")
    for u in U:
        F, = {G[i][2] for i in inc[u] & I}
        require(0 in F and all(near[j] in F - {0} for j in inc[u] & O), ("left", u))
    proper(rows, ordinary=True)
    proper(near, 1)
    proper(full)
    print("simple, cubic, 3-connected, girth 6, odd cycle, ordinary and list witnesses OK")


def transitions(x):
    i = x.index(-1)
    for a in sorted(G[i][2]):
        H = [j for j in adj[i] if x[j] == a]
        require(H, ("free", i, a))
        if len(H) == 1:
            j, = H
            y = list(x)
            y[i], y[j] = a, -1
            yield j, tuple(y)


def reachable():
    seen = {near}
    Q = deque([near])
    degrees, cross, holes = Counter(), set(), set()
    while Q:
        x = Q.popleft()
        proper(x, 1)
        i = x.index(-1)
        holes.add(i)
        require(i in I and x[57:] == near[57:], ("outside", i))
        moves = list(transitions(x))
        degrees[len(moves)] += 1
        for j, y in moves:
            if G[i][2] != G[j][2]:
                cross.add((i, j, x[j], len(moves)))
            if y not in seen:
                seen.add(y)
                Q.append(y)
    require(holes == I and degrees == {2: 1184, 3: 136}, "orbit")
    require({a for _, _, a, _ in cross} == {0}, "cross-list steps")
    require(any(d == 3 for _, _, _, d in cross), "cross at a fork")
    print(len(seen), "states,", len(holes), "hole positions,", dict(degrees),
          "outdegrees,", sum(d * n for d, n in degrees.items()), "directed moves")
    return seen


def branch(s):
    # A placeholder 0 is still to be decided between 0 and a hole.
    r = 19 * s
    stars = []
    for u in range(16 * s, 16 * s + 8):
        E = sorted(inc[u] & I)
        F, = {G[i][2] for i in E}
        D = F - {near[j] for j in inc[u] & O}
        require(len(E) == len(D) and 0 in D, "placement")
        stars.append(list(permutations(sorted(D))))
    require([i for u in range(16*s, 16*s+8) for i in sorted(inc[u] & I)]
            == list(range(r+1, r+19)), "order")
    for filling in product(*stars):
        for port in (0, 1, 2):
            x = (port,) + sum(filling, ())
            good = True
            for v in range(16*s+8, 16*s+16):
                a = [x[j-r] if j in I else near[j] for j in inc[v]]
                nz = [c for c in a if c != 0]
                if len(nz) > 2 or len(set(nz)) != len(nz):
                    good = False
                    break
            if good:
                yield x


def arbitrary():
    S = set()
    grouped = [list(branch(s)) for s in range(3)]
    counts = [tuple(sum(x[0] == c for x in group) for c in range(3)) for group in grouped]
    require(counts == [(15, 2, 2), (15, 4, 2), (15, 2, 4)], "branches")
    for pieces in product(*grouped):
        if {x[0] for x in pieces} != {0, 1, 2}:
            continue
        y = sum(pieces, ()) + near[57:]
        twins = [[i for i in inc[v] if y[i] == 0] for v in W]
        require(Counter(map(len, twins)) == {1: 23, 2: 1}, "doubled right endpoint")
        a, = [J for J in twins if len(J) == 2]
        for i in a:
            z = y[:i] + (-1,) + y[i+1:]
            proper(z, 1)
            S.add(z)
    print(counts, "branch counts,", len(S), "arbitrary near colourings")
    return S


def valid_with_outside(outside):
    # Check existence of complete interior without a prescribed a-matching.
    left = {v: {c for h, c in outside.items() if h in inc[v]} for v in V}
    if any(len(left[v]) != len(inc[v] & O) for v in V):
        return False

    def fill(todo):
        if not todo:
            return True
        domain = {e: G[e][2] - left[G[e][0]] - left[G[e][1]] for e in todo}
        i = min(domain, key=lambda x: len(domain[x]))
        u, v, _ = G[i]
        for c in domain[i]:
            left[u].add(c)
            left[v].add(c)
            if fill(todo - {i}):
                return True
            left[u].remove(c)
            left[v].remove(c)
        return False

    return fill(I)


def verify():
    shape()
    reached, all_near = reachable(), arbitrary()
    require(reached == all_near, "the two sets differ")
    require({i for i in O if near[i] != full[i]} == {57, 58}, "upper bound")
    pin = {i: near[i] for i in O}
    for j in O:
        for a in G[j][2] - {near[j]}:
            require(not valid_with_outside({**pin, j: a}), ("one real exterior edge", j, a))
    print("sets equal, no single real exterior edge suffices, witness changes 57 and 58")


if __name__ == "__main__":
    verify()
