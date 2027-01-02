"""A closed single-vacancy orbit in a solvable cubic list instance.

Run using python -X utf8 audit/check_hole_38.py. Standard library only.
Edges are numbered from 0. The list on each internal edge is determined
by its left endpoint. The vacancy is denoted by -1, regardless of old colour.
"""

from collections import Counter, deque
from itertools import combinations


def require(predicate, why):
    if not predicate:
        raise ValueError(why)


def graph():
    # One spoke plus 14 edges per branch. Centre 36 has its own list.
    leaf = [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 10), (2, 7),
            (2, 8), (3, 8), (3, 11), (4, 11), (4, 9), (5, 9), (5, 10)]
    missed = [3, 3, 1, 1, 2, 2]
    for s in range(3):
        yield 36, 6 + 12 * s, frozenset({0, 1, 2})
        for u, v in leaf:
            absent = 1 + (missed[u] - 1 + s) % 3
            yield u + 12 * s, v + 12 * s, frozenset(range(4)) - {absent}
    for u, v in [(15, 10), (26, 5), (16, 31), (37, 23), (27, 37), (28, 2),
                 (22, 7), (17, 35), (37, 4), (34, 11), (19, 3), (29, 14)]:
        yield u, v, frozenset({1, 2, 3})


def decode(s):
    return tuple(-1 if x == "." else int(x) for x in s)


G = tuple(graph())
V = set(range(38))
U = {36} | {12 * s + u for s in range(3) for u in range(6)}
W = V - U - {37}
I, O = set(range(45)), set(range(45, 57))
inc = {v: {i for i, (a, b, _) in enumerate(G) if v in (a, b)} for v in V}
adj = [(inc[a] | inc[b]) - {i} for i, (a, b, _) in enumerate(G)]
near = decode("0.1212003020103230202310302010103131002010302111122223333")
rows = decode("012020112121210202110212101021121002101021212222210000000")
full = decode("010221032020103230202310302010103131002010302111121223333")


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
    require(len(G) == len(pairs) == 57 and all(len(p) == 2 for p in pairs), "simple")
    require(all(len(inc[v]) == 3 for v in V), "cubic")
    neighbours = {v: set().union(*(p for p in pairs if v in p)) - {v} for v in V}
    odd = [27, 32, 26, 5, 9, 4, 37]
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
    require((len(U), len(W)) == (19, 18), "sides")
    require(all(G[i][0] in U and G[i][1] in W for i in I), "bipartite interior")
    require(Counter(len(inc[w] & I) for w in W) == {2: 9, 3: 9}, "right")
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


def verify():
    seen = {near}
    Q = deque([near])
    holes = set()
    degrees = Counter()
    cross = set()
    while Q:
        x = Q.popleft()
        proper(x, 1)
        i = x.index(-1)
        holes.add(i)
        require(i in I and x[45:] == near[45:], ("outside", i))
        covered = [v for e in I if x[e] == 0 for v in G[e][:2]]
        require(Counter(covered) == Counter((U | W) - {G[i][0]}), "zero matching")
        moves = list(transitions(x))
        degrees[len(moves)] += 1
        for j, y in moves:
            if G[i][2] != G[j][2]:
                cross.add((i, j, x[j], len(moves)))
            if y not in seen:
                seen.add(y)
                Q.append(y)
    require(holes == I and len(seen) == 968, "orbit")
    require(degrees == {2: 832, 3: 136}, "branches")
    require({a for _, _, a, _ in cross} == {0}, "cross-list steps")
    require(any(i == 15 and d == 3 for i, _, _, d in cross), "cross at a fork")
    print(len(seen), "states,", len(holes), "hole positions,", dict(degrees),
          "outdegrees,", sum(d * n for d, n in degrees.items()), "directed moves")

    # Exit with a single two-edge interchange and four subsequent moves.
    y = list(near)
    y[4], y[5] = y[5], y[4]
    x = tuple(y)
    proper(x, 1)
    require(x not in seen and set(near[4:6]) == {1, 2}, "switch")
    require(all(near[j] not in (1, 2) for j in (adj[4] | adj[5]) - {4, 5}), "component")
    for j in (2, 7, 8, 50):
        x = dict(transitions(x))[j]
        proper(x, 1)
    y = list(x)
    y[50] = 1
    require(tuple(y) == full and {i for i in O if full[i] != near[i]} == {50}, "finish")
    print("swap 4 and 5, then vacancy 1 -> 2 -> 7 -> 8 -> 50, fill with 1")


if __name__ == "__main__":
    shape()
    verify()
