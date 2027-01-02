"""Finite algebra and LECC examples for the 2026-12-29 SAC reading note.

Python 3.10+, standard library only.  Does not evaluate arithmetic cohomology,
check Lean proofs, or test the general list edge-colouring conjecture.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod


def det(a):
    return sum((-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1:])
               * prod(a[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(a))))


def covers(w, a, vertices):
    """Single conjugate pair, multiplicity one. Count undirected cycles once."""
    if not vertices:
        return 1
    i, *rest = vertices
    total = w[i] * covers(w, a, rest)
    for r in range(1, len(rest) + 1):
        for p in permutations(rest, r):
            if r > 1 and p[0] > p[-1]:
                continue
            z = prod(a[x][y] for x, y in zip((i,) + p, p + (i,)))
            assert z.real == int(z.real)
            weight = -int(z.real) * (1 if r == 1 else 2)
            if weight:
                total += weight * covers(w, a, [v for v in rest if v not in p])
    return total


def scalar_case(w, edges):
    # All complex entries are small Gaussian integers, representable exactly.
    n = len(w)
    a = [[0] * n for _ in range(n)]
    for (i, j), z in edges.items():
        a[i][j], a[j][i] = z, z.conjugate()
    m = [[w[i] if i == j else -a[i][j] for j in range(n)] for i in range(n)]
    total = covers(w, a, list(range(n)))
    assert det(m) == total
    return total


def algebra():
    count = 0
    for n in range(1, 7):
        for t in range(12):
            w = [(3*i + t) % 5 - 2 for i in range(n)]
            edges = {(i, j): (0, 1, -1, 1j, 1 + 1j)[(i*j + 2*i + j + t) % 5]
                     for i in range(n) for j in range(i + 1, n)}
            scalar_case(w, edges)
            count += 1
    tri = [scalar_case([0]*3, {(0, 1): 1, (1, 2): 1, (0, 2): s})
           for s in (1, 1j, -1)]
    four = [scalar_case([0]*4, {(0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): s})
            for s in (1, -1)]
    assert tri == [-2, 0, 2] and four == [0, 4]
    print("scalar determinant vs covers:", count, "cases. Triangle", tri, "K2,2", four)


def cycle_count(word):
    total = 0
    for initial in (1, 2, 3):
        x = initial
        for c in word:
            x ^= int(c)
            if not x:
                break
        else:
            total += int(x == initial)
    return total


def check_words():
    good, bad = "1221123123", "1221231231"
    # Directly test all 3^10 internal edge assignments, without using XOR.
    for s, expected in [(good, 1), (bad, 0)]:
        feasible = sum(all(len({x[i-1], x[i], c}) == 3 for i, c in enumerate(s))
                       for x in product("123", repeat=len(s)))
        assert feasible == expected == cycle_count(s)
    for h in (1, 3, 5, 9, 17, 31):
        a, b = ("".join(c*h for c in w) for w in (good, bad))
        assert (cycle_count(a), cycle_count(b)) == (1, 0)
        for r in range(1, h+2):
            def signature(s):
                return Counter((i % 2, (s+s)[i:i+r]) for i in range(len(s)))
            assert signature(a) == signature(b)
    print("boundary words: direct counts 1, 0. Parity-marked windows agree.")


def transport(a, b, x):
    assert x in a and len(a) == len(b) and len(a-b) <= 1
    return x if x in b else next(iter(b-a))


def palettes(k, t):
    names = [0] + [1, 0]*t + list(range(1, k+1)) + ([0] if k % 2 == 0 else [])
    return [set(range(k+1)) - {i} for i in names]


def records(k, t):
    """Trace over missing colours and connector colours. Count records, not fillings."""
    p = palettes(k, t)
    poly = Counter()
    for start in p[0]:
        ways = Counter({(start, 0): 1})
        x = start
        for i, a in enumerate(p):
            b = p[(i+1) % len(p)]
            x = transport(a, b, x)
            nxt = Counter()
            for (u, loss), n in ways.items():
                for v in b:
                    m, s, block, link = (u,v,a,b) if i%2 == 0 else (v,u,b,a)
                    if s == m or s not in block:
                        nxt[v, loss + int(m in link and m != s)] += n
            ways = nxt
        assert x == (k if start == 1 else start - 1)
        for (y, loss), n in ways.items():
            if y == start:
                poly[loss] += n
    assert poly[0] == 0 and poly[1] == k + 1 + 2*t
    return poly


def colouring(k, p, reset, start):
    """Construct a real colouring of the simple graph with K_{k,k}-e blocks."""
    n = len(p)
    states = {reset: 0, (reset+1) % n: start}
    for j in range(1, n-1):
        i = (reset+j) % n
        b = (i+1) % n
        states[b] = transport(p[i], p[b], states[i])
    edges = {}
    for i, palette in enumerate(p):
        if i % 2:
            key = ((i-1, "R", 0), ((i+1)%n, "L", 0))
            edges[key] = (palette, states[i])
        else:
            # Latin square of K_{k,k}, with the (0,0) edge removed.
            labels = sorted(palette)
            shift = labels.index(states[i])
            for x, y in product(range(k), repeat=2):
                if x or y:
                    c = labels[(x + y + shift) % k]
                    edges[((i, "L", x), (i, "R", y))] = (palette, c)
    return edges, states


def check_packing(k, t):
    p = palettes(k, t)
    for reset in range(1, 2*t, 2):
        batch = defaultdict(list)
        for start in sorted(p[reset+1]):
            graph, states = colouring(k, p, reset, start)
            assert len(graph) == len(p)//2 * k*k
            used = defaultdict(set)
            for (u, v), (palette, colour) in graph.items():
                assert colour in palette and u[1] != v[1]
                for a in (u,v):
                    assert colour not in used[a]
                    used[a].add(colour)
                batch[u, v].append(colour)
            assert len(used) == len(p)*k and all(len(s) == k for s in used.values())
        for edge, colours in batch.items():
            palette = graph[edge][0]
            if edge[0][0] == reset-1 and edge[1][0] == (reset+1)%len(p):
                assert colours == [0]*k
            else:
                assert set(colours) == palette


if __name__ == "__main__":
    algebra()
    check_words()
    for k in range(2, 13):
        for t in range(5):
            poly = records(k, t)
            if k == 3 and t == 0:
                assert poly == {1: 4, 2: 4}
            if t:
                check_packing(k, t)
    print("ring checks: k=2..12, t=0..4. All reset-edge batches verified for t>0.")
