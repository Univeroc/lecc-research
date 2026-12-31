"""Exact H1 certificates for G8, N10 and G16. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


# A Vandermonde determinant on a star of size d has d! signed terms.
TERMS = [[(p, (-1) ** sum(a > b for a, b in combinations(p, 2)))
          for p in permutations(range(d))] for d in range(4)]


def supports(matrix, pivot):
    """All binary kernel vectors containing pivot, found by subset sums."""
    m = len(matrix)
    cut = m // 2

    def sums(indices):
        states = [((), (0,) * m)]
        for i in indices:
            states += [(s + (i,), tuple(x + row[i] for x, row in zip(t, matrix)))
                       for s, t in states]
        return states

    left = defaultdict(list)
    for s, t in sums(range(cut)):
        left[t].append(s)
    for s, t in sums(range(cut, m)):
        for r in left.get(tuple(-x for x in t), ()):
            if pivot in r or pivot in s:
                yield r + s


def grid(edges, drop, t):
    """Optional independent coefficient check by finite differences."""
    adj = {i: [] for i in range(len(edges)) if i not in drop}
    for i, j in combinations(adj, 2):
        if set(edges[i]).intersection(edges[j]):
            adj[i].append(j)
            adj[j].append(i)
    check(2 * sum(t[i] for i in adj) == sum(map(len, adj.values())), "grid degree")
    choices = {i: set(range(t[i] + 1)) for i in adj}
    assigned = {}

    def visit():
        if not choices:
            return 1
        i = min(choices, key=lambda j: len(choices[j]))
        values = choices.pop(i)
        total = 0
        for x in values:
            assigned[i] = x
            weight = (-1) ** (t[i] - x) * comb(t[i], x)
            changed = []
            for j in adj[i]:
                if j in assigned:
                    weight *= x - assigned[j] if i > j else assigned[j] - x
                elif x in choices[j]:
                    choices[j].remove(x)
                    changed.append(j)
            total += weight * visit()
            for j in changed:
                choices[j].add(x)
            del assigned[i]
        choices[i] = values
        return total

    total = visit()
    denominator = prod(factorial(t[i]) for i in adj)
    check(total % denominator == 0, "nonintegral coefficient")
    return total // denominator


def prove(name, edges, pivot, order, expected, profile, repeated):
    I = range(len(edges))
    n = len(order)
    check(sorted(order) == list(range(n)), "vertex order")
    check(edges == sorted(set(edges)) and all(0 <= a < b < n for a, b in edges),
          "not a sorted simple graph")
    stars = [tuple(i for i in I if v in edges[i]) for v in range(n)]
    check(all(len(s) == 3 for s in stars), "not cubic")
    last = [max(order.index(a), order.index(b)) for a, b in edges]

    checked = 0

    def coeff(drop, powers):
        nonlocal checked
        inc = [tuple(i for i in stars[v] if i not in drop) for v in order]
        target = tuple(0 if i in drop else powers[i] for i in I)
        check(sum(target) == sum(len(s) * (len(s) - 1) // 2 for s in inc),
              "degree mismatch")

        @cache
        def visit(j, rem):
            if j == n:
                return int(not any(rem))
            total = 0
            for p, sign in TERMS[len(inc[j])]:
                r = list(rem)
                for i, d in zip(inc[j], p):
                    r[i] -= d
                    if not 0 <= r[i] <= 2 or (last[i] == j and r[i]):
                        break
                else:
                    total += sign * visit(j + 1, tuple(r))
            return total

        value = visit(0, target)
        visit.cache_clear()
        if "--grid" in sys.argv:
            check(grid(edges, drop, powers) == value, "grid disagreement")
            checked += 1
        return value

    def connected(s):
        reached = {pivot}
        while True:
            seen = {v for i in reached for v in edges[i]}
            more = {i for i in s if any(v in seen for v in edges[i])}
            if more == reached:
                return reached == set(s)
            reached = more

    def matching(s, need):
        if need == 0:
            yield ()
        elif len(s) >= need:
            i, rest = s[0], s[1:]
            disjoint = tuple(j for j in rest if set(edges[i]).isdisjoint(edges[j]))
            for tail in matching(disjoint, need - 1):
                yield (i,) + tail
            yield from matching(rest, need)

    matrix = [[coeff((), [2 - (e == i) + (e == j) for e in I])
               for j in I] for i in I]
    check(all(matrix[i][i] == 0 for i in I), "central coefficient")
    through = list(supports(matrix, pivot))
    check(len(through) == len(set(through)) == expected, "support count")
    live = [s for s in through if connected(s)]
    check(Counter(map(len, live)) == profile, "connected support counts")
    exceptional = set()
    for s in live:
        if len(s) == 3:
            exceptional.add(s)
            continue
        check(len(s) % 3 == 0, "unexpected support size")
        powers = [2 - (i in s) for i in I]
        for take in matching(s, len(s) // 3):
            check(set(take) <= set(s) and len(take) * 3 == len(s) and
                  len({v for i in take for v in edges[i]}) == 2 * len(take),
                  "not a matching of the required size")
            val = coeff(take, powers)
            if val:
                if "--rows" in sys.argv:
                    print(name, "support", s, "matching", take, "coefficient", val)
                break
        else:
            raise ValueError((name, "no witness", s))

    check(exceptional == {stars[v] for v in edges[pivot]}, "wrong exceptions")
    check(len(exceptional) == 2, "expected two stars")
    for v, value in zip(edges[pivot], repeated, strict=True):
        star = stars[v]
        check(0 not in star, "slack edge belongs to star")
        powers = [2 - 2 * (i in star) - (i == 0) for i in I]
        check(coeff(star[:2], powers) == value != 0, "repeated-star coefficient")
    if checked:
        print(name, "grid checks", checked)
    print(name, "pivot", edges[pivot], "supports", len(through),
          "connected", len(live), "matchings", len(live) - 2, "repeated", repeated)


def pairs(text):
    return [tuple(map(int, s)) for s in text.split()]


if __name__ == "__main__":
    check(set(sys.argv[1:]) <= {"--rows", "--grid"},
          "usage: check_diamond_seeds.py [--rows] [--grid]")
    prove("G8", pairs("01 02 03 12 14 25 36 37 46 47 56 57"), 6, list(range(8)),
          38, {3: 2, 6: 17, 9: 12, 12: 1}, (-1, 2))
    prove("N10", pairs("01 02 03 12 14 25 34 36 47 58 59 68 69 78 79"),
          11, list(range(10)), 229, {3: 2, 6: 27, 9: 83, 12: 32, 15: 1}, (-1, 1))
    faces = "102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728".split()
    dual = [(a, b) for a, b in combinations(range(16), 2)
            if len(set(faces[a]) & set(faces[b])) == 2]
    prove("G16", dual, 6, [0, 7, 6, 8, 1, 12, 13, 9, 11, 5, 14, 15, 2, 3, 4, 10],
          1858, {3: 2, 6: 16, 9: 102, 12: 378, 15: 410, 18: 146, 21: 20, 24: 1}, (-2, -2))
    print("PASS")
