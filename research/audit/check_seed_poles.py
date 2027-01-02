"""Check simultaneous 53-compatible replacements on the three cubic seeds.
Python 3.10+, standard library. Run from any directory. The earlier seed
coefficient routines are loaded from check_diamond_transfer.py alongside this file.
No reliance on a numerical limit on the palette.
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from runpy import run_path
import argparse

seed = run_path(str(Path(__file__).with_name("check_diamond_transfer.py")))
check, EDGES = seed["check"], seed["EDGES"]
signed_perms = seed["signed_perms"]
star_coefficient, grid_column, row_proof = (
    seed["star_coefficient"], seed["grid_column"], seed["row_proof"])

POLES = {
    "double": ([(0, 2, 3), (1, 2, 3)], (1, 1, 0, 0)),
    "serial": ([(0, 2, 3), (4, 2, 3), (4, 5, 6), (1, 5, 6)],
               (1, 1, 0, 0, 1, 0, 0)),
    "diagonal": ([(0, 2, 3), (1, 4, 5), (2, 6, 7), (4, 6, 7),
                  (3, 8, 9), (5, 8, 9)], (1, 1, 0, 0, 0, 0, 2, 2, 2, 2)),
}


def local():
    for name, (slots, lam) in POLES.items():
        m, n = len(lam), len(slots)
        T = Counter()
        for ps in product(signed_perms(3), repeat=n):
            sig = 1
            ex = [0]*m
            for (perm, sgn), star in zip(ps, slots):
                sig *= sgn
                for i, a in zip(star, perm):
                    ex[i] += a
            T[tuple(ex)] += sig
        check(m % 3 == 1 and 2*m == 3*n + 2, name)
        for b in (1, 2):
            for p, q in product(range(b+1), range(3)):
                def K(i=-1, j=-1):
                    t = [b-p, 2-q] + [2]*(m-2)
                    if i >= 0:
                        t[i] -= 1
                    if j >= 0:
                        t[j] += 1
                    return T[tuple(t)] % 3
                tag = name, b, p, q
                check(K() == int(p+q == b), tag)
                for j in range(m):
                    check(K(j) == int(p+q == b-1), (tag, "row", j))
                    check(K(-1, j) == int(p+q == b+1), (tag, "col", j))
                    check(sum(K(i, j) for i in range(m)) % 3 == lam[j]*(p+q == b),
                          (tag, "sum", j))
                    check(K(0, j) == (p+q == b and (j == 0 or p < b)), (tag, "pin", j))
        print(name, "signed products", 6**n, "profiles", 15, "edges", m)


def list_checks():
    # 0,1 are the two marked names, 2 can be observed, 6,7 are private.
    # For external connector lists there are at most six names in addition
    # to the named ones. For the unmarked double we allow three named ones.
    sky = tuple(range(6))+(8, 9, 10)
    data = {
        "double": [(0, 1, 2)]*2,
        "serial": [(0, 1, 6)]*2 + [(1, 6, 7)] + [(0, 1, 7)]*2,
        "diagonal": [(0, 1, 6)]*2 + [(0, 1, 7)]*2 +
                    [(1, 6, 7)]*2 + [(0, 6, 7)]*2,
    }
    for name, internals in data.items():
        slots = POLES[name][0]
        n = 0
        for A, B in product(combinations(sky, 3), repeat=2):
            f = Counter(c for L in [A, B]+internals for c in L)
            check(any(x % 3 for x in f.values()), (name, A, B))
            n += 1
        bad = set()
        good = set()
        for inner in product(*internals):
            used = (-2, -1)+inner
            if not all(len({used[i] for i in star}) == 3 for star in slots):
                continue
            for x, y in product(sky, repeat=2):
                row = (x, y)+inner
                if all(len({row[i] for i in star}) == 3 for star in slots):
                    good.add((x, y))
        bad = set(product(sky, repeat=2)) - good
        desired = {"double": {(i,j) for i,j in product(range(3), repeat=2) if i!=j},
                   "serial": {(0,0), (0,1), (1,0)},
                   "diagonal": {(0,0), (1,1)}}[name]
        check(bad == desired, (name, bad))
        print(name, "tested list pairs", n, "forbidden", sorted(bad))


# For the last two cases the available proof uses a pair of columns.
TWO = {("G16", 16, 11): (0, 8), ("G16", 18, 9): (1, 5)}


def verify(name, cross, show):
    edges = EDGES[name]
    n, m = 1+max(map(max, edges)), len(edges)
    stars = [tuple(i for i, edge in enumerate(edges) if v in edge) for v in range(n)]
    check(sorted(set(edges)) == edges and all(u < v for u, v in edges), "simple seed")
    check(all(len(s) == 3 for s in stars), "cubic seed")
    order = (0, 7, 6, 8, 1, 12, 13, 9, 11, 5, 14, 15, 2, 3, 4, 10) if n == 16 else tuple(range(n))
    check(sorted(order) == list(range(n)), "vertex order")
    counts = Counter()
    for e in range(m):
        keep = [i for i in range(m) if i != e]
        for w in edges[e]:
            b = [2-(i in stars[w]) for i in range(m)]
            b[e] = 0
            matrix = [[0]*m for _ in edges]
            for j in keep:
                col = grid_column(edges, e, b, j)
                for i in keep:
                    matrix[i][j] = col[i]
                    if cross:
                        t = b[:]
                        t[i] -= 1
                        t[j] += 1
                        val = star_coefficient(stars, order, e, t)
                        check(val == col[i], (name, e, w, i, j, val, col[i]))
            check(all(matrix[i][i] == 0 for i in keep), "central")
            pair = TWO.get((name, e, w))
            cols, weights = row_proof(matrix, pair or keep, 2 if pair else 1)
            check(pair is None or cols == pair, (name, e, w, "columns"))
            check(all(i in keep for i, _ in weights), "deleted row")
            # Recheck on the full matrix, not just on the requested columns.
            for j in keep:
                check(sum(x*matrix[i][j] for i, x in weights) % 3 == int(j in cols),
                      (name, e, w, j))
            g = []
            if pair:
                for j in cols:
                    v = w if j in stars[w] else edges[j][0]
                    a = tuple(star_coefficient(stars, order, e, b, (v, j, p))
                              for p in range(b[j]+1))
                    check(sum(a) == 0 and a[-1] % 3, (name, e, w, j, a))
                    g.append((j, v, a))
            counts[len(cols)] += 1
            if pair or show:
                print(name, e, w, "columns", cols, "pins", g, "weights", weights)
    print(name, "units", counts[1], "pairs", counts[2], "entries", 2*m*(m-1)**2)
    return sum(counts.values())


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cross-check", action="store_true",
                    help="confirm all interpolation entries by independent signed expansion")
    ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    local()
    list_checks()
    check(sum(verify(name, a.cross_check, a.show) for name in EDGES) == 102, "scope")
