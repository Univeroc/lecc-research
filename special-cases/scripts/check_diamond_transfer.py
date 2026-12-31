"""Three cubic seeds with independent diamond chains. Python 3.10+, standard library.
Use --cross-check to re-evaluate every seed entry by signed star expansion.
Use --show to print all witnesses. Edge numbers start at zero.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def check(truth, why):
    if not truth:
        raise ArithmeticError(why)


FACES = "102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728".split()
EDGES = {
    "G8": [tuple(map(int, p)) for p in "01 02 03 12 14 25 36 37 46 47 56 57".split()],
    "N10": [tuple(map(int, p)) for p in "01 02 03 12 14 25 34 36 47 58 59 68 69 78 79".split()],
    "G16": [(i,j) for i,j in combinations(range(16), 2) if len(set(FACES[i]) & set(FACES[j])) == 2],
}
# Each line gives the schedule, the auxiliary edge for its final step and
# the two pinned decompositions of C at the smaller end of that edge.
PLANS = {
    "G8": ([11,10,9,7,4,3,0,6,5,1,8,2], 8, [(1,1,-2),(-2,1,1)]),
    "N10": ([14,13,12,10,7,6,3,2,9,8,5,4,1,11,0], 11, [(-1,-1,2),(2,-1,-1)]),
    "G16": ([23,22,21,20,19,18,17,16,10,15,4,14,13,12,11,9,8,7,6,1,3,2,5,0],
            5, [(2,0,-2),(-2,0,2)]),
}


@lru_cache(None)
def signed_perms(n):
    return [(perm, (-1)**sum(a > b for a,b in combinations(perm, 2)))
            for perm in permutations(range(n))]


def diamond_table():
    """Expand the four new Vandermonde factors once, exactly over Z."""
    terms = Counter()
    stars = [(0,2,3), (1,4,5), (2,4,6), (3,5,6)]
    for state in product(signed_perms(3), repeat=4):
        power = [0]*7
        sign = 1
        for (perm, parity), star in zip(state, stars):
            sign *= parity
            for i, x in zip(star, perm):
                power[i] += x
        terms[tuple(power)] += sign
    for b in (1, 2):
        for p,q in product(range(b+1), range(3)):
            def K(i, j):
                target = [b-p, 2-q, 2, 2, 2, 2, 2]
                if i != -1:
                    target[i] -= 1
                if j != -1:
                    target[j] += 1
                return terms[tuple(target)] % 3
            why = ("local", b, p, q)
            check(K(-1, -1) == 2*(p+q == b), why)
            for j, lam in enumerate((2,2,0,0,0,0,2)):
                check(K(-1, j) == 2*(p+q == b+1), why)
                check(K(j, -1) == 2*(p+q == b-1), why)
                check(sum(K(i, j) for i in range(7)) % 3 == lam*(p+q == b), why)
                if b == 2 and p+q == 2:
                    check(K(0, j) == (2 if j == 0 or p != 2 else 0), why)
    print("Local identities OK: 6^4 terms, 15 boundary assignments.", flush=True)


def star_coefficient(stars, order, skip, target, pin=None):
    """Frontier DP. A stored edge awaits the exponent from its second end."""
    states = {(): 1}
    for v in order:
        star = tuple(i for i in stars[v] if i != skip)
        nxt = defaultdict(int)
        for perm, sign in signed_perms(len(star)):
            if pin is not None and pin[0] == v and perm[star.index(pin[1])] != pin[2]:
                continue
            for key, value in states.items():
                if not value:
                    continue
                need = dict(key)
                for i, power in zip(star, perm):
                    if i in need:
                        if need.pop(i) != power:
                            break
                    elif power <= target[i]:
                        need[i] = target[i]-power
                    else:
                        break
                else:
                    nxt[tuple(sorted(need.items()))] += sign*value
        states = nxt
    return states.get((), 0)


def grid_column(edges, e, b, j):
    """Interpolate every (X_i-t_i)P on 0..t. The deleted coordinate is padded with zero."""
    keep = [i for i in range(len(edges)) if i != e]
    adj = {i: [h for h in keep if h != i and set(edges[i]) & set(edges[h])] for i in keep}
    t = b[:]
    t[j] += 1
    check(sum(t[i] for i in keep) == 1+sum(map(len, adj.values()))//2, "degree")
    den = prod(factorial(t[i]) for i in keep)
    choices = {i: set(range(t[i]+1)) for i in keep}
    z, num = {}, [0]*len(edges)

    def visit(weight):
        if not choices:
            for i in keep:
                num[i] += weight*(z[i]-t[i])
            return
        i = min(choices, key=lambda h: len(choices[h]))
        options = choices.pop(i)
        for x in options:
            z[i] = x
            w = weight*comb(t[i], x)*(-1)**(t[i]-x)
            changed = []
            for h in adj[i]:
                if h not in choices:
                    w *= (x-z[h]) if h < i else (z[h]-x)
                elif x in choices[h]:
                    choices[h].remove(x)
                    changed.append(h)
            visit(w)
            for h in changed:
                choices[h].add(x)
            del z[i]
        choices[i] = options

    visit(1)
    check(all(a % den == 0 for a in num), "interpolation division")
    return [a//den for a in num]


def row_proof(matrix, valid, max_size):
    """Produce weights for a single unit vector or a sum of two distinct units."""
    basis = {}
    m = len(matrix)
    for i, row in enumerate(matrix):
        v = [x % 3 for x in row] + [int(j == i) for j in range(m)]
        for j,u in sorted(basis.items()):
            if v[j]:
                v = [(x-v[j]*y) % 3 for x,y in zip(v,u)]
        if not any(v[:m]):
            continue
        pivot = next(j for j,x in enumerate(v) if x)
        v = [(x*v[pivot]) % 3 for x in v]
        for j,u in list(basis.items()):
            if u[pivot]:
                basis[j] = [(x-u[pivot]*y) % 3 for x,y in zip(u,v)]
        basis[pivot] = v
    # Try both pivot and nonpivot target coordinates. Explicitly multiply
    # the resulting weights by the original integer matrix.
    for size in range(1, max_size+1):
        for cols in combinations(sorted(valid), size):
            rows = [basis[j] for j in cols if j in basis]
            weights = [sum(r[m+i] for r in rows) % 3 for i in range(m)]
            if all(sum(a*row[j] for a,row in zip(weights,matrix)) % 3 == int(j in cols)
                   for j in range(m)):
                return cols, [(i,a) for i,a in enumerate(weights) if a]
    raise ArithmeticError(("missing row certificate", valid))


def verify(name, cross, show):
    edges = EDGES[name]
    schedule, f, pinned = PLANS[name]
    n, m = 1+max(map(max, edges)), len(edges)
    stars = [tuple(i for i,edge in enumerate(edges) if v in edge) for v in range(n)]
    check(sorted(set(edges)) == edges and all(u < v for u,v in edges), "simple seed")
    check(all(len(star) == 3 for star in stars), "cubic seed")
    check(sorted(schedule) == list(range(m)), "schedule")
    check(not set(edges[f]) & set(edges[schedule[-1]]), "final auxiliary edge")
    order = (0,7,6,8,1,12,13,9,11,5,14,15,2,3,4,10) if n == 16 else tuple(range(n))
    check(sorted(order) == list(range(n)), "vertex order")
    sizes = Counter()
    for pos,e in enumerate(schedule):
        keep = [i for i in range(m) if i != e]
        later = schedule[pos+1:]
        for side,w in enumerate(edges[e]):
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
            check(all(matrix[i][i] == 0 for i in keep), (name, e, w, "central coefficient"))
            cols, weights = row_proof(matrix, later or [f], 2 if later else 1)
            sizes[len(cols)] += 1
            check(all(i in keep for i,a in weights), "deleted row")
            if show:
                print(f"{name} e={e} w={w} target={cols} weights={weights}")
            if not later:
                g = tuple(star_coefficient(stars, order, e, b, (edges[f][0],f,p))
                          for p in range(3))
                check(cols == (f,) and g == pinned[side] and sum(g) == 0 and g[2] % 3,
                      (name, e, w, f, g))
                print(f"{name} final e={e} w={w} f={f} g={g}")
    count = 2*m*(m-1)**2
    print(f"{name}: {count} entries, {sizes[1]} units, {sizes[2]} pairs.", flush=True)
    return count, sum(sizes.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-check", action="store_true", help="also expand all stars")
    parser.add_argument("--show", action="store_true", help="print row combinations mod 3")
    args = parser.parse_args()
    diamond_table()
    checks = [verify(name, args.cross_check, args.show) for name in PLANS]
    total, proofs = map(sum, zip(*checks))
    check((total, proofs) == (34176, 102), (total, proofs))
    print(f"PASS: {total} seed matrix entries, {proofs} row proofs, 6 pinned triples.")
    print("Independent expansion of all entries:", "PASS" if args.cross_check else "skipped")


if __name__ == "__main__":
    main()
