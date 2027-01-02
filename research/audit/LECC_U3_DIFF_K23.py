"""Check identities and a few concrete scalar-weight spaces for K_{2,3}.

Run with Python 3.10+ and SymPy. The proof in the companion report does not
depend on finite enumeration. Here only the h=1 pattern representatives and
a few additional assignments receive direct exact column-space checks.
"""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

import sympy as sp
from sympy.polys.matrices import DomainMatrix


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def signed(r):
    return (-1) ** sum(i > j for n, i in enumerate(r) for j in r[n + 1 :])


def matrix(x, a, b, c, d):
    u = [0, -1, x - a, a * x - c]
    v = [0, -1, x - b, b * x - d]
    return [[u[i] * v[j + 1] - u[i + 1] * v[j] for j in range(3)] for i in range(3)]


def identities():
    X = sp.symbols("x:3")
    a, b = sp.symbols("a:3"), sp.symbols("b:3")
    c, d = sp.symbols("c:3"), sp.symbols("d:3")
    m = [matrix(*r) for r in zip(X, a, b, c, d)]
    pm = [(r, signed(r)) for r in permutations(range(3))]
    q = sp.Poly(
        sum(p * z * prod(m[i][f[i]][g[i]] for i in range(3)) for f, p in pm for g, z in pm),
        *X,
    )
    test = 0
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        quad = sum(a) - sum(b) - 3 * (a[i] - b[i])

        def part(r, t, i=i, j=j, l=l):
            return 2 * r[j] * r[l] - r[i] * (r[j] + r[l]) + 2 * t[i] - t[j] - t[l]

        lin = part(a, c) - part(b, d)
        test += quad * (X[i] ** 2 + X[j] * X[l]) + lin * X[i]
    check(sp.Poly(test, *X) + q.coeff_monomial(1) == q, "all nonconstant coefficients")
    print("Two-hub contraction identity over Z: passed")
    x, y, u, v = sp.symbols("x y u v")
    check(
        sp.expand((x - u) * (y - v) - (x - v) * (y - u) - (u - v) * (x - y)) == 0,
        "h=2 swap",
    )
    i, j, l = a
    r, s, t = b

    def det(w):
        return sp.Matrix([[1, p + q, p * q] for p, q in zip(a, w)]).det()

    check(
        sp.expand(
            det((r, s, t))
            - det((s, r, t))
            + (r - s) * (2 * i * j - (i + j) * (l + t) + 2 * l * t)
        )
        == 0,
        "h=3 swap",
    )
    print("Private-colour swap identities over Z: passed")


def pair_shapes():
    """Up to permutation of three columns and of at most six common colours."""
    done = set()
    for c in combinations_with_replacement(combinations(range(6), 2), 3):
        n = len(set(sum(c, ())))
        if set(sum(c, ())) != set(range(n)):
            continue
        if any(
            tuple(sorted(tuple(sorted(p[i] for i in v)) for v in c)) in done
            for p in permutations(range(n))
        ):
            continue
        done.add(c)
    return sorted(done)


def proper(a, b):
    for r in product(*a):
        if len(set(r)) != 3:
            continue
        for s in product(*b):
            if len(set(s)) == 3 and all(x != y for x, y in zip(r, s)):
                yield r, s


def values(c, h):
    common = set.intersection(*map(set, c))
    if h == 1 and len(common) < 2:
        return [(sum(v), prod(v)) for v in c]
    if h == 2:
        return [(v[0], 0) for v in c]
    return [(0, 0)] * 3


def rank(mat):
    return DomainMatrix.from_list_sympy(len(mat), 27, mat).rank()


def concrete(c, h):
    z = [1, 3, 7, 17, 53, 67, 89, 113, 157, 173, 229, 257]
    cols = [tuple(z[i] for i in v) for v in c]
    a = [v + tuple(z[6 : 6 + h]) for v in cols]
    b = [v + tuple(z[9 : 9 + h]) for v in cols]
    exps = list(product(range(3), repeat=3))
    rows = []
    for r, s in proper(a, b):
        f = [[x * y, -x - y, 1] for x, y in zip(r, s)]
        rows.append([prod(q[j] for q, j in zip(f, e)) for e in exps])
    shifts = values(cols, h)
    t = [[[1, 0, 0], [-u, 1, 0], [v, -u, 1]] for u, v in shifts]
    target = [
        sum(
            signed(p) * prod(t[i][p[i]][e[i]] for i in range(3)) for p in permutations(range(3))
        )
        for e in exps
    ]
    r = rank(rows)
    check(any(target) and rank(rows + [target]) == r, (c, h, r))
    print(f"h={h}, C={c}, live={len(rows)}, scalar span rank={r}, target in span")


if __name__ == "__main__":
    identities()
    shapes = pair_shapes()
    check(len(shapes) == 8, "h=1 shape count")
    for v in shapes:
        concrete(v, 1)
    for v in [(0, 0, 0), (0, 0, 1), (0, 1, 2)]:
        concrete(tuple((i,) for i in v), 2)
    concrete(((), (), ()), 3)
    print("All checks passed.")
