"""Finite checks of the root-of-unity averages in LECC_SIGNED_EXCHANGE.md.
Run with python -X utf8 audit/verify_signed_exchange.py. Standard library only.
No list-edge-colouring solver. No numerical roots of unity.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod
from random import Random


@lru_cache(None)
def unnormalised(k, powers):
    # Sum over injections. Start with the last variable free, then forbid
    # the values already used one at a time. Those forbidden cases are disjoint.
    if not powers:
        return 1
    others, s = powers[:-1], powers[-1]
    val = (0 if s % k else k) * unnormalised(k, others)
    for i, t in enumerate(others):
        val -= unnormalised(k, tuple(sorted(others[:i] + (s+t,) + others[i+1:])))
    return val


def avg(k, *powers):
    by_row = {}
    for i, e in powers:
        by_row[i] = by_row.get(i, 0) + e
    v = tuple(sorted(e for e in by_row.values() if e))
    return Q(unnormalised(k, v), prod(range(k-len(v)+1, k+1)))


def check(k, a, b, rng):
    rows = range(k)
    p, q = k-1, k-2
    I = int(a == b)
    # Values for all three complete homogeneous polynomials on each row.
    X, h, g = ([rng.randrange(-8, 9) for _ in rows] for _ in range(3))
    Y = [x*x-t for x, t in zip(X, h)]
    H, U = sum(h), sum(X)
    all_h = H + sum(X[i]*X[j] for i, j in combinations(rows, 2))
    W = [[(1, ())],
         [(X[i], ((i,-1),)) for i in rows],
         [(h[i], ((i,-2),)) for i in rows] +
         [(X[i]*X[j], ((i,-1),(j,-1))) for i,j in combinations(rows,2)],
         [(g[i], ((i,-3),)) for i in rows] +
         [(h[i]*X[j], ((i,-2),(j,-1))) for i in rows for j in rows if i != j] +
         [(X[i]*X[j]*X[l], ((i,-1),(j,-1),(l,-1))) for i,j,l in combinations(rows,3)]]
    def M(r, s, d):
        return sum(c*avg(k, (a,r),(b,s),*es) for c, es in W[d])
    for j in (1,2):
        assert p*M(j,-j,0) == k*I - 1
        assert p*M(-j,j,0) == k*I - 1
    target = 2*U - k*(X[a]+X[b]) + I*k*(k*X[a]-U)
    assert p*q*M(-1,2,1) == p*q*M(2,-1,1) == target
    assert p*q*M(1,1,2) == 2*all_h + k*(
        Y[a]+Y[b]-U*(X[a]+X[b])+p*X[a]*X[b] + I*(U*X[a]-k*Y[a]-H))
    assert p*q*(M(1,2,3)-M(2,1,3)) == k*(
        U*(h[a]-h[b]) - H*(X[a]-X[b]) - k*(h[a]*X[b]-h[b]*X[a]))
    # Directly expand normalised nonconstant slots with independent edge data.
    e, f = ([1]+[rng.randrange(-8,9) for _ in range(3)] for _ in range(2))
    def coefficient(r, i, t):
        if i == r:
            return 0  # constant slot projected out via the marginal equation
        return (-1)**i * (k*int(i <= r)-r) * t[i]
    def slot(r, s):
        return sum(coefficient(r,i,e)*coefficient(s,j,f)*M(r-i,s-j,3-i-j)
                   for i in range(4) for j in range(4-i))
    x, y, w = e[1:]
    u, v, z = f[1:]
    assert slot(1,2)-slot(2,1) == (
        p*q*(M(1,2,3)-M(2,1,3)) + p*q*(x-u)*M(1,1,2)
        + q*(v-y)*M(-1,2,1) + (q*(y*u-x*v)-k*(w-z))*M(1,-1,0))
    if k == 3:
        P = 2*H - sum(t*t for t in X)
        assert 2*X[a]*X[b] == (2*H-P-U*U+2*U*(X[a]+X[b])-2*(X[a]**2+X[b]**2)
            + I*(6*X[a]**2-4*U*X[a]-2*H+U*U+P))


if __name__ == "__main__":
    rng = Random(170500484)
    for k in range(3, 17):
        for b in (0, 1):
            for _ in range(5):
                check(k,0,b,rng)
        print("k",k,"both row types OK")
