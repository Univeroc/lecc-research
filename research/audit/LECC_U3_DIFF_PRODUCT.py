"""Test the truncated-product property of lowered Vandermondes for k <= 5.

Run with Python 3.10+, numpy and python-flint.
Use --detail to report the rank of every block.
"""

import argparse
from functools import cache
from itertools import combinations as ch
from itertools import combinations_with_replacement as cr
from itertools import permutations, product
from math import comb, factorial

import numpy as np
from flint import nmod_mat

p = 31
omega = next(a for a in range(2, p) if pow(a, 3, p) == p - 1 and pow(a, 2, p) != 1)


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@cache
def mons(k, d):
    return tuple(a for a in product(range(min(k, d + 1)), repeat=k) if sum(a) == d)


@cache
def delta(k):
    return {
        a: (-1) ** sum(x > y for j, x in enumerate(a) for y in a[j + 1 :])
        for a in permutations(range(k))
    }


def derivative(k, b):
    return {
        tuple(i - j for i, j in zip(a, b)): w
        for a, w in delta(k).items()
        if all(i >= j for i, j in zip(a, b))
    }


def addpoly(P, Q, c=1):
    D = P.copy()
    for a, x in Q.items():
        D[a] = D.get(a, 0) + c * x
        if not D[a]:
            del D[a]
    return D


def multiply(k, P, Q):
    D = {}
    for a, x in P.items():
        for b, y in Q.items():
            c = tuple(i + j for i, j in zip(a, b))
            if max(c) < k:
                D[c] = D.get(c, 0) + x * y
                if not D[c]:
                    del D[c]
    return D


@cache
def basis(k, d):
    N = k * (k - 1) // 2
    # Artin basis b_i < i+1
    return [
        (b, derivative(k, b))
        for b in product(*(range(j) for j in range(1, k + 1)))
        if sum(b) == N - d
    ]


def ordinary_matrix(k, i, j):
    L, M = basis(k, i), basis(k, j)
    polys = [
        multiply(k, P, Q)
        for a, (b, P) in enumerate(L)
        for c, (f, Q) in enumerate(M)
        if i != j or a <= c
    ]
    A = nmod_mat([[D.get(y, 0) % p for D in polys] for y in mons(k, i + j)], p)
    return A


def nullspace(A):
    X, h = A.nullspace()
    check(A.rank() + h == A.ncols(), "kernel dimension")
    if h:
        Y = nmod_mat([[int(X[a, b]) for b in range(h)] for a in range(A.ncols())], p)
        check(Y.rank() == h and A * Y == nmod_mat(A.nrows(), h, p), "kernel basis")
    return X, h


def symmetric_kernel(k, i, A):
    n = len(basis(k, i))
    X, h = nullspace(A)
    B = np.zeros((n, n, h), dtype=np.int32)
    row = 0
    for u, v in cr(range(n), 2):
        B[u, v] = [int(X[row, t]) for t in range(h)]
        if u == v:
            B[u, v] *= 2
        else:
            B[v, u] = B[u, v]
        row += 1
    check(row == A.ncols(), "symmetric index")
    return B % p


def pair_kernel(k, i, j, A):
    n = len(basis(k, i))
    m = len(basis(k, j))
    X, h = nullspace(A)
    if not h:
        return None
    B = np.array([[int(X[row, t]) for t in range(h)] for row in range(n * m)], dtype=np.int32)
    return ([0] * n, [0] * m, [0] * h, B.reshape((n, m, h)))


def cyclic_basis(k, i):
    check(k == 5, "cyclic split only applies to k=5")
    L = ebase(i)
    F = nmod_mat([[P.get(a, 0) for _, P in L] for a in mons(k, i)], p)
    check(F.rank() == len(basis(k, i)) == len(L), "eigenbasis rank")
    for r, P in L:
        check(rotate(P) == modulo({x: c * pow(omega, r, p) for x, c in P.items()}), "eigenvalue")
    return L


def tau(x):
    a, b, c, d, e = x
    return (c, a, b, e, d)


def rotate(F):
    return {tau(x): c for x, c in F.items()}


def modulo(F):
    return {x: c % p for x, c in F.items() if c % p}


def eigen(F, r):
    A = {}
    G = F
    for j in range(6):
        A = addpoly(A, G, pow(omega, (-r * j) % 6, p))
        G = rotate(G)
    return modulo(A)


def pivots(A):
    # independent columns
    R, h = A.rref()
    return [next(i for i in range(R.ncols()) if R[j, i]) for j in range(h)]


@cache
def ebase(i):
    basis_i = [F for b, F in basis(5, i)]
    L = []
    for r in range(6):
        E = [eigen(F, r) for F in basis_i]
        A = nmod_mat([[F.get(a, 0) for F in E] for a in mons(5, i)], p)
        for j in pivots(A):
            L.append((r, E[j]))
    check(len(L) == len(basis_i), "eigenbasis length")
    return L


def ebasis_product(i, j):
    A = cyclic_basis(5, i)
    B = cyclic_basis(5, j)
    n, m = len(A), len(B)
    rows = []
    coltypes = []
    for r in range(6):
        pairs = [
            (s, t) for s, (c, P) in enumerate(A) for t, (d, Q) in enumerate(B) if (c + d) % 6 == r
        ]
        if not pairs:
            continue
        eq = [multiply(5, A[s][1], B[t][1]) for s, t in pairs]
        K = nmod_mat([[P.get(v, 0) % p for P in eq] for v in mons(5, i + j)], p)
        C, h = nullspace(K)
        for a in range(h):
            W = np.zeros((n, m), dtype=np.int32)
            for z, (s, t) in enumerate(pairs):
                W[s, t] = int(C[z, a])
            rows.append(W)
            coltypes.append(r)
    return (
        ([a[0] for a in A], [a[0] for a in B], coltypes, np.stack(rows, axis=2)) if rows else None
    )


def split_kernel(M):
    X, Y, Z, _ = M
    cols = [(a, b) for a in range(len(Z)) for b in range(a, len(Z))]
    rows = [(a, b, u, v) for a, b in ch(range(len(X)), 2) for u, v in ch(range(len(Y)), 2)]
    for r in range(6):
        C = [(a, b) for a, b in cols if (Z[a] + Z[b]) % 6 == r]
        R = [(a, b, u, v) for a, b, u, v in rows if (X[a] + X[b] + Y[u] + Y[v]) % 6 == r]
        if C and not R:
            raise ArithmeticError("no relevant minors")
        if C:
            yield r, C, R


def qrank(M, C, R):
    _, _, _, K = M
    size = len(C)
    # A shuffled prefix is sufficient whenever its columns have full rank.
    rng = np.random.default_rng(57483)
    rng.shuffle(R)
    R = np.array(R, dtype=np.int32)
    C = np.array(C, dtype=np.int32)
    a, b = C.T
    tri = a != b

    def part(Q):
        i, j, s, t = Q.T

        def mult(r, c, u, v):
            A = K[r, c]
            B = K[u, v]
            return A[:, a] * B[:, b] + (A[:, b] * B[:, a]) * tri

        P = mult(i, s, j, t) - mult(i, t, j, s)
        return (P % p).tolist()

    initial = min(len(R), size + max(30, size // 6))
    W = part(R[:initial])
    rank = nmod_mat(W, p).rank()
    if rank == size:
        return rank, initial
    if initial < len(R):
        W.extend(part(R[initial:]))
        rank = nmod_mat(W, p).rank()
    return rank, len(R)


def cubiccheck(B, p):
    n, m, h = B.shape
    if n != m:
        raise ValueError()
    if not h:
        return 0, 0
    ac = np.array(list(cr(range(h), 3)), dtype=np.int32).T
    q = ac.shape[1]
    tri = list(ch(range(n), 3))
    rows = np.array(
        [(a, b, c, d, e, f) for ix, (a, b, c) in enumerate(tri) for d, e, f in tri[: ix + 1]],
        dtype=np.int32,
    )
    rng = np.random.default_rng(559)
    rng.shuffle(rows)

    def detblock(Q):
        a, b, c, d, e, f = Q.T
        A = B[a, d]
        W = B[a, e]
        C = B[a, f]
        D = B[b, d]
        E = B[b, e]
        F = B[b, f]
        G = B[c, d]
        H = B[c, e]
        I = B[c, f]
        M = 0
        for i, j, k in permutations(range(3)):
            x, y, z = ac[i], ac[j], ac[k]
            M += (
                A[:, x] * (E[:, y] * I[:, z] - F[:, y] * H[:, z])
                - W[:, x] * (D[:, y] * I[:, z] - F[:, y] * G[:, z])
                + C[:, x] * (D[:, y] * H[:, z] - E[:, y] * G[:, z])
            )
        return (M % p).tolist()

    W = []
    for start in range(0, len(rows), 128):
        W += detblock(rows[start : start + 128])
        if len(W) >= q + 128 and (len(W) - q - 128) % 512 < 128:
            rank = nmod_mat(W, p).rank()
            if rank == q:
                return rank, len(W)
            if len(W) > q * 10:
                break
    return nmod_mat(W, p).rank(), len(W)


def verify(k, detail):
    N = k * (k - 1) // 2
    dims = []
    for i in range(N + 1):
        L = basis(k, i)
        A = nmod_mat([[P.get(a, 0) % p for a in mons(k, i)] for _, P in L], p)
        check(A.rank() == len(L), "basis")
        dims.append(len(L))
    check(sum(dims) == factorial(k), "dimension")
    print("k", k, "dimensions", dims, flush=True)
    total = 0
    off = 0
    diag = 0
    null = 0
    maxh = 0
    for i in range(N + 1):
        for j in range(i, N + 1):
            if i == 0 or i + j < k:
                continue
            A = ordinary_matrix(k, i, j)
            h = A.ncols() - A.rank()
            total += 1
            maxh = max(h, maxh)
            if not h:
                null += 1
                if detail:
                    print(i, j, "injective", A.ncols(), flush=True)
                continue
            if i == j:
                B = symmetric_kernel(k, i, A)
                q = comb(h + 2, 3)
                rank, used = cubiccheck(B, p)
                check(rank == q, (k, i, "cubic rank", rank, q))
                diag += 1
                if detail:
                    print(i, i, "symmetric", h, "cubic rank", rank, "rows", used, flush=True)
            else:
                M = ebasis_product(i, j) if k == 5 else pair_kernel(k, i, j, A)
                check(M is not None and len(M[2]) == h, "block dimensions")
                q = comb(h + 1, 2)
                report = []
                for r, C, R in split_kernel(M):
                    rk, used = qrank(M, C, R)
                    check(rk == len(C), (k, i, j, r, "quadratic rank", rk, len(C)))
                    report.append((r, rk, used))
                check(sum(rk for _, rk, _ in report) == q, "coverage of quadratic columns")
                off += 1
                if detail:
                    print(
                        i,
                        j,
                        "ordinary",
                        h,
                        "quadratic rank",
                        q,
                        "(weight,rank,rows)",
                        report,
                        flush=True,
                    )
    check(total == null + off + diag, "accounting")
    print(
        "checked",
        total,
        "injective",
        null,
        "quadratic",
        off,
        "cubic",
        diag,
        "largest kernel",
        maxh,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    for k in (2, 3, 4, 5):
        verify(k, args.detail)
    print("All product tests passed.")
