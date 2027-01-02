"""Second check of the product certificates, Python 3.10+ with NumPy.

Source of the rows is an expansion of original ordered stars, in a
different vertex order. Modulo three row operations use dense arrays.
The catalogue and the meaning of the coefficients are shared with C++.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import argparse
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_signed_pairs import read6, stars, pairs, by_matchings, require

PERMS = [(p, (-1)**sum(a > b for a, b in combinations(p, 2)))
         for p in permutations(range(3))]


def coefficients(E, S):
    """Sum over original star permutations; record exponents <2 and >2."""
    n, m = len(S), len(E)
    left = list(reversed(range(n)))
    known = set()
    plans = []
    while left:
        v = max(left, key=lambda v: sum(j in known for j in S[v]))
        old = [(i, j) for i, j in enumerate(S[v]) if j in known]
        new = [(i, j) for i, j in enumerate(S[v]) if j not in known]
        plans.append((old, new))
        known.update(S[v])
        left.remove(v)
    out = Counter()
    index = [-1]*m

    def rec(depth, low, high, sign):
        if depth == n:
            if len(low) == len(high) == 2:
                out[tuple(sorted(low)), tuple(sorted(high))] += sign
            return
        prev, later = plans[depth]
        for p, flip in PERMS:
            q, h = low, high
            for i, e in prev:
                s = p[i]+index[e]
                if s == 2:
                    continue
                if s < 2 and len(q) <= s:
                    q = q + (e,)*(2-s)
                elif s == 3 and len(h) < 2:
                    h = h + (e,)
                else:
                    break
            else:
                for i, e in later:
                    index[e] = p[i]
                rec(depth+1, q, h, sign*flip)

    rec(0, (), (), (-1)**(n//2))
    return out


def nullspace(A):
    B = A.copy() % 3
    # Coordinate rows span the dual quotient. Pivot from the last column.
    cols = []
    i = 0
    for j in reversed(range(B.shape[1])):
        sel = np.where(B[i:, j])[0]
        if not len(sel):
            continue
        h = i+sel[-1]
        B[[i, h]] = B[[h, i]]
        B[i] = B[i]*B[i, j] % 3
        rows = np.where(B[:, j])[0]
        rows = rows[rows != i]
        B[rows] = (B[rows]-B[rows, j, None]*B[i]) % 3
        cols.append(j)
        i += 1
    free = [i for i in range(B.shape[1]) if i not in cols]
    K = np.eye(B.shape[1], dtype=np.int64)[free]
    K[:, cols] = -B[:i, free].T % 3
    require(not np.any((A @ K.T) % 3), 'dual equations')
    return K.T


def evaluate(s, fields):
    E = read6(s)
    S = stars(E)
    m = len(E)
    sf = by_matchings(E, S)
    require(len(sf) == fields[0] and sum(a for a, _ in sf) == 0 and sf, 'ordinary sign')
    N = np.array(pairs(m, sf), dtype=np.int64)
    require(int((~np.any(N % 3, axis=1)).sum()) == fields[-1], 'inactive')
    require(m-nullspace(N).shape[1] == fields[1], 'linear rank')
    data = coefficients(E, S)
    keys = list(combinations_with_replacement(range(m), 2))
    n = len(keys)
    def idx(i, j):
        return keys.index((min(i, j), max(i, j)))
    Q = np.array([[data[u, v] for v in keys] for u in keys], dtype=np.int64)
    require(n-nullspace(Q).shape[1] == fields[2], 'quadratic rank')
    A = Q.copy()
    def multiple(row):
        T = np.zeros((m, n), dtype=np.int64)
        for j in range(m):
            for k in range(m):
                T[k, idx(j, k)] += row[j]
        return T
    A = np.vstack([A] + [multiple(v) for v in N])
    require(n-nullspace(A).shape[1] == fields[4], 'combined rank')
    added = []
    for turn in range(m+1):
        quo = nullspace(A)
        if not np.all(quo.any(axis=1)):
            return 'product', turn
        bins = {}
        for (i, j), z in zip(keys, quo):
            t = tuple(z)
            if tuple((-z) % 3) in bins:
                return 'opposite', turn
            bins.setdefault(t, []).append((i, j))
        # Equal products imply equality of the two multisets of true tables.
        extra = []
        for group in bins.values():
            for (i, j), (g, h) in combinations(group, 2):
                if i == j or g == h:
                    extra.extend([(i, j), (i, g), (i, h)])
                if i == g:
                    extra.append((j, h))
                if i == h:
                    extra.append((j, g))
                if j == g:
                    extra.append((i, h))
                if j == h:
                    extra.append((i, g))
        rank = n-quo.shape[1]
        base = np.eye(m, dtype=np.int64)
        for i, j in sorted(set(extra)):
            if i != j and (i, j) not in added:
                A = np.vstack((A, multiple(base[i]-base[j])))
                added.append((i, j))
        if n-nullspace(A).shape[1] == rank:
            return 'uncertified', turn
    raise ArithmeticError('no stabilization')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    rows = (HERE/'verification_signed_products.txt').read_text('ascii').splitlines()
    stats = Counter()
    for i, line in enumerate(rows):
        s, *v = line.split()
        a = list(map(int, v))
        if not (args.all or a[11] >= 10 or i in (0, 3, 7, 20, 307)):
            continue
        how, step = evaluate(s, a)
        print(i+1, s, how, step, flush=True)
        require((how != 'uncertified') == bool(a[11]), 'different status')
        stats[how, step] += 1
    print('checked', sum(stats.values()), sorted(stats.items()))
    print('OK')
