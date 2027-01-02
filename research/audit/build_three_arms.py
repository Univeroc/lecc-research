"""Find local distributions for NEARLY_BIPARTITE_THREE.md. Requires SciPy.

The output is untrusted. Run check_three_arms.py separately using only the
Python standard library. No floating point numbers occur in the certificate.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
from math import floor

import numpy as np
from scipy.optimize import linprog

MASKS = (3, 5, 6, 1, 2, 4, 7)
PERMS = tuple(permutations(range(3)))
HERE = Path(__file__).resolve().parent
D = 15


@lru_cache(None)
def can_finish(counts, ranks):
    if max(ranks) < 0:
        return True
    for arm, r in enumerate(ranks):
        if r >= sum(q for m, q in zip(MASKS, counts) if (m >> arm) & 1):
            return False
    for a, (m, n) in enumerate(zip(MASKS, counts)):
        if not n:
            continue
        arms = [i for i, r in enumerate(ranks) if r >= 0 and (m >> i) & 1]
        left = counts[:a] + (n - 1,) + counts[a+1:]
        for order in permutations(arms):
            r = list(ranks)
            for i in order:
                winner = tuple(-1 if j == i else x for j, x in enumerate(r))
                if not can_finish(left, winner):
                    break
                if r[i] == 0:
                    return True
                r[i] -= 1
            else:
                if can_finish(left, tuple(r)):
                    return True
    return False


def menu():
    found = []
    for size in range(3, 7):
        for seq in combinations_with_replacement(range(7), size):
            q = tuple(seq.count(i) for i in range(7))
            if q[6] > 1 or any(all(x <= y for x, y in zip(p, q)) for p in found):
                continue
            if any(can_finish(q, r) for r in PERMS):
                found.append(q)
    return np.array(found, dtype=int)


def cases():
    # Small stars are parameterised by disjoint membership classes.
    for d in range(4, D):
        for h in (0, 1):
            s = d - h
            for x in range(s+1):
                for y in range(min(x, s-x)+1):
                    for z in range(1 if h else y+1):
                        c = np.array([x, y, z, s-x-y, s-x-z, s-y-z, h])
                        yield ('S', d, x, y, z, h), c, 6*(np.outer(c, c)-np.diag(c)), d*(d-1)
    # Rows give twice the membership contributions of the six layer types.
    layers = np.array([[0, 0, 0, 2, 2, 2, 0], [2, 0, 0, 0, 0, 2, 0],
                       [0, 2, 0, 0, 2, 0, 0], [0, 0, 2, 2, 0, 0, 0],
                       [1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2]])
    for h in (0, 1):
        for t in range(1 if h else D+1):
            for u in range(D-h-t+1):
                a = D-h-t-u
                for y in range(a//2+1):
                    for z in range(1 if h else min(y, a-2*y)+1):
                        x = a-y-z
                        n = np.array([u, x, y, z, t, h])
                        w = n @ layers
                        b = np.outer(w, w) - (layers.T*n) @ layers
                        yield ('L', u, x, y, z, t, h), (w+1)//2, 6*b, 4*D*D


def build():
    q = menu()
    moments = q[:, :, None] * q[:, None, :] - np.eye(7, dtype=int) * q[:, :, None]
    lines = []
    for name, cap, numer, denom in cases():
        ok = np.all(q <= cap, axis=1)
        a = moments[ok].reshape(-1, 49).T
        result = linprog(-np.ones(ok.sum()), A_ub=a, b_ub=numer.ravel()/denom,
                         bounds=(0, 10), method='highs')
        if not result.success:
            raise RuntimeError((name, result.message))
        weights = [max(0, floor(prob*10**6)) for prob in result.x]
        if sum(weights) < 10**6:
            raise RuntimeError(('insufficient mass', name))
        parts = [''.join(map(str, row))+'='+str(p) for row, p in zip(q[ok], weights) if p]
        lines.append(' '.join(map(str, name))+' | '+' '.join(parts))
    out = HERE/'three_arms.cert'
    out.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    print(f'lookup menu {len(q)}, certificate rows {len(lines)}')


if __name__ == '__main__':
    build()
