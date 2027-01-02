"""Small exact checks of the divided-difference obstruction, with no CAS.
A certificate of full rank modulo p proves full column rank over Q.
This script is optional and is not a step of the general proof.
"""
from itertools import combinations_with_replacement
from collections import Counter
import sys

P = 1009


def shapes(w, low=(1, 1)):
    """Sorted (number of names, number marked) blocks of total weight w."""
    if w == 0:
        yield ()
    for s in range(1, w + 1):
        for d in range(int(s == 1), min(w-s, s)+1):
            if (s, d) >= low:
                for tail in shapes(w-s-d, (s, d)):
                    yield ((s, d),) + tail


def tests(shape):
    """Each connected block requires only a spanning star of differences."""
    edges, n = [], 0
    for size, marked in shape:
        edges.extend((n, n+j) for j in range(1, size))
        edges.extend((n+j, n+j) for j in range(marked))
        n += size
    return n, edges


def columns(n, k):
    for j in range(k):
        for index in combinations_with_replacement(range(n), k-1-j):
            yield j, index


def eqns(n, edges, k):
    """Rows indexed by a forbidden pair and a coefficient of a name monomial."""
    for x, y in edges:
        rows = {}
        for col, (j, alpha) in enumerate(columns(n, k)):
            for t in range(j+1):
                index = tuple(sorted(alpha + (x,)*t + (y,)*(j-t)))
                row = rows.setdefault(index, {})
                row[col] = row.get(col, 0) + 1
        yield from rows.values()


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = min(row)
            a = row[i] % P
            if i not in pivots:
                inv = pow(a, -1, P)
                pivots[i] = {j: b * inv % P for j, b in row.items()}
                break
            for j, b in pivots[i].items():
                x = (row.get(j, 0) - a*b) % P
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
    return len(pivots)


def check(k):
    result = Counter()
    for w in (k+1, k+2):
        for shape in shapes(w):
            if all(size == 1 for size, _ in shape):
                continue
            n, edges = tests(shape)
            nc = sum(1 for _ in columns(n, k))
            r = rank(eqns(n, edges, k))
            assert nc == r, (k, shape, nc, r)
            result[w] += 1
            result["max"] = max(result["max"], nc)
    print(k, result[k+1], result[k+2], result["max"], flush=True)


if __name__ == '__main__':
    print("k, shapes(k+1), shapes(k+2), largest columns")
    for k in range(2, (int(sys.argv[1]) if len(sys.argv) > 1 else 5) + 1):
        check(k)