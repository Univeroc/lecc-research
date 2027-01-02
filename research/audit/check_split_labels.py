"""Full 3×3 relation census for the split-label proof. Python 3.10+."""
from itertools import combinations, product
from collections import Counter


def old(S):
    names = {x for p in S for x in p}
    diag = sum(a == b for a, b in S)
    return ((diag == 0 and len(names) <= 3) or
            (diag == 1 and len(names) <= 2) or
            (diag == 2 and len(S) == 2))


def profile(A, B, R):
    rows = {a for a in A if all((a, b) in R for b in B)}
    cols = {b for b in B if all((a, b) in R for a in A)}
    shared = {a for a, b in R if a == b} - rows - cols
    n = len(rows) + len(cols) + len(shared)
    squares = any(set(product(X, Y)) <= R
                  for X in combinations(A, 2) for Y in combinations(B, 2))
    rect = [bool(rows), squares, bool(cols)]
    return n, sum((n >= 3 or ok) << r for r, ok in enumerate(rect))


def check():
    for t in range(4):
        A = (0, 1, 2)
        B = tuple(range(t)) + tuple(range(3, 6-t))
        cells = list(product(A, B))
        fam = Counter()
        witness = {}
        for i in range(512):
            R = {e for j, e in enumerate(cells) if (i >> j) & 1}
            Z = set(cells)-R
            n, m = profile(A, B, R)
            assert not old(Z) or m == 7
            assert not m == 7 or not old(R)
            for k in (('T', old(Z)), ('labels', n >= 3), ('all', m == 7),
                      ('some', m > 0), ('compat', not old(R))):
                fam[k[0]] += k[1]
            fam[m] += 1
            if m == 7 and not old(Z):
                witness.setdefault('extra', (i, sorted(Z)))
            if m != 7 and not old(R):
                witness.setdefault('miss', (i, sorted(R)))
        assert fam['T'] == [28, 36, 50, 88][t]
        assert fam['compat'] == 512 - fam['T']
        print(t, *(fam[k] for k in ['T','labels','all','some','compat']),
              [fam[k] for k in range(8)], witness)


if __name__ == '__main__':
    check()