"""Finite endpoint check for the three paths in LECC_HOLE_SPLICE.md.

Run with Python 3. The proof needs all equality patterns, with no bound on
the ambient colour set. The six unordered pairs occupy twelve slots.
"""
from itertools import product
from collections import Counter


def patterns(pairs=(), used=0):
    """A new symbol always takes the next free number."""
    if len(pairs) == 6:
        yield pairs
        return
    for i in range(used+1):
        after = max(i+1, used)
        for j in range(i+1, after+1):
            yield from patterns(pairs+((i, j),), max(after, j+1))


def choices(star):
    return [x for x in product(*star) if len(set(x)) == 3]


def check(A, B):
    # Test the strongest constraints. Any actual path constraint is weaker.
    # Each possible choice yields the set of (path,colour) it fails to cover.
    M = {(i,t) for i in range(3) for t in A[i] if t in B[i]}
    missed = set()
    for x in choices(A):
        for y in choices(B):
            rem = frozenset((i,t) for i,t in M if t != x[i] and t != y[i])
            if not rem:
                return False
            missed.add(rem)
    # Unsolvable even at the endpoints. Check exactly which pattern it has.
    same = [i for i in range(3) if A[i] == B[i]]
    if len(same) != 1 or len(set(A)) != 3 or set(A) != set(B):
        raise ValueError(('unexpected obstruction', A, B))
    if len(set().union(*A)) != 3:
        raise ValueError(('not a triangle', A, B))
    # Each of the four maximal constraints is essential.
    if len(M) != 4 or any(frozenset((q,)) not in missed for q in M):
        raise ValueError(('incomplete relaxation', A, B, M, missed))
    return True


def main():
    groups = Counter()
    for P in patterns():
        A, B = P[:3], P[3:]
        groups['patterns'] += 1
        if len(set(A)) == 1 or len(set(B)) == 1 or set(P[0]).intersection(*P[1:]):
            continue
        groups['admissible'] += 1
        if check(A, B):
            groups['exceptional'] += 1
            print('exception', A, B)
    print(dict(groups))


if __name__ == '__main__':
    main()
