"""Exact verifier for three_arms.cert. Python >=3.9, standard library only.

Only the supplied successful strategies and distributions are needed.
No solver, random sampling or optimality claim is involved.
"""
import hashlib
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

PAIRS = ('12', '13', '23')
CLASSES = PAIRS + ('1', '2', '3', '123')
N = 15
LAYER = {
    'u': ('1', '2', '3'), 'p': ('12', '3'), 'q': ('13', '2'),
    'r': ('23', '1'), 't': PAIRS, 'h': ('123',)
}


def require(ok, info):
    if not ok:
        raise ValueError(info)


def positions(cls):
    return tuple(int(char)-1 for char in cls)


@lru_cache(None)
def playable(bag, r):
    """bag is the sorted tuple of remaining colour types. -1 means done."""
    if r == (-1, -1, -1):
        return True
    for j, colour in enumerate(bag):
        pending = tuple(i for i in positions(colour) if r[i] != -1)
        if not pending:
            continue
        rest = bag[:j] + bag[j+1:]
        for order in permutations(pending):
            # For a winner, all predecessors must pay one external block.
            # Include the possible outcome with no winner.
            possible = []
            for stop in range(len(order)+1):
                if any(r[i] == 0 for i in order[:stop]):
                    continue
                v = list(r)
                for i in order[:stop]:
                    v[i] -= 1
                if stop != len(order):
                    v[order[stop]] = -1
                possible.append(tuple(v))
            if possible and all(playable(rest, state) for state in possible):
                return True
    return False


@lru_cache(None)
def strategy(q):
    bag = tuple(c for c, n in zip(CLASSES, q) for _ in range(n))
    return any(playable(bag, r) for r in permutations((0, 1, 2)))


def read_table(blob):
    table = {}
    for line in blob.decode('ascii').splitlines():
        title, body = line.split(' | ')
        tag, *key = title.split()
        name = (tag, *map(int, key))
        require(name not in table, ('repeat', name))
        distribution = []
        for item in body.split():
            word, weight = item.split('=')
            require(len(word) == 7 and word.isdigit() and int(weight) > 0, item)
            q = tuple(map(int, word))
            require(3 <= sum(q) <= 6, ('length', word))
            distribution.append((q, int(weight)))
        require(distribution, ('empty', name))
        table[name] = distribution
    return table


def all_cases():
    # Construct small lists by solving the three incidence equations.
    for d in range(4, N):
        for h in (0, 1):
            for z, y, x in combinations_with_replacement(range(d+1), 3):
                if h and z:
                    continue
                mult = {'12': x, '13': y, '23': z, '123': h}
                for i in '123':
                    mult[i] = d-sum(mult[c] for c in (*PAIRS, '123') if i in c)
                if min(mult.values()) < 0:
                    continue
                cap = tuple(mult[c] for c in CLASSES)
                b = [[6*s*(v-int(i == j)) for j, v in enumerate(cap)]
                     for i, s in enumerate(cap)]
                yield ('S', d, x, y, z, h), cap, b, d*(d-1)
    # Enumerate multisets of layer labels directly, without the builder.
    for seq in combinations_with_replacement(LAYER, N):
        u, p, q, r, t, h = (seq.count(s) for s in 'upqrth')
        if not (p >= q >= r) or h > 1 or (h and (r or t)):
            continue
        vectors = [tuple((1 if s == 't' else 2)*int(c in LAYER[s]) for c in CLASSES)
                   for s in seq]
        total = tuple(sum(col) for col in zip(*vectors))
        cap = tuple((a+1)//2 for a in total)
        b = [[6*sum(w[i]*(total[j]-w[j]) for w in vectors) for j in range(7)]
             for i in range(7)]
        yield ('L', u, p, q, r, t, h), cap, b, 4*N*N


def check(blob):
    table = read_table(blob)
    counts, used = Counter(), set()
    terms = checks = 0
    max_ratio = Fraction(0)
    for name, cap, b, denom in all_cases():
        require(name in table, ('missing', name))
        dist = table.pop(name)
        counts[name[0]+str(name[-1])] += 1
        terms += len(dist)
        total = sum(weight for _, weight in dist)
        for v, _ in dist:
            require(all(x <= a for x, a in zip(v, cap)), ('capacity', name, v))
            require(strategy(v), ('strategy', name, v))
            used.add(v)
        for i, j in product(range(7), repeat=2):
            lhs = denom*sum(w*v[i]*(v[j]-int(i == j)) for v, w in dist)
            rhs = total*b[i][j]
            require(0 <= lhs <= rhs, ('moment', name, i, j, lhs, rhs))
            if rhs:
                max_ratio = max(max_ratio, Fraction(lhs, rhs))
            checks += 1
    require(not table, ('unexpected cases', len(table)))
    print('OK', dict(sorted(counts.items())), 'rows', sum(counts.values()))
    print('terms', terms, 'different plays', len(used), 'moment checks', checks)
    print('largest ratio with positive bound', max_ratio)
    print('SHA256', hashlib.sha256(blob).hexdigest())


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('three_arms.cert')
    check(path.read_bytes())
