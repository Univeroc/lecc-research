"""Local checks of equations (2) and (3) in LECC_SIGNED_MOD_THREE.md.
Only Python's standard library. Each triple is evaluated directly as a
sum over endpoint labels and separately from ordinary factorizations.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_signed_groups import N10, read6, stars, colorings, pairs, require, prepare
from check_signed_pairs import G8, G16

PERMS = [(p, (-1)**sum(a > b for a,b in combinations(p, 2)))
         for p in permutations(range(3))]


def triple_counts(E, S):
    """Find all states with two sums 1 and one sum 4; all other sums 2."""
    n, m = len(S), len(E)
    left = list(range(n))
    seen = set()
    order = []
    while left:
        v = max(left, key=lambda v: sum(sum(E[e])-v in seen for e in S[v]))
        order.append(v)
        seen.add(v)
        left.remove(v)
    out = Counter()
    old = [-1]*m
    earlier = set()
    plans = []
    for v in order:
        prev = [(i, e) for i, e in enumerate(S[v]) if e in earlier]
        later = [(i, e) for i, e in enumerate(S[v]) if e not in earlier]
        earlier.update(S[v])
        plans.append((prev, later))

    def rec(depth, lows, high, sign):
        if depth == n:
            if len(lows) == 2 and high >= 0:
                e, f = sorted(lows)
                out[e, f, high] += sign
            return
        prev, later = plans[depth]
        for p, flip in PERMS:
            q = lows
            h = high
            for i, e in prev:
                s = p[i]+old[e]
                if s == 2:
                    continue
                if s == 1 and len(q) < 2:
                    q = q + (e,)
                elif s == 4 and h < 0:
                    h = e
                else:
                    break
            else:
                for i, e in later:
                    old[e] = p[i]
                rec(depth+1, q, h, sign*flip)

    rec(0, (), -1, (-1)**(n//2))
    return out


def check(name, E):
    S = stars(E)
    sf = colorings(E, S)
    m = len(E)
    require(sf and sum(w for w, r in sf) == 0, 'total')
    N = pairs(m, sf)
    _, K = prepare(S, E, N)
    D = triple_counts(E, S)
    totals = Counter()
    for e, f in combinations(range(m), 2):
        # D derives from independent endpoint choices.
        v = N[e][f]
        a = -v
        c, b = K[2*e][2*f]-a, K[2*e][2*f+1]-a
        require(b+c == 3*v, 'crossing normalization')
        for g in range(m):
            if g in (e, f):
                continue
            tau = sum(w for w, r in sf if r[e] == r[f] == r[g])
            rhs = 3*(3*tau - N[e][f] - N[e][g] - N[f][g])
            require(D[e,f,g] == rhs, str((name, e, f, g, D[e,f,g], rhs)))
            totals[rhs] += 1
    print(name, 'decompositions', len(sf), 'triples', sum(totals.values()),
          'values', sorted(totals.items()))


if __name__ == '__main__':
    for graph, edges in [('G8', G8), ('N10', N10), ('G16', G16)]:
        check(graph, edges)
    check('14:188', read6((HERE.parent/'R4/cubic14.g6').read_text('ascii').splitlines()[187]))
    print('OK')
