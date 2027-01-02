"""Reproduce the cubic one-dimensional quotient test in LECC_SIGNED_GROUPS.md.

Python 3.10+, standard library. No lists or list solutions are inputs.
Only optional --catalogue reads R4/cubic*.g6. This does not check
completeness of those files.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_signed_pairs import N10, read6, stars, colorings, pairs, incidence, require


def echelon(A):
    """Exact RREF indexed by pivot column, with independent row order."""
    D = {}
    for row in A:
        r = list(map(Fraction, row))
        for i, base in D.items():
            if r[i]:
                r = [x - r[i]*y for x, y in zip(r, base)]
        if not any(r):
            continue
        i = next(i for i, x in enumerate(r) if x)
        r = [x/r[i] for x in r]
        for j, base in D.items():
            if base[i]:
                D[j] = [x - base[i]*y for x, y in zip(base, r)]
        D[i] = r
    return D


def directions(D, m):
    """Integer multiples of a rational basis of ker B."""
    for j in range(m):
        if j not in D:
            v = [Fraction(0)]*m
            v[j] = Fraction(1)
            for i, row in D.items():
                v[i] = -row[j]
            den = lcm(*(x.denominator for x in v))
            yield tuple(int(x*den) for x in v)


def indicators(D, m):
    """Enumerate exactly all nonzero binary vectors in the nullspace."""
    den = lcm(*(x.denominator for r in D.values() for x in r))
    free = [i for i in range(m) if i not in D]
    rows = [[int(-r[j]*den) for j in free] for r in D.values()]

    def partial(start, stop):
        V = [(0, [0]*len(D))]
        for j in range(start, stop):
            V += [(mask | (1 << free[j]), [r[j]+x for r, x in zip(rows, vec)])
                  for mask, vec in V]
        return V

    mid = len(free)//2
    left, right = partial(0, mid), partial(mid, len(free))
    for a, x in left:
        for b, y in right:
            mask = a | b
            for i, p, q in zip(D, x, y):
                if p+q == den:
                    mask |= 1 << i
                elif p+q != 0:
                    break
            else:
                if mask:
                    yield mask


def connected(S, E, mask):
    first = (mask & -mask).bit_length()-1
    rem = mask ^ (1 << first)
    queue = [first]
    for e in queue:
        for v in E[e]:
            for f in S[v]:
                if (rem >> f) & 1:
                    rem ^= 1 << f
                    queue.append(f)
    return not rem


def matchings(S, E):
    def rec(seen, es):
        if len(seen) == len(S):
            yield es
            return
        a = next(i for i in range(len(S)) if i not in seen)
        for e in S[a]:
            x, y = E[e]
            if x not in seen and y not in seen:
                yield from rec(seen | {x, y}, es+(e,))

    yield from rec(set(), ())


def states(S, E):
    """A perfect matching plus independent directions of ALL other cycles."""
    n = len(S)
    for M in matchings(S, E):
        rem = [[i for i in row if i not in M] for row in S]
        seen = set()
        cycles = []
        for i in range(n):
            if i in seen:
                continue
            cyc = []
            v, prev = i, -1
            while v not in seen:
                seen.add(v)
                e = next(e for e in rem[v] if e != prev)
                cyc.append((v, e))
                prev, v = e, sum(E[e])-v
            require(v == i, 'cycle')
            cycles.append(cyc)
        for flags in product((0, 1), repeat=len(cycles)):
            out = [None]*n
            for b, C in zip(flags, cycles):
                for j, (v, e) in enumerate(C):
                    out[v] = C[j-1][1] if b else e
            vals = [[1 if e in M else 2 if e == out[v] else 0 for e in row]
                    for v, row in enumerate(S)]
            inv = sum(a > b for row in vals for a, b in combinations(row, 2))
            yield (-1)**(inv+n//2), tuple(out)  # uniform sign for the J convention


def prepare(S, E, N):
    ss = list(states(S, E))
    m = len(E)
    K = [[0]*(2*m) for _ in range(2*m)]
    for sign, seq in ss:
        ends = [2*e + int(v == E[e][1]) for v, e in enumerate(seq)]
        for a in ends:
            for b in ends:
                K[a][b] += sign
    # Redundant comparison of distinct enumerations, using the chosen sign.
    for e in range(m):
        for f in range(m):
            require(K[2*e][2*f] == K[2*e+1][2*f+1], 'endpoint reversal')
            require(K[2*e][2*f]+K[2*e][2*f+1] == N[e][f], 'pair count')
    return ss, K


def passes(S, E, mask, ss, K):
    sel = {}
    for v, row in enumerate(S):
        b = sum((mask >> e) & 1 for e in row)
        if b in (0, 3):
            continue
        # The unique edge of the minority bit tests that bit or its complement.
        e = next(e for e in row if ((mask >> e) & 1) == (b == 1))
        end = 2*e + int(v == E[e][1])
        if any(K[end][i] for i in sel.values()):
            return False
        sel[v] = end
    cnt = Counter()
    for sign, seq in ss:
        bits = sum(((mask >> seq[j]) & 1) << j for j in sel)
        cnt[bits] += sign
    return not any(cnt.values())


def signs(E, label, verbose=False):
    S = stars(E)
    require(len(S[0]) == 3, 'not cubic')
    sf = colorings(E, S)
    if not sf or sum(s for s, r in sf):
        return
    n, m = len(S), len(E)
    B = incidence(E, S)
    db = echelon(B)
    if len(db) != n:
        return  # catalogue table is restricted to nonbipartite graphs
    N = pairs(m, sf)
    dn = echelon(N)
    if not dn or m-n-len(dn) != 1:
        return
    require(all(sum(row[e] for e in star) == 0 for star in S for row in N), 'NB^t')
    # A functional zero on row(B) but nonzero on some element of ker N.
    J = min((x for x in directions(db, m) if len(echelon(N+[x])) > len(dn)),
            key=lambda r: sum(map(abs, r)))
    require(all(sum(J[e] for e in star) == 0 for star in S), 'functional')
    Z = {j for j, row in enumerate(N) if not any(row)}
    require(all(len({r[z] for z in Z}) <= 1 for sign, r in sf), 'zero rows')
    reach = {next(j for j in range(m) if j not in Z)}
    for _ in range(m):
        reach.update(j for i in list(reach) for j in range(m) if N[i][j])
    require(reach == set(range(m))-Z, 'active connectivity')
    ss, K = prepare(S, E, N)
    raw, conn, kept = Counter(), Counter(), Counter()
    witness = {}
    for mask in indicators(dn, m):
        x = sum(h for i, h in enumerate(J) if (mask >> i) & 1)
        raw[x] += 1
        if connected(S, E, mask):
            conn[x] += 1
            if passes(S, E, mask, ss, K):
                kept[x] += 1
                witness[x] = mask
    magnitudes = lambda cnt: sorted({abs(i) for i in cnt if i})
    stage = ('connected' if len(magnitudes(conn)) <= 1 else
             'outgoing' if len(magnitudes(kept)) <= 1 else 'undecided')
    print(label, 'rank', len(dn), 'zeros', sorted(Z), 'all', sorted(raw),
          'connected', sorted(conn), 'kept', sorted(kept), stage)
    if verbose or stage == 'undecided':
        print('  J', J, 'states', len(ss), 'raw', sorted(raw.items()),
              'connected', sorted(conn.items()), 'kept', sorted(kept.items()))
        for x in sorted(witness):
            if abs(x) > 1:
                print('  value', x, 'edge numbers',
                      [i for i in range(m) if (witness[x] >> i) & 1])
    return stage


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--catalogue', type=int, default=0, choices=(0, 10, 12, 14, 16))
    args = ap.parse_args()
    require(signs(N10, 'N10', True) == 'connected', 'N10')
    for n in range(10, args.catalogue+1, 2):
        cn = Counter()
        with (HERE.parent/'R4'/('cubic%d.g6' % n)).open(encoding='ascii') as fp:
            for j, line in enumerate(fp, 1):
                E = read6(line)
                require(len(E) == 3*n//2, 'file size')
                stage = signs(E, '%d:%d' % (n, j))
                if stage:
                    cn[stage] += 1
        print('catalogue', n, 'nonbipartite C=0 N nonzero defect one', sum(cn.values()), dict(cn))
    print('OK')
