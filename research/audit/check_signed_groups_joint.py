"""Six incompatible pairs for the extra direction in R4/cubic14.g6, line 188.
Python 3.10+, no third-party dependencies. Shared enumeration with check_signed_groups.
"""
from pathlib import Path
import sys
from itertools import combinations

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_signed_groups import (read6, stars, colorings, pairs, incidence, require,
                                 echelon, indicators, connected, prepare, passes)


def mixed(a, b, ss):
    """A nonzero coefficient for two different names, or None if there is none."""
    for u, v in combinations(range(len(ss[0][1])), 2):
        c = sum(w*(((a >> r[u]) & 1)*((b >> r[v]) & 1) +
                   ((b >> r[u]) & 1)*((a >> r[v]) & 1)) for w, r in ss)
        if c:
            return u, v, c
    return None


def check():
    line = (HERE.parent/'R4/cubic14.g6').read_text('ascii').splitlines()[187]
    E = read6(line)
    m = len(E)
    S = stars(E)
    sf = colorings(E, S)
    require((len(S), m, len(sf), sum(s for s, row in sf)) == (14, 21, 4, 0), 'data')
    N = pairs(m, sf)
    ss, K = prepare(S, E, N)
    D = echelon(N)
    J = (1, -1, 0, -1, 0, 1, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0)
    require(len(echelon(incidence(E, S))) == 14 and len(D) == 6, 'rank')
    require(all(sum(J[e] for e in star) == 0 for star in S) and
            len(echelon(N+[J])) == 7, 'direction')
    U = [a for a in indicators(D, m) if connected(S, E, a) and passes(S, E, a, ss, K)]

    def edges(a):
        return [i for i in range(m) if (a >> i) & 1]

    def index(a):
        return sum(J[i] for i in edges(a))

    def verts(a):
        return {v for e in edges(a) for v in E[e]}

    ex, = [a for a in U if abs(index(a)) > 1]
    require(len(U) == 69 and index(ex) == -2 and ex & 32 and not ex & (1+2**16), 'exception')
    print('graph6', line, 'E', E)
    print('signed states', len(ss), 'single survivors', len(U))
    print('exception edges', edges(ex))
    # In a bad assignment minimized in the number of connected names, disjoint
    # edge sets meeting at a vertex would be mergeable. Apply only at ex.
    allowed = [a for a in U if (a & ex or verts(a).isdisjoint(verts(ex))) and
               mixed(ex, a, ss) is None]
    A, B = [[a for a in allowed if (a >> f) & 1 and not (a >> 5) & 1]
            for f in (0, 16)]
    print('candidates at edge 0', [edges(a) for a in A])
    print('candidates at edge 16', [edges(b) for b in B])
    require((len(A), len(B)) == (2, 3), 'candidate counts')
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            witness = mixed(a, b, ss)
            require(witness is not None, 'pair survives')
            print('candidate pair', i+1, j+1, 'vertices and mixed coefficient', witness)
    print('OK')


if __name__ == '__main__':
    check()
