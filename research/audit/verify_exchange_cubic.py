"""Check the two sufficient row identities of LECC_SIGNED_EXCHANGE_CUBIC.md.

The graph6 input and matching enumeration are shared with check_signed_pairs.py.
There is no generation of list assignments, or use of a list-coloring oracle.
Run from the project root with: python -X utf8 audit/verify_exchange_cubic.py
"""
from collections import Counter
from pathlib import Path
import numpy as np
from check_signed_pairs import by_matchings, pairs, read6, stars
from verify_signed_products import nullspace

HERE = Path(__file__).resolve().parent
EXAMPLE = "YhCGGC@_G?g@C@@?c?G?@?OC?GGC?G??C?_@??CG???`??@???P_??A_"
MULT = [-3,-12,0,1,0,10,0,17,0,-20,0,-10,0,-27,0,0,0,-1,0,0,
        0,0,0,0,0,0,0,0,0,0,0,-27,0,0,0,-27,0,0,0]


def solve(A, v):
    """Solve A x = v over F3. Check a witness whenever one is returned."""
    K = nullspace(np.column_stack((A, -v)))
    ix = np.flatnonzero(K[-1] % 3)
    if not len(ix):
        return None
    u = K[:, ix[0]]
    x = u[:-1]*u[-1] % 3
    if np.any((A@x-v) % 3):
        raise ValueError('wrong linear witness')
    return x


def analyse(s, example=False):
    E = read6(s)
    S = stars(E)
    m = len(E)
    sf = by_matchings(E, S)
    if not sf or sum(t for t, _ in sf) != 0:
        raise ValueError('wrong ordinary case')
    if not (m <= 39 and len(sf) <= 100):
        raise ValueError('outside the size bounds used for this check')
    M = np.array(pairs(m, sf), dtype=np.int64)
    if not np.all(np.any(M % 3, axis=1)):
        return 'zero', ()
    if solve(M, np.ones(m, dtype=np.int64)) is not None:
        return 'linear', ()
    # v is the total-count functional on ker(M) in a basis K.
    K = nullspace(M)
    v = K.sum(axis=0) % 3
    if not np.any(v):
        raise ValueError('linear duality')
    # The e-th slice is the matrix of the quadratic form Q_e on K.
    d = len(v)
    A = np.zeros((m,d,d), dtype=np.int64)
    for t, rows in sf:
        B = np.equal.outer(rows, rows).astype(np.int64) @ K % 3
        A += t * (B[:,:,None] * B[:,None,:])
    L = A.reshape(m,-1).T % 3
    goal = np.outer(v,v).reshape(-1) % 3
    c = solve(L, goal)
    if c is not None:
        return 'square', tuple((i,int(a)) for i,a in enumerate(c) if a)
    if not example:
        return 'open', ()
    # Prove failure of this particular span test by a dual linear functional.
    w = solve(np.vstack((L.T, goal)),np.array([0]*m+[1],dtype=np.int64))
    if w is None:
        raise ValueError('missing dual certificate')
    # An integer row identity implies total divisibility on the integer kernel.
    a = np.array(MULT, dtype=np.int64)
    if not np.all((M@a-27) % 81 == 0):
        raise ValueError('wrong integral witness or changed sign convention')
    # Certify that M really has a mod-3 kernel vector with nonzero total.
    u = K[:, np.flatnonzero(v)[0]]
    if np.any((M@u)%3) or not u.sum()%3:
        raise ValueError('modular witness')
    return 'integer', (len(sf),m,len(S),tuple(map(int,M@a//27)))


def main():
    count = Counter()
    path = HERE/'verification_signed_products.txt'
    for row in path.read_text(encoding='utf-8-sig').splitlines():
        s, *data = row.split()
        result, witness = analyse(s)
        if (result=='zero') != (int(data[-1])>0):
            raise ValueError('inconsistent zero rows')
        count[result] += 1
        if result!='zero' and result!='linear':
            print(result,s,witness)
    print('catalogue',sum(count.values()),sorted(count.items()))
    print('extra example',EXAMPLE,*analyse(EXAMPLE,True))


if __name__ == '__main__':
    main()