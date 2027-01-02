"""Exact local checks for NEARLY_BIPARTITE.md. Includes explicit examples, no graph search."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def hypergeom(m, h, draw):
    return [(i, F(comb(h, i) * comb(m-h, draw-i), comb(m, draw)))
            for i in range(draw+1)]


def risk(m, hits):
    n = len(hits)
    ans = F()
    for draw in permutations(range(1, n+1)):
        columns = [hypergeom(m, h, s) for h, s in zip(hits, draw)]
        for sample in product(*columns):
            prob, count = F(1), 0
            for i, p in sample:
                prob *= p
                count += i
            ans += prob * max(0, count-n+1)
    return ans / factorial(n)


def risk_bound(n, m, d):
    # h_i counts intersections of one opposing list with disjoint pools.
    # Its law is invariant under permuting the pools.
    cases = [h for h in product(range(m+1), repeat=n)
             if tuple(sorted(h)) == h and sum(h) <= d]
    worst, arg = max((risk(m, h), h) for h in cases)
    print(f"a={n}, m={m}, d={d}, patterns={len(cases)}, max={worst}, at={arg}")
    assert worst < 1


def step(bounds, eligible):
    # Arm 0 is least preferred at the split centre. The only responses
    # asserted necessary are the rejections above the winner, or all if none.
    for winner in [-1, *eligible]:
        nxt = list(bounds)
        for i in eligible:
            if i > winner:
                nxt[i] -= 1
        if min(nxt, default=0) < 0:
            continue
        if winner >= 0:
            nxt.pop(winner)
        yield tuple(nxt)


def common(n, steps):
    states = {tuple(range(n))}
    for j in range(steps):
        states = {nxt for s in states for nxt in step(s, range(len(s)))}
        assert all(len(s) == n-j-1 and all(v <= i for i, v in enumerate(s))
                   for s in states)
    return states



def triangle_checks():
    rows = []
    for r in product(permutations(range(3)), repeat=3):
        if any(r[i][j] + r[j][i] != 2 for i in range(3) for j in range(i)):
            continue
        # Every inner edge loses to at least one spoke at its endpoints.
        for i, j in combinations(range(3), 2):
            assert r[i][i] < r[i][j] or r[j][j] < r[j][i]
        # In state 0 take all spokes. Otherwise y already prefers its match.
        choices = [0]
        if r[0][0] < 2:
            choices.append(r[0].index(r[0][0]+1))
        for c in choices:
            partner = list(range(3))
            partner[0], partner[c] = c, 0
            val = [r[i][partner[i]] for i in range(3)]
            for i, j in combinations(range(3), 2):
                assert val[i] <= r[i][j] or val[j] <= r[j][i]
            for i in (1, 2):
                assert val[i] <= r[i][i]
        rows.append(('/'.join(''.join(map(str, v)) for v in r),
                     choices[-1] or '-'))
    assert len(rows) == 8
    print("triangle ranks", rows)


def connected_frame(t):
    # Names distinguish all vertices, even when several edges follow one row.
    from collections import defaultdict
    E = {}
    Q = {1, 2, 3, 4}

    def put(u, v, k, palette, col):
        assert 1 <= k <= 3 and col in palette and len(palette) == 3
        assert u != v and frozenset((u, v)) not in E
        E[frozenset((u, v))] = (k, frozenset(palette), col)

    n = 8*t
    for i in range(n):
        b = i//(2*t)+1
        d = 4 if b != 4 else 1
        P, N = Q-{d}, Q-{b}
        alpha = 3 if b == 2 else 2
        beta, = (P & N)-{alpha}
        pp, nn = (None, alpha, beta, b), (None, alpha, beta, d)
        top, low = ('U', i), ('V', i)
        a, z = (top, low) if b != 4 else (low, top)
        for side, ext in [('U', 1), ('V', 4)]:
            put((side, i), (side, (i+1) % n), 2+i%2, {2, 3, ext},
                ext if i%2 else 5-alpha)
        q = (i, 'q')
        put(q, a, 1, P, pp[1])
        ends = defaultdict(list)
        for h in [2, 3]:
            p = (i, h)
            put(q, p, h, P, pp[h])
            for j in sorted({1, 2, 3}-{h}):
                y = (i, h, j)
                put(p, y, j, P, pp[j])
                for l in sorted({1, 2, 3}-{j}):
                    xs = {r: (i, h, j, l, r) for r in [1, 2, 3]}
                    put(y, xs[l], l, P, pp[l])
                    for r, x in xs.items():
                        if r != l:
                            ends[r].append(x)
                        u, v = [value for k, value in xs.items() if k != r]
                        put(u, v, r, P, pp[r])
        assert [len(ends[r]) for r in [1, 2, 3]] == [6, 5, 5]
        for j, (sp, nxt) in enumerate(zip('123'*5+'11', '312'*5+'32')):
            r, k = int(sp), int(nxt)
            u = (i, 'T', j)
            put(u, (i, 'T', (j+1) % 17), k, N, nn[k])
            if j:
                put(ends[r].pop(), u, r, P, pp[r])
            else:
                put(z, u, r, N, nn[r])
        assert not any(ends.values())

    stars = defaultdict(list)
    for pair, x in E.items():
        for v in pair:
            stars[v].append(x)
    assert len(E) == 600*t and len(stars) == 400*t
    for s in stars.values():
        assert len(s) == len(set(x[0] for x in s)) == len(set(x[2] for x in s)) == 3
    J = sum(len(set(x[1] for x in s)) > 1 for s in stars.values())
    assert J == 132*t
    sizes = []
    for c in range(5):  # c=0 tests the entire frame.
        adj = defaultdict(set)
        for (u, v), (_, L, _) in E.items():
            if c == 0 or c in L:
                adj[u].add(v)
                adj[v].add(u)
        seen = set()
        todo = [next(iter(adj))]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(adj[v]-seen)
        assert len(seen) == len(adj)
        sizes.append(len(seen))
    print(f"frame t={t}, V={len(stars)}, E={len(E)}, J={J}, connected sizes={sizes}")


def checks():
    for d in (6, 7):
        risk_bound(3, d-1, d)
        rate = F(d, d-1)
        assert (2+(rate*F(7, 2)-2)**2)/(6*rate) == {6:F(19,20),7:F(913,1008)}[d]
        t = d-1
        blocked = max(j*comb(t-j, 2) for j in range(t+1))
        assert (d-3)*blocked < t*comb(t, 2)
        s = d-2
        r = min(d//2, s)
        assert (d-r)*s > (d-4)*(s*s//4)
        print(f"d={d}, triples {(d-3)*blocked} < {t*comb(t, 2)}, "
              f"pairs {(d-4)*(s*s//4)} < {(d-r)*s}")
    for n in (2, 3, 4):
        print("common", n, common(n, n-2 if n > 2 else 1))
    # The third (non-offered) arm of outer rank zero is omitted.
    states = {(1, 2)}
    for _ in range(2):
        states = {nxt for s in states for nxt in step(s, range(len(s)))}
    assert states == {(), (0,)}
    print("two shared offers", sorted(states))

    # Concrete family separating the uniform-quota test from the theorem.
    # Two disjoint pools, each partitioned into four equal blocks. Every
    # choice of two blocks' labels (with repetitions) on each side is covered.
    d = 40
    blocks = list(combinations(range(4), 2))
    bans = {(i, j, h, l) for I in blocks for J in blocks
            for i in I for j in I for h in J for l in J}
    assert len(bans) == 4**4
    assert d-2 >= len(blocks)**2
    # For k=3,5,7 check the local extremum over all complementary-class
    # multiplicities by a recurrence on the number of occupied arms.
    for k in (3, 5, 7):
        bound = [0]
        for r in range(1, k+1):
            bound.append(max(u*(t-u) + bound[r-t] for t in range(1, r+1)
                             for u in range(t+1)))
            assert bound[-1] == r*r//4
            assert 4*k*bound[-1] <= r*(k*k-1)
        print("disjoint neighbour pairs", k, bound)
    triangle_checks()
    for t in [1, 2, 5]:
        connected_frame(t)
    print("all local checks passed")


if __name__ == "__main__":
    checks()
