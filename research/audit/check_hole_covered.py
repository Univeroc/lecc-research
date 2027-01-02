"""Local exhaustive tests and an independent full instance builder.

R is a specified row. No statement here is a counterexample to LECC.
The all-k, all-row proof is the argument in LECC_HOLE_COVERED.md.
"""
from itertools import combinations_with_replacement, product
from functools import lru_cache


@lru_cache(None)
def reps(lists):
    """All possible sets used by a bundle with these labelled lists."""
    states = {frozenset()}
    for L in lists:
        states = {used | {x} for used in states for x in L - used}
    return states


def trims(lists):
    return product(*[tuple(L - {x} for x in sorted(L)) for L in lists])


def check_local(k):
    P = frozenset(range(k))
    Q = P | {k}
    opts = [P - {i} for i in range(k)]
    # The order within a group of parallel edges has no effect here.
    thick = list(combinations_with_replacement(opts, k-2))
    fixed, count = 0, 0
    for U, V, S, T in product(thick, thick, opts, opts):
        count += 1
        footprints = set()
        for x, y in product(S, T):
            for A in reps(U):
                if x in A or y in A:
                    continue
                for B in reps(V):
                    if x in B or y in B:
                        continue
                    footprints.add((A | {x}, A | {y}, B | {x}, B | {y}))
                if len(footprints) > 1:
                    break
            if len(footprints) > 1:
                break
        assert footprints
        if len(footprints) == 1:
            fixed += 1
            assert len(set(next(iter(footprints)))) == 1
    # For each internal row edge, independently form the possible used
    # sets on its two sides after every deletion (duplicates removed).
    left = (Q - {0},) * (k-2) + (P,)
    right = (P,) * (k-2) + (Q - {1},)
    def families(lists):
        return {frozenset(reps(L)) for L in trims(lists)}
    X, Y = families(left), families(right)
    blocked, allpairs = 0, 0
    for u, v in product(X, Y):
        allpairs += 1
        assert u and v
        can = any(P <= (i | j) for i, j in product(u, v))
        union = frozenset().union(*u, *v)
        assert can == (P <= union)
        blocked += can
    # Compute the full loss-at-most-one relation through the chain.
    miss = [k, *range(k), k]
    path = {(x, x) for x in P}
    for r, s in zip(miss, miss[1:]):
        A, B = Q - {r}, Q - {s}
        matrices = (A,) * (k-2) + (B,)
        safe = set()
        for x, y in product(A, B):
            assert reps(tuple(z - {x, y} for z in matrices))
            if all(len(z & {x, y}) <= 1 for z in matrices):
                safe.add((x, y))
        path = {(x, y) for x, z in path for u, y in safe if z == u}
    assert path == {(x, (x-1) % k) for x in P}
    print("k", k, "bypass cases", count, "fixed", fixed, "side pairs", allpairs,
          "blocked", blocked, "monodromy", sorted(path), flush=True)


def build(k, t):
    """Build k channels. Record all endpoints, lists, row numbers and a full solution."""
    base = frozenset(range(k))
    omega = frozenset(range(k+2))
    ends, lists, rows, colours, units = [], [], [], [], []
    count = 2

    def point():
        nonlocal count
        count += 1
        return count-1

    def edge(u, v, L, r, x):
        ends.append((u, v))
        lists.append(L)
        rows.append(r)
        colours.append(x)
        return len(ends)-1

    def fill(u, v, r, left, right, Ls):
        def extend(pos, chosen):
            if pos == len(Ls):
                return chosen
            for x in sorted(Ls[pos] - {left, right} - set(chosen)):
                ans = extend(pos+1, chosen + [x])
                if ans is not None:
                    return ans
            return None
        values = extend(0, [])
        assert len(values) == k-1
        return [edge(u, v, L, j, x) for L, j, x in
                zip(Ls, sorted(base - {r}), values)]

    def attach(prev, r, target):
        # A private palette of k+1 colours, avoiding target.
        Q = omega - {target}
        last = max(Q)
        P = Q - {last}
        z = r if r in P else min(P)
        x, y, u, v, left, right, left2, right2 = [point() for _ in range(8)]
        edge(prev, left, base, r, r)
        A = fill(left, left2, r, r, z, [P]*(k-1))
        B = fill(right2, right, r, z, r, [P]*(k-1))
        ports = [edge(left2, x, P, r, z), edge(y, right2, P, r, z)]
        for n, (j, col) in enumerate(zip(sorted(base - {r}), sorted(P - {z}))):
            for i, h in ([(x, u), (y, v)] if n else [(x, v), (y, u)]):
                edge(i, h, P, j, col)
        drop = [last, *sorted(P), last]
        palettes = [Q - {d} for d in drop]
        cur = u
        words = [z] + [min(L) for L in palettes[1:-1]] + [z]
        for k0, L in enumerate(palettes[:-1]):
            m, n = point(), point()
            ports.append(edge(cur, m, L, r, words[k0]))
            fill(m, n, r, words[k0], words[k0+1], [L]*(k-2) + [palettes[k0+1]])
            cur = n
        ports.append(edge(cur, v, P, r, z))
        units.append((r, target, set(ports), A, B))
        return right

    for r in range(k):
        prev = 0
        for _ in range(t):
            for target in sorted(omega):
                prev = attach(prev, r, target)
        edge(prev, 1, base, r, r)
    inc = [set() for _ in range(count)]
    for i, (u, v) in enumerate(ends):
        assert u != v and colours[i] in lists[i] and len(lists[i]) == k
        inc[u].add(i)
        inc[v].add(i)
    assert all(len(q) == k and {rows[i] for i in q} == base and
               len({colours[i] for i in q}) == k for q in inc)
    assert count == 2 + k*t*(k+2)*(2*k+10)
    for r, a in product(base, omega):
        seen = set()
        used = 0
        for f, b, R, A, B in units:
            if f != r or b != a:
                continue
            used += 1
            region = set()
            for i in R:
                u, v = ends[i]
                J = (inc[u] | inc[v]) - {i}
                assert len(J) == 2*k-2 and all(rows[j] != r for j in J)
                assert all(a not in lists[j] for j in J | {i})
                assert sum(lists[i] == lists[j] for j in J) >= k-1
                region.update(J)
            assert not seen & region
            seen.update(region)
        assert used == t
    print("built k", k, "t", t, "vertices", count, "edges", len(ends),
          "proper witness and full list solution verified", flush=True)


if __name__ == "__main__":
    for k in (3, 4, 5):
        check_local(k)
    for k, t in ((3, 1), (3, 3), (4, 2), (5, 1), (8, 2)):
        build(k, t)

