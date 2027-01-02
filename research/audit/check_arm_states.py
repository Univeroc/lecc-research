from itertools import permutations, product
from collections import deque


def verify():
    # Base colours 0,1,2. The exceptional edges lack 2.
    C = {0, 1, 2}
    shapes = list(permutations(C))
    words = set(product(shapes, repeat=3))
    words = {w for w in words if {s[0] for s in w} == C}
    assert len(words) == 48
    start = min(words)
    seen = {start}
    queue = deque([start])
    while queue:
        w = queue.popleft()
        h = next(i for i, trip in enumerate(w) if trip[0] == 2)
        for j in range(3):
            z = list(w)
            if j == h:
                z[j] = (2, w[j][2], w[j][1])
            else:
                x = w[j][0]
                for v in (j, h):
                    z[v] = tuple(2 + x - a if a in (2, x) else a for a in w[v])
            q = tuple(z)
            assert q in words
            if q not in seen:
                seen.add(q)
                queue.append(q)
    assert seen == words

    # Boundary names 3=d_i, 4=any other colour outside P.
    def allowed(pair, m):
        return any(
            all(len({f, k, z}) == 3 for f, k in zip(pair, W))
            for z in [0, 1, 3]
            for W in permutations(C - {m})
        )

    A = {p: {m for m in C if allowed(p, m)} for p in product(range(5), repeat=2)}
    assert A[3, 3] == {0, 1} and A[2, 2] == {2} and A[2, 3] == A[3, 2] == {0, 1}
    for pairs in product(A, repeat=3):
        sets = [A[p] for p in pairs]
        hall = (
            all(sets)
            and all(len(sets[i] | sets[j]) >= 2 for i in range(3) for j in range(i))
            and len(set.union(*sets)) == 3
        )
        direct = any(all(z[0] in A[p] for z, p in zip(w, pairs)) for w in words)
        assert hall == direct

    def partitions(X):
        if not X:
            yield ()
            return
        a = min(X)
        for b in sorted(X):
            for rest in partitions(X - {a, b}):
                yield (frozenset([a, b]),) + rest

    sizes = []
    for r in [1, 2, 3]:
        missed = 0
        for B in partitions(set(range(2 * r))):

            def escape(i):
                X = {2 * i, 2 * i + 1}
                affected = set.union(set(), *(set(b) for b in B if b & X))
                return sum({2 * j, 2 * j + 1} <= affected for j in range(r)) == 1

            missed += not any(escape(i) for i in range(r))
        sizes.append(missed)
    print(
        "states",
        len(seen),
        "boundary cases",
        len(A) ** 3,
        "unrepaired partitions",
        sizes,
    )
    assert sizes == [0, 2, 0]

    # Read-back for the star with three ordinary-distinct spokes.
    # Local external colours: 0=a,1=b,2=t,3=d_i. Only an expanded
    # corner can have the same exterior colour twice, namely t,t.
    S = {0, 1, 3}
    def possible(relaxed):
        for x, y, stem in product(range(4), range(4), S):
            actual = [c for c in (x, y, stem) if not relaxed or c in S]
            if len(set(actual)) == len(actual):
                yield ((x, y), stem)

    count = double = 0
    for F in product(possible(True), possible(True), possible(False)):
        stems = [s for p, s in F if s in (0, 1)]
        if len(stems) != len(set(stems)):
            continue
        pairs = [p for p, s in F]

        def extend(pairs):
            return any(all(m in A[p] for m, p in zip(M, pairs)) for M in shapes)

        count += 1
        if pairs[:2] == [(2, 2)] * 2:
            double += 1
            for p in [(3, 3), (2, 3), (3, 2), (0, 2), (2, 1), (1, 2), (2, 0)]:
                assert extend([pairs[0], p, pairs[2]])
        else:
            assert extend(pairs)
    assert double > 0
    # Swap d and t when available on the edge joining the two exterior vertices.
    # If its list omits t, the union bound at each end forces {a,b,d}.
    from itertools import combinations
    X, Y = {0, 2, 3}, {1, 2, 3}
    for Q in map(set, combinations(range(6), 3)):
        if 3 in Q and 2 not in Q and len(Q | X) <= 4 and len(Q | Y) <= 4:
            assert Q == S

    # Exceptional reduction: direct reconstruction with the middle d.
    special = 0
    for alpha, beta, stem in product(C, C, S):
        if len({alpha, beta, stem}) != 3:
            continue
        possible_m = set().union(*(A[x, y] for x in X - {alpha, 3}
                                         for y in Y - {beta, 3}))
        assert (C if stem == 3 and (alpha, beta) != (0, 1) else
                ({2} if stem == 3 else {stem})) <= possible_m
        if (alpha, beta) != (0, 1):
            assert possible_m == C
        special += 1

    # Exact ordinary missing-colour relations used as building blocks.
    def patterns(n, edges, ports):
        used = [set() for _ in range(n)]
        result = set()
        def visit(i):
            if i == len(edges):
                result.add(tuple(next(iter(C - used[x])) for x in ports))
                return
            x, y = edges[i]
            for c in C - used[x] - used[y]:
                used[x].add(c)
                used[y].add(c)
                visit(i + 1)
                used[x].remove(c)
                used[y].remove(c)
        visit(0)
        return result
    assert patterns(5, list(product(range(2), range(2,5))), (2,3,4)) == set(shapes)
    equal = {(c,c) for c in C}
    assert patterns(6, [e for e in product(range(3), range(3,6))
                         if e != (0,3)], (0,3)) == equal
    E8 = [(0,1),(1,2),(2,3),(5,7),(7,4),(4,6)] + [(i,i+4) for i in range(4)]
    assert patterns(8, E8, (0,3)) == equal
    print("star cases", count, "two tt", double, "special", special, "gadgets OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    verify()
