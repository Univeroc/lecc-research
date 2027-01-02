"""Finite checks for LECC_STAR_SEPARATION.md. Python 3.11, standard library."""
from itertools import combinations, combinations_with_replacement, permutations, product


def profiles(k, d, q):
    # A column is the set of arm indices containing one name.
    # We examine every multiset of q columns of size >= 2 and every bipartition.
    cols = [m for m in range(1, 1 << d) if m.bit_count() >= 2]
    cuts = range(1, 1 << (d - 1))
    relabel = [
        {m: sum(1 << perm[i] for i in range(d) if m & (1 << i)) for m in cols}
        for perm in permutations(range(d))
    ]
    before, after = set(), set()
    for row in combinations_with_replacement(cols, q):
        if sum(m.bit_count() for m in row) != k*d:
            continue
        if any(sum(bool(m & (1 << i)) for m in row) != k for i in range(d)):
            continue
        key = min(tuple(sorted(p[m] for m in row)) for p in relabel)
        if key in before:
            continue
        before.add(key)
        for cut in cuts:
            a = {i for i, m in enumerate(row) if m & cut}
            b = {i for i, m in enumerate(row) if m & ~cut}
            if a-b and b-a and len(a & b) <= k:
                break
        else:
            after.add(key)
    print("k,d,q:", k, d, q, "before/after:", len(before), len(after))
    for key in sorted(after):
        print(" ".join("".join(str(i+1) for i in range(d) if m >> i & 1) for m in key))
    return after


def test_center(k):
    # The outside colours only matter through their subsets inside the relay table.
    # Enumerate which colours are used at the two ends of the two bundles.
    p = frozenset(range(k))
    subsets = [frozenset(c) for n in range(k+1) for c in combinations(p, n)]
    checks = 0
    for left_size in range(1, k):
        for x, y in product(subsets, repeat=2):
            if len(x) > k-left_size or len(y) > left_size:
                continue
            # Minimise the number of blank relay edges with the terminal colours fixed.
            best = k
            for a in subsets:
                if len(a) > left_size or a & x:
                    continue
                for b in subsets:
                    if len(b) <= k-left_size and not (b & y or b & a):
                        best = min(best, k-len(a)-len(b))
            assert best == len(x & y)
            checks += 1
    print("relay k, checks:", k, checks)


def test_chain(k):
    # All single-exchange sequences on a 2k-name ground set, changing each
    # differing item once. Symmetry fixes the first list. Test both transfer
    # directions, including possible choices outside the far palette.
    start = frozenset(range(k))
    checks = 0
    for h in range(1, k+1):
        for removed in permutations(start, h):
            sequence = [start]
            for i, old in enumerate(removed):
                sequence.append((sequence[-1] - {old}) | {k+i})
            pairs = {(s, s) for s in start}
            for p, q in zip(sequence, sequence[1:]):
                # p is nearer the old far vertex, q nearer the modified star.
                pairs = {(s, new) for s, old in pairs for new in q
                         if new not in (p - {old})}
            end = sequence[-1]
            for s, new in pairs:
                assert new not in start or new == s
            assert all((s, s) in pairs for s in start & end)
            checks += 1
    print("chain k, checks:", k, checks)


def test_parallel():
    # Two changed arms sharing the far endpoint. No assumption of unique
    # newly introduced names, nor of equality of the other endpoint choices.
    k = 3
    old = frozenset(range(4))
    candidates = [frozenset(t) for t in combinations(range(6), k)]
    count = 0
    for q1, q2 in product(candidates, repeat=2):
        for t1, t2 in product(q1, q2):
            if t1 == t2:
                continue
            for r1, r2, other in permutations(old, 3):
                if (t1 in old and t1 != r1) or (t2 in old and t2 != r2):
                    continue
                assert len({t1, t2, other}) == 3
                count += 1
    print("two parallel arms, readback checks:", count)


if __name__ == "__main__":
    for k in range(2, 6):
        test_center(k)
        test_chain(k)
    test_parallel()
    for d, q, n in [(3, 6, 1), (4, 6, 3), (4, 7, 2), (4, 8, 0)]:
        assert len(profiles(4, d, q)) == n
