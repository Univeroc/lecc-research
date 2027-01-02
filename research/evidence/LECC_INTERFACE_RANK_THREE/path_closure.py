"""Saturate paths on arbitrary three-element colour lists. Independent of the SAT encoding."""

from itertools import combinations, permutations, product
from collections import deque, Counter
from functools import lru_cache

C = tuple(range(3))


@lru_cache(None)
def step(S, T, k):
    return tuple(
        sum(
            1 << j
            for j, y in enumerate(T)
            if (
                (x == y or x not in T)
                if k == 0
                else (x == y or y not in S)
                if k == 1
                else x != y
            )
        )
        for x in S
    )


def classify(T, R, turns):
    if turns == 0:

        def covers(B):
            return all((x & y) == y for x, y in zip(R, B))

        if any(covers(step(C, T, k)) for k in (0, 1)):
            return "F/R"
        assert 7 in R and R[0] & R[1] & R[2]
        assert any(all(R[i] >> p[i] & 1 for i in C) for p in permutations(C))
        return "M"
    if turns == 1:
        if all(x & y == y for x, y in zip(R, step(C, T, 2))):
            return "U"
        assert sum(x.bit_count() for x in R) >= 8
        return "X"
    assert R == (7, 7, 7)
    return "complete"


def paths():
    # Current tuple T is sorted. Only the names shared with the start set must survive.
    # A next set may reuse all 3+3 known labels and bring 3 fresh ones.
    base = (C, (1, 2, 4), 0)
    seen = {base}
    queue = deque([base])
    cnt = Counter()
    n = 0
    while queue:
        S, R, turns = queue.popleft()
        cnt[classify(S, R, turns)] += 1
        for T in combinations(range(9), 3):
            raw = tuple(x for x in T if x < 3)
            canon = raw + tuple(range(3, 6 - len(raw)))
            for k in range(3):
                x, y, z = step(S, T, k)
                masks = (0, x, y, x | y, z, z | x, z | y, 7)
                assert x | y | z == 7
                state = (canon, tuple(masks[m] for m in R), min(turns + (k == 2), 2))
                if state not in seen:
                    seen.add(state)
                    queue.append(state)
                n += 1
    print("path states", len(seen), "transitions", n, dict(cnt))


def junctions():
    # Enumerate every triple of three-element sets up to renaming.
    n = 0
    for B in combinations(range(6), 3):
        for D in combinations(range(9), 3):
            old = (C, B, D)
            common = {x for x in range(9) if sum(x in t for t in old) >= 2}
            if len(common) < 4:
                T = sorted(common) + list(range(9, 12 - len(common)))
                fresh = (T, T, T)
            else:
                assert len(common) == 4
                omit = [min(common - set(t)) for t in old]
                assert len(set(omit)) == 3
                fresh = tuple(sorted(common - {v}) for v in omit)
            for i, j in combinations(C, 2):
                for x in set(old[i]) & set(old[j]):
                    assert x in fresh[i] and x in fresh[j]
                    for h in (i, j):
                        assert step(old[h], tuple(fresh[h]), 0)[
                            old[h].index(x)
                        ] == 1 << fresh[h].index(x)
            n += 1
    print("three-list contacts", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    paths()
    junctions()
