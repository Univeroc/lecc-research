"""Check short words and closure, using sets of true pairs rather than bit products."""

import json
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, product
from pathlib import Path

A = (0, 1, 2)
I = frozenset(zip(A, A))


def advance(S, R, T, op):
    return frozenset(
        (x, y)
        for x, z in R
        for y in T
        if (op == "F" and (z not in T or z == y))
        or (op == "B" and (y not in S or z == y))
        or (op == "U" and z != y)
    )


def rows(R, T):
    return [sum(2**i for i, b in enumerate(T) if (a, b) in R) for a in A]


def parse(w):
    S, R, u, c = A, I, 0, 0
    for op, P in w["word"]:
        T = tuple(P)
        assert len(set(T)) == len(T) == 3 and op in ("F", "B", "U")
        R = advance(S, R, T, op)
        c += S != T
        u += op == "U"
        S = T
    assert (
        w["rows"] == rows(R, S)
        and w["end"] == list(S)
        and u == w["u"]
        and c == w["cost"]
    )
    assert c <= (2 if len(set(S) & set(A)) < 2 else 3) and u <= 1
    return S, R, u, c


@cache
def rename(T):
    new = [t for t in T if t not in A]
    p = {v: (v if v in A else 3 + new.index(v)) for v in T}
    return tuple(p[v] for v in T), p


def main():
    bank = defaultdict(list)
    for w in json.loads(
        Path(__file__).with_name("paths.json").read_text(encoding="utf8")
    ):
        S, R, u, c = parse(w)
        bank[S, u].append((R, c))
    print("short words verified", sum(map(len, bank.values())))
    base = A, I, 0
    seen = {base}
    queue = deque([base])
    summary = Counter()
    steps = 0
    while queue:
        S, R, u = queue.popleft()
        h = len(set(S) & set(A))
        if u == 2:
            assert R == frozenset(product(A, S))
        else:
            c = min(cost for Z, cost in bank[S, u] if Z <= R)
            summary[h, u, c] += 1
            assert c <= (2 if h < 2 else 3)
        for T in combinations(range(9), 3):
            P, p = rename(T)
            for op in "FBU":
                Q = advance(S, R, T, op)
                N = frozenset((x, p[y]) for x, y in Q)
                v = P, N, min(u + int(op == "U"), 2)
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
                steps += 1
    print(
        "states",
        len(seen),
        "transitions",
        steps,
        "u>=2",
        sum(t == 2 for _, _, t in seen),
    )
    print("overlap  u  covered at cost 0,1,2,3 (first in supplied bank)")
    for h, u in product(range(4), range(2)):
        print(h, u, [summary[h, u, c] for c in range(4)])
    assert len(seen) == 386 and steps == 97272
    S, R = A, I
    for op, T in zip("FBF", [(0, 1, 3), (0, 2, 3), A]):
        R = advance(S, R, T, op)
        S = T
    assert rows(R, A) == [5, 4, 7] and (1, 1) not in R
    for M in combinations(range(6), 3):
        for a, b in product("FB", repeat=2):
            assert I <= advance(M, advance(A, I, M, a), A, b)
    print("same-table FBF witness", rows(R, A), "two-change diagonal checks", 20 * 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
