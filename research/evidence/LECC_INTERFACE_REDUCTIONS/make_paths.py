"""Find short, explicitly named witnesses. No name quotient is used here."""

import json
from functools import cache
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path

A = (0, 1, 2)


@cache
def transition(S, T, op):
    def row(x):
        if op == "F":
            return 7 if x not in T else 1 << T.index(x)
        if op == "B":
            return sum(1 << i for i, y in enumerate(T) if y == x or y not in S)
        return 7 if x not in T else 7 ^ (1 << T.index(x))

    a, b, c = map(row, S)
    return (0, a, b, a | b, c, c | a, b | c, 7)


def main():
    masks = list(combinations(range(6), 3))
    q = [(0, 0, (), A, (1, 2, 4), 0)]
    D = {}
    while q:
        c, l, w, S, M, u = heappop(q)
        if (S, M, u) in D:
            continue
        D[S, M, u] = c, w
        for T in masks:
            d = c + int(S != T)
            if d > 3:
                continue
            for op in "FB" if u else "FBU":
                R = transition(S, T, op)
                N = tuple(R[m] for m in M)
                v = u + (op == "U")
                if (T, N, v) not in D:
                    heappush(q, (d, l + 1, w + ((op, T),), T, N, v))
    result = []
    for (T, M, u), (cost, word) in sorted(D.items()):
        if tuple(x for x in T if x >= 3) != tuple(range(3, 3 + sum(x >= 3 for x in T))):
            continue
        if any(
            U == T
            and t == u
            and N != M
            and b <= cost
            and all(m & n == n for m, n in zip(M, N))
            for (U, N, t), (b, _) in D.items()
        ):
            continue
        result.append({"end": T, "rows": M, "u": u, "cost": cost, "word": word})
    output = Path(__file__).with_name("paths.json")
    output.write_text(
        "[\n"
        + ",\n".join(json.dumps(w, separators=(",", ":")) for w in result)
        + "\n]\n",
        encoding="utf8",
        newline="\n",
    )
    print("short witnesses", len(result))


if __name__ == "__main__":
    main()
