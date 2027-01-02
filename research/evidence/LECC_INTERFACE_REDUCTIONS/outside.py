"""Compress from the three outside cycles in LECC_INTERFACE_COMPONENTS, §§5-6.
The attached fixture.py retains only the earlier graph constructor and graph checks.
"""

from fixture import I, S, build, normal, q, stats
from layers import solve


def shorten(g, m):
    n = 2 * m
    h = {
        e: v
        for e, v in g.items()
        if e[0] not in {"arm", "mid", "spoke"}
        and not (e[0] == "ring" and 1 <= e[2] <= n + 1)
    }
    for i in I:
        u, _, s, r = g["ring", i, 1]
        _, v, t, a = g["ring", i, n + 1]
        assert s == t == i and r == a == i
        h["direct", i] = u, v, i, r
    assert stats(h) == (12, 18, 3, 6, 4)
    return h


def lift(g, m, z):
    w = {e: z[e] for e in g if e in z}
    for e, (_, _, _, row) in g.items():
        if e[0] in ("arm", "mid"):
            w[e] = row
    for i in I:
        x = z["direct", i]
        # The true spoke colour may differ from the original ordinary row.
        y = q[i] if x != q[i] else 4
        (a,) = S[i] - {x, y}
        for j in range(1, 2 * m + 2):
            w["ring", i, j] = x if j % 2 else a
        for j in range(m):
            for t in [0, 1]:
                w["spoke", i, j, t] = y
    normal(g, w)
    assert all(w[e] == c for e, c in z.items() if e[0] != "direct")
    return w


def main():
    for twist in [False, True]:
        for m in [2, 3, 5, 30]:
            g, _ = build(m, twist)
            h = shorten(g, m)
            seen = set()
            count = 0
            for z in solve({e: (u, v, S[s], r) for e, (u, v, s, r) in h.items()}):
                normal(h, z)
                seen.add(tuple(z["direct", i] for i in I))
                lift(g, m, z)
                count += 1
            assert count == 248 and len(seen) == 27
            print(
                "twist",
                twist,
                "m",
                m,
                "old",
                stats(g),
                "new",
                stats(h),
                "solutions",
                count,
                "direct triples",
                len(seen),
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
