"""Actual block boundary projections in the 12-vertex, 28-vertex and prism examples.
Standard library only, no preset list solution or fixed colour grouping.
"""

from itertools import combinations, product
from collections import Counter


def examples():
    E = []
    for t, i in product(range(3), repeat=2):
        E.extend([(3 * t + i, 3 * ((t + 1) % 3) + (i + 1) % 3), (3 * t + i, 9 + t)])
    yield "three triangles", E, "111111222222333333", (1, 2)
    E = []
    for i in range(4):
        p, q = 6 * i, 24 + i
        E.extend([(p + 1, p + 2), (p + 3, p + 4), (p + 5, q), (q, p)])
    E.extend(
        [
            (0, 7),
            (1, 9),
            (2, 6),
            (3, 8),
            (4, 16),
            (5, 22),
            (10, 17),
            (11, 23),
            (12, 19),
            (13, 21),
            (14, 18),
            (15, 20),
        ]
    )
    E.extend((2 * i, 2 * i + 1) for i in range(12))
    E.extend([(24, 25), (26, 27)])
    yield (
        "old fixed grouping obstruction",
        E,
        "333333333333333312121212121244433444333312",
        (3, 4),
    )
    E = [
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 0),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 9),
        (9, 5),
        (0, 5),
        (1, 6),
        (2, 7),
        (3, 8),
        (4, 9),
    ]
    yield "pentagonal prism", E, "334132222122241", (2, 4)


def compile_graph(E, word):
    m = tuple(map(int, word))
    assert len(m) == len(E)
    U = set(range(len(E)))
    B = []
    while U:
        b = [min(U)]
        U.remove(b[0])
        for e in b:
            for f in sorted(U):
                if m[f] == m[e] and set(E[e]) & set(E[f]):
                    b.append(f)
                    U.remove(f)
        B.append(sorted(b))
    vertices = sorted(set().union(*map(set, E)))
    assert all(sum(x in e for e in E) == 3 for x in vertices)
    contacts = {
        x: [i for i, b in enumerate(B) if any(x in E[e] for e in b)] for x in vertices
    }
    contacts = {x: t for x, t in contacts.items() if len(t) > 1}
    ports = [sorted(x for x, l in contacts.items() if i in l) for i in range(len(B))]
    beta = 1 + sum(len(v) - 1 for v in contacts.values()) - len(B)
    A = [(i, j) for i, j in combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]
    return m, B, contacts, ports, beta, A


def test(name, E, word, chosen):
    m, B, I, ports, beta, A = compile_graph(E, word)
    all4 = set(range(1, 5))
    print(name, "blocks", len(B), "rank", beta)
    for a, b in combinations(range(1, 5), 2):
        P = {a, b}
        new = tuple(b if z == a else z for z in m)

        def project(i):
            H = B[i]
            records = {}
            colors = {}
            S = all4 - {m[H[0]]}
            T = all4 - {new[H[0]]}
            pairs = sorted((x, y) for x in S for y in T if x == y or {x, y} <= P)

            def build():
                if len(colors) == len(H):
                    state = []
                    for v in ports[i]:
                        es = [e for e in H if v in E[e]]
                        state.append(
                            tuple(frozenset(colors[e][t] for e in es) for t in [0, 1])
                        )
                    records.setdefault(tuple(state), dict(colors))
                    return

                def choices(e):
                    return [
                        z
                        for z in pairs
                        if all(
                            z[0] != y[0] and z[1] != y[1]
                            for f, y in colors.items()
                            if set(E[e]) & set(E[f])
                        )
                    ]

                _, e, L = min(
                    (len(G), e, G) for e in H if e not in colors for G in [choices(e)]
                )
                for z in L:
                    colors[e] = z
                    build()
                    del colors[e]

            build()
            return records

        tables = [project(i) for i in range(len(B))]
        # Each comparison checks disjoint used sets at a single contact in both coordinates.
        constraints = []
        for v, L in I.items():
            for i, j in combinations(L, 2):
                p, q = ports[i].index(v), ports[j].index(v)
                constraints.extend([(i, p, j, q), (j, q, i, p)])

        def join(D):
            while True:
                old = sum(map(len, D))
                for i, p, j, q in constraints:
                    opt = {t[q] for t in D[j]}
                    D[i] = [
                        u
                        for u in D[i]
                        if any(
                            u[p][0].isdisjoint(y[0]) and u[p][1].isdisjoint(y[1])
                            for y in opt
                        )
                    ]
                    if not D[i]:
                        return None
                if sum(map(len, D)) == old:
                    break
            if all(len(t) == 1 for t in D):
                return [t[0] for t in D]
            _, i = min((len(t), i) for i, t in enumerate(D) if len(t) > 1)
            for u in D[i]:
                out = join(D[:i] + [[u]] + D[i + 1 :])
                if out:
                    return out

        states = join([list(t) for t in tables])
        assert states
        z = {}
        for T, k in zip(tables, states):
            z.update(T[k])
        assert len(z) == len(E)
        j0, j1 = [sum(mm[i] != mm[j] for i, j in A) for mm in [m, new]]
        for t, mm in enumerate([m, new]):
            assert all(z[i][t] in all4 - {mm[i]} for i in z)
            assert all(z[i][t] != z[j][t] for i, j in A)
        assert all(x == y or {x, y} == P for x, y in z.values())
        if (a, b) == chosen:
            print(
                "a,b",
                chosen,
                "J",
                j0,
                j1,
                "paired boundary counts",
                dict(Counter(map(len, tables))),
            )
            for t in [0, 1]:
                print("".join(str(z[i][t]) for i in range(len(E))))
        assert j0 >= j1
    print("all six compressions have paired lifts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for case in examples():
        test(*case)
