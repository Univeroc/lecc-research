"""Checks for SIGNEDFOUR.md. Python 3.10+, standard library only.

Run from the project root with python -B audit/active177/four_check.py.
The graph check uses the two existing enumerators in check_signed_pairs.py.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_signed_pairs import by_matchings, colorings, pairs, read6, stars


def check_arithmetic():
    a, q, z = map(Fr, (1, 3, 8))
    nodes = tuple(map(Fr, (2, 4, 5)))
    D = {t: prod(t - r for r in nodes if r != t) for t in nodes}
    h = {t: (t - a) * (t - q) * (t - z) / D[t] for t in nodes}
    delta = sum(nodes) - a - q - z
    A = {t: (t - h[t], t**2 + delta * t - 2*t*h[t]) for t in nodes}
    B = {t: tuple(3*A[t][j] - sum(A[r][j] for r in nodes) for j in (0, 1))
         for t in nodes}

    def score36(u, v):
        terms = []
        for t in nodes:
            c = 1 - (t-u)*(t-v)/D[t]
            b = 2*t*c + sum(nodes) - t - u - v
            terms.append((t-q)*(t-a)/(t-z) * (B[t][0]*b - B[t][1]*c))
        return 36 * sum(terms)

    const = score36(0, 0)
    linear = score36(1, 0) - const
    mixed = score36(1, 1) - const - 2*linear
    assert (const, linear, mixed) == (3638, -1492, 641)
    assert score36(0, 1) == score36(1, 0)
    print("36 times expression, coefficients of 1, u+v, uv:",
          int(const), int(linear), int(mixed))
    print("fixed pairs:", [int(score36(u, v)) for u, v in combinations((a, q, z), 2)])
    print("one free variable, linear coefficients:", [int(linear + mixed*u) for u in (a, q, z)])
    for u, v in combinations((a, q, z, Fr(14), Fr(21)), 2):
        assert score36(u, v) == const + linear*(u+v) + mixed*u*v != 0


def ordinary(E):
    S = stars(E)
    F = colorings(E, S)
    F2 = dict((row, w) for w, row in by_matchings(E, S))
    assert len(F) == len(F2) and len({w * F2[c] for w, c in F}) == 1
    print("order", len(S), "factorizations", len(F), "signs", sorted(w for w, c in F))
    return S, F


def components(E, vertices):
    todo = set(vertices)
    pieces = []
    while todo:
        done = {min(todo)}
        old_size = 0
        while old_size < len(done):
            old_size = len(done)
            done.update(x for e in E if done.intersection(e) for x in e if x in todo)
        pieces.append(done)
        todo -= done
    return pieces


def graph_check():
    # The graph6 string is R4/cubic12.g6, zero-based index 46.
    H = read6("KiaPP?ECOQ?F")
    SH, FH = ordinary(H)
    assert len(FH) == 2 and sum(w for w, c in FH) == 0
    # Replace two vertices of K4.  The two remaining vertices are 22,23.
    E = [(u-1+k, v-1+k) for k in (0, 11) for u, v in H if u != 0]
    E.extend([(0, 11), (3, 22), (4, 23), (14, 22), (15, 23), (22, 23)])
    E.sort()
    S, F = ordinary(E)
    assert len(F) == 4 and sum(w for w, c in F) == 0
    assert all(len(components([e for j, e in enumerate(E) if row[j] != b], range(24))) == 1
               for w, row in F for b in range(3))
    Z = {j for j, row in enumerate(pairs(len(E), F)) if not any(row)}
    roots = [v for v, st in enumerate(S) if set(st) <= Z]
    assert roots == [22, 23]
    print("zero stars", roots, "zero edges", [E[j] for j in sorted(Z)])
    for r in roots:
        rows = []
        for w, row in sorted(F, reverse=True):
            pin = {row[e]: i for i, e in enumerate(S[r])}
            rows.append([pin[b] for b in row])
        A, B, C, D = rows
        active = [E[j] for j in range(len(E)) if j not in Z]
        assert all((j in Z) == (A[j] == B[j]) for j in range(len(E)))
        assert all(sorted((a, b)) == sorted((c, d)) for a, b, c, d in zip(*rows))
        pieces = components(active, {v for e in active for v in e})
        assert pieces == [set(range(11)), set(range(11, 22))]
        for X in pieces:
            cut = [j for j, e in enumerate(E) if len(X.intersection(e)) == 1]
            assert len(cut) == 3 and set(cut) <= Z
            sizes = []
            for label in range(3):
                T = {v for v in X if any(e in Z and A[e] == label for e in S[v])}
                sizes.append(sorted(map(len, components(active, T))))
            assert sorted(sizes) == [[1], [1, 2], [1, 2]]
            print("root", r, "region", min(X), "cut", [E[j] for j in cut],
                  "sizes by type", sizes)


if __name__ == "__main__":
    check_arithmetic()
    graph_check()
