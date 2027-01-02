"""Finite arithmetic, small obstructions and the template of LECC_ROW_GIRTH.md."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from collections import Counter


def check_lll():
    k = 7
    N = 2*k*50*(k-1)**49
    x, y = Q(1, 5*k**2), Q(1, 20*k*N)
    assert (Q(2, 5)+Q(1, 20))/(1-x) < Q(1, 2)
    a = Q((k-1)**2, k**(k-2))/(x*Q(3, 5))
    b = Q(2*(k-1), k**(k-3))**24/(y*Q(3, 5)**50)
    assert a < Q(875, 1000) and b < Q(97, 1000)
    assert Q(8, 7)**2 * Q(7, 6)**2 / 8 < 1
    assert Q(8, 7)**2 * Q(7, 6)**73 / 8**24 < 1
    print("LLL ratios at 7", float(a), float(b))


def small_rows():
    # All proper three-colorings of K3,3 via the permutations on its left side.
    col = range(3)
    diag = set()
    for rows in product(permutations(col), repeat=3):
        if all(len(set(column)) == 3 for column in zip(*rows)):
            diag.add(tuple(rows[i][i] for i in col))
    expected = {t for t in product(col, repeat=3) if len(set(t)) != 2}
    assert diag == expected
    assert all(len({(x[i], x[j]) for x in diag}) == 9
               for i, j in combinations(col, 2))
    print("K3,3 compatible row values", len(diag), "minimal forbidden", 27-len(diag))


def petersen():
    edges = ([(i, (i+1) % 5) for i in range(5)] +
             [(i+5, 5+(i+2) % 5) for i in range(5)] +
             [(i, i+5) for i in range(5)])
    matchings = [set(f) for f in combinations(edges, 5)
                 if len({v for e in f for v in e}) == 10]
    assert len(matchings) == 6
    assert all(len(a & b) == 1 for a, b in combinations(matchings, 2))
    assert all(sum(e in a for a in matchings) == 2 for e in edges)
    for c in (1, 2, 3):
        # For the trial for c, only c gets read off the realization.
        marginal = {e: Counter() for e in edges}
        for f in matchings:
            for other in {1, 2, 3} - {c}:
                for e in edges:
                    marginal[e][c if e in f else other] += Q(1, 12)
        for m in marginal.values():
            assert m == {i: Q(1, 3) for i in (1, 2, 3)}
    print("Petersen perfect matchings", len(matchings), "no disjoint pair")
    return edges


def check_base(edges, k):
    # Check the d-row witness and colors transmissible after forbidding
    # the listed colors in each wire. No high-girth gadget enumeration.
    rows = [1, 2, 1, 2, 3] + [1, 2, 2, 3, 1] + 5*[4]
    assert len(rows) == len(edges)
    for v in range(10):
        incident = [row for e, row in zip(edges, rows) if v in e]
        assert len(set(incident)) == len(incident) == 3
        extra = set(range(1, k)) - set(incident)
        assert len(extra) == k-4
    palette = set(range(1, k+1))
    for j in [None, *range(4, k)]:
        expected = {1, 2, 3} if j is None else {j}
        banned = [k, *sorted(palette - {k} - expected), k]
        assert palette - set(banned) == expected
    # One changed matching edge in the two-block construction of section 5.
    val = {(b, side, i): i for b, side, i in product(range(2), range(2), palette)}
    val[0, 0, 1] = val[1, 1, 1] = 2
    for b, side, i in val:
        count = Counter(val[b, 1-side, j] for j in palette if j != i)
        assert max(count.values()) <= 2
    assert [sum(val[0, side, i] != 1 for i in palette) for side in (0, 1)] == [k, k-1]


if __name__ == "__main__":
    check_lll()
    small_rows()
    graph = petersen()
    for k in range(7, 16):
        check_base(graph, k)
    print("k=7..15: base ordinary rows, wire palettes and bipartite imbalance OK")
