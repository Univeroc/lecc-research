"""Exact small checks for LECC_SW_SPLICE_CUT. Standard Python 3.11."""
from itertools import combinations, product
from collections import Counter

# Three bits are present in each allowed list, on the four-colour palette.
full = 15
palettes = tuple(full ^ (1 << i) for i in range(4))
words = tuple((1 << i, 1 << j) for i, j in product(range(4), repeat=2))


def pass_pair(w, a, b):
    return a == b or not a & w or not b & w


def allows(edges, lists, a, b):
    used = [a, 0, 0, b, 0, 0]
    # Try the most constrained edge. No ordinary rows or auxiliary
    # constraints are used to decide actual list feasibility.
    def search(left):
        if not left:
            return True
        best = 5
        for i in left:
            x, y = edges[i]
            avail = lists[i] & ~(used[x] | used[y])
            if not avail:
                return False
            if avail.bit_count() < best:
                best, j, opts = avail.bit_count(), i, avail
        x, y = edges[j]
        rest = left - {j}
        while opts:
            c = opts & -opts
            opts ^= c
            used[x] |= c
            used[y] |= c
            if search(rest):
                return True
            used[x] ^= c
            used[y] ^= c
        return False
    return search(set(range(len(edges))))


def boards():
    # Rows Y, columns X. The sealing edge x0 t is not included.
    rows = [[v for v in product(range(4), repeat=3) if sum(v) == d] for d in (2, 3, 3)]
    for m in product(*rows):
        if tuple(map(sum, zip(*m))) != (2, 3, 3):
            continue
        edges = [(x, y+3) for y, row in enumerate(m)
                 for x, n in enumerate(row) for _ in range(n)]
        reach = {0}
        for _ in range(5):
            for x, y in edges:
                if x in reach or y in reach:
                    reach.update((x, y))
        if len(reach) == 6:
            yield edges


def options(edges):
    places = set()
    for i, j in combinations(range(len(edges)), 2):
        if {edges[i][0], edges[j][0]} == {1, 2} and {edges[i][1], edges[j][1]} == {4, 5}:
            places.add(i if edges[i][1] == 4 else j)
    return places


def exhaustive():
    graphs, cases, tests = Counter(), Counter(), Counter()
    for edges in boards():
        fresh = options(edges)
        group = len(fresh)
        assert group
        graphs[group] += 1
        # Vary all three lists at w (Y1), the list at t (Y0) and the
        # remaining Y-star list independently. Edges are ordered by Y.
        for t, e0, e1, e2, other in product(palettes, repeat=5):
            lists = [t, t, e0, e1, e2, other, other, other]
            cases[group] += 1
            i = next(iter(fresh))
            if group == 1:
                rem = {lists[j] for j in (2, 3, 4) if j != i}
                s = min(rem)
            for a, b in words:
                if group == 1:
                    promised = any(lists[i] & z and (len(rem) > 1 or pass_pair(s, a, z))
                                   and pass_pair(t, z, b) for z in (1, 2, 4, 8))
                else:
                    promised = pass_pair(t, a, b)
                if promised:
                    assert allows(edges, lists, a, b), (edges, lists, fresh, a, b)
                    tests[group] += 1
    print("positions, graphs, list assignments, positive pair checks")
    for group in sorted(graphs):
        print(group, graphs[group], cases[group], tests[group])
    print("total", sum(graphs.values()), sum(cases.values()), sum(tests.values()))


def barrier():
    # Two exceptional Y-stars. Matrix for the small counterexample
    # to a one-bundle test, with input and output lists both 012.
    edges = [(0, 4), (0, 5), (1, 3), (2, 3), (1, 4), (1, 4), (2, 5), (2, 5)]
    lists = [7, 7, 11, 11, 14, 14, 13, 13]
    matrix = [''.join(str(int(allows(edges, lists, a, b)))
                      for b in (1, 2, 4)) for a in (1, 2, 4)]
    assert matrix == ['011', '101', '111']
    print("two exceptional stars", '/'.join(matrix))


if __name__ == "__main__":
    exhaustive()
    barrier()
