"""An infinite family distinguishing the two tests for fixed R and a.

The older cut test passes for every q. The new exit axiom fails for
every candidate with q = 1. The explicit colouring is independent of
both claims. Nothing in this program tests the conjecture in general.
"""
from itertools import combinations


def subsets(items):
    items = sorted(items)
    for size in range(len(items) + 1):
        for choice in combinations(items, size):
            yield set(choice)


def demo(h, t, exhaustive=False):
    assert h >= 1 and t >= 1
    width = 2 * h + 2
    m = width * t
    a, b = 0, 1
    E = set(range(3 * m))
    R = set(range(m))
    T0 = set(range(0, m, width))
    ends = [(i, i + m) for i in range(m)]
    ends += [(i, (i + 1) % (2 * m)) for i in range(2 * m)]
    rows = [0] * m + [1 + i % 2 for i in range(2 * m)]
    N = [{j for j in E - {i} if set(ends[i]) & set(ends[j])} for i in E]
    # Radial index in {-h, ..., h, h+1}. The last column is a separator.
    def radial(i):
        return (i + h) % width - h

    def omit(i):
        x = radial(i)
        if i in R:
            return 0 if x == 0 else 1 if x == h + 1 else 2 if x < 0 else 3
        return 0 if x >= h else 2 if x < 0 else 3

    L = [{0, 1, 2, 3} - {omit(i)} for i in range(3 * m)]
    P = [S - {b} if i not in R and a not in S else S for i, S in enumerate(L)]
    def proper(c):
        return all(c[i] != c[j] for i in E for j in N[i])

    assert proper(rows) and all(len(N[i]) == 4 for i in E)
    assert not set.intersection(*(L[i] for i in R))
    assert T0 == {i for i in R if a not in L[i]}
    # All choices of q give the same old answer. For each root take
    # two edges on its right, one on its left. No one receives > 2.
    send = {}
    for e in T0:
        for y, j in ((1, m + e), (3, m + e - 1 if e else 3*m - 1), (2, 2*m + e)):
            assert j in N[e] and {a, y} <= L[j]
            f, = (N[j] & R) - {e}
            send[e, y] = (j, f)
    assert len({j for j, f in send.values()}) == len(send) == 3 * t
    assert all(sum(f == x for j, f in send.values()) <= 4 - len(L[x] - {a})
               for x in R)
    # Independent exhaustive check of the small old cut and profile.
    if exhaustive:
        for e in T0:
            for X in subsets(L[e]):
                V = {j for j in N[e] if L[j] & X}
                assert len(X) <= sum(min(len(N[f] & V), 4 - len(L[f] - {a}))
                                     for f in R - {e})
        for D in subsets(send):
            for W in subsets(R):
                links = {j for e, y in D for f in R - {e} - W
                         for j in N[e] & N[f] if {a, y} <= L[j]}
                cap = sum(4 - len(L[f] - {a}) for f in W)
                assert len(D) <= len(links) + cap
    # A static certificate for every possible matching A. For any root e
    # left in T use W = A intersect zone. Each blocker touches its source,
    # is clean, and can only lead to more A-members within the very same W.
    for e in T0:
        cols = {(e + x) % m for x in range(-h, h + 1)}
        verts = cols | {i + m for i in cols}
        zone = {i for i in E if set(ends[i]) <= verts}
        assert zone & T0 == {e}
        assert all(b in P[i] for i in zone)
        for i in zone:
            for j in N[i]:
                if b in P[j] and j != e:
                    assert j in zone and a in P[j]
                    assert all(f in zone or (a not in P[f] and f not in R)
                               for f in N[j])
    if exhaustive:
        # Enumerate candidate edge sets without assuming A is a row.
        def match(left, chosen):
            if not left:
                yield chosen
                return
            i = min(left)
            yield from match(left - {i}, chosen)
            yield from match(left - {i} - N[i], chosen | {i})
        count = 0
        for A in match(R | {i for i in E if a in P[i]}, set()):
            T = A & T0
            if not T:
                continue
            count += 1
            for e in T:
                cols = {(e + x) % m for x in range(-h, h + 1)}
                verts = cols | {i + m for i in cols}
                W = {i for i in A if set(ends[i]) <= verts}
                assert all(b in P[i] for i in W)
                assert e in W
                for i in W:
                    for j in N[i] - A:
                        if b in P[j]:
                            assert a in P[j] and not (N[j] & (A - W))
    else:
        count = "by zone"
    # Give a list colouring by the very operation used in the argument.
    # First solve each cycle after the single deletion. Make its first
    # choice by trying both possibilities, then propagate along the cycle.
    c = [a] * m + [-1] * (2 * m)
    def visit(i):
        if i == 3*m:
            return c[i-1] != c[m]
        for colour in sorted(P[i] - {a}):
            if (i == m or c[i - 1] != colour) and (i+1 < 3*m or c[m] != colour):
                c[i] = colour
                if visit(i+1):
                    return True
        return False
    assert visit(m) and proper(c)
    for e in sorted(T0):
        seen, stack = {e}, [e]
        while stack:
            for j in N[stack.pop()] - seen:
                if c[j] in (a, b):
                    seen.add(j)
                    stack.append(j)
        for i in seen:
            c[i] = a + b - c[i]
    assert proper(c) and all(c[i] in L[i] for i in E)
    print("width", width, "zones", t, "vertices", 2*m, "candidates", count,
          "old passes, new excludes, list solution", ''.join(map(str, c)) if exhaustive else "OK")


if __name__ == "__main__":
    for h, t in ((1, 1), (2, 1), (1, 2), (3, 1)):
        demo(h, t, True)
    for h, t in ((3, 6), (25, 2), (1, 40)):
        demo(h, t)

