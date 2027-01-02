"""A strict separation of the two static row tests, for one fixed row and a=0.

No tree theorem or solver needed.  The lists and edge identities are explicit.
Both tests quantify over every possible matching, not just an example.
"""
from itertools import combinations, product

# Four vertices on the spine u-v-w-x, one extra 0-list leaf at u and x,
# and one non-0-list leaf at each spine vertex.  The first two edges form R.
ends = [(0, 1), (2, 3), (1, 2), (0, 4), (3, 5),
        (0, 6), (1, 7), (2, 8), (3, 9)]
rows = [0, 0, 1, 1, 1, 2, 2, 2, 2]
E = set(range(len(ends)))
R = {0, 1}
L = [{0, 1, 2} if i in (2, 3, 4) else {1, 2, 3} for i in range(len(ends))]
N = [{j for j in E - {i} if set(ends[i]) & set(ends[j])} for i in E]
a = 0
room = [max(0, len(N[i]) - len(L[i] - {a})) for i in E]


def subsets(X):
    for k in range(len(X) + 1):
        for v in combinations(sorted(X), k):
            yield set(v)


def matches():
    for A in subsets(E):
        T = {i for i in A if a not in L[i]}
        if T and T <= R and not any(N[i] & A for i in A):
            yield T, A


def old(T, A):
    for e in T:
        for X in subsets(L[e]):
            B = {j for j in N[e] if L[j] & X}
            denied = {j for j in B if a not in L[j]}
            cap = sum(min(room[f], len((B - denied) & N[f])) for f in A - {e})
            if len(X) > len(denied) + cap:
                return False
    return True


def fails_cut(T, A):
    for D in subsets({(i, b) for i in T for b in L[i]}):
        denied = {(i, j) for i, b in D for j in N[i] if b in L[j] and a not in L[j]}
        for W in subsets(A):
            links = {j for i, b in D for f in A - W if f != i
                     for j in N[f] & N[i] if {a, b} <= L[j]}
            rhs = len(denied) + len(links) + sum(room[f] for f in W)
            if len(D) > rhs:
                return len(D), len(denied), len(links), W, rhs
    return None


def proper(c):
    return all(c[i] != c[j] for i in E for j in N[i])


if __name__ == "__main__":
    assert proper(rows) and R == {i for i in E if rows[i] == 0}
    # Give an actual list solution, independently of both static checks.
    c = next(q for q in product(*map(sorted, L)) if proper(q))
    print("list solution", c)
    pairs = list(matches())
    old_pass = [p for p in pairs if old(*p)]
    cut_pass = [p for p in pairs if fails_cut(*p) is None]
    print("pairs", len(pairs), "old", old_pass, "cut", cut_pass)
    assert old_pass == [(R, R)] and cut_pass == []
    detail = fails_cut(R, R)
    assert detail == (6, 4, 1, set(), 5)
    print("old survivor: D, denied, links, W, RHS =", detail)

