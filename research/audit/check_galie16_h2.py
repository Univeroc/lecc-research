"""Static H2 certificate for edge (2,8) in Galié's Example 7.10.

Run with Python 3.10+ using only the standard library.
Two exact evaluations: local determinants and grid finite differences.
All coefficient computations take place over the integers.
"""
from itertools import combinations, permutations
from math import factorial, comb, prod
from collections import defaultdict

FACES = "102 207 324 824 548 568 163 016 213 537 435 637 605 507 678 728".split()
E = [(i, j) for i, j in combinations(range(16), 2)
     if len(set(FACES[i]) & set(FACES[j])) == 2]
R = 6
J = tuple(i for i in range(24) if i != R)
ORDER = (0, 7, 6, 8, 1, 12, 13, 9, 11, 5, 14, 15, 2, 3, 4, 10)
STARS = [tuple(i for i in J if v in E[i]) for v in ORDER]
PAIRS = [(a, b) for a, b in combinations(J, 2) if set(E[a]) & set(E[b])]
NEAR = {i: tuple(j for j in J if j != i and set(E[i]) & set(E[j])) for i in J}

def check(ok, label):
    if not ok:
        raise ValueError(label)

def determinant(t):
    # Expand a Vandermonde determinant at each vertex. A boundary entry
    # records the exponent required at the other end of an unfinished edge.
    states = {(): 1}
    for star in STARS:
        nxt = defaultdict(int)
        for powers in permutations(range(len(star))):
            sign = (-1)**sum(a > b for a, b in combinations(powers, 2))
            for key, value in states.items():
                if not value:
                    continue
                need = dict(key)
                for i, q in zip(star, powers):
                    if i in need:
                        if need.pop(i) != q:
                            break
                    elif 0 <= t[i] - q <= 2:
                        need[i] = t[i] - q
                    else:
                        break
                else:
                    nxt[tuple(sorted(need.items()))] += sign * value
        states = nxt
    return states.get((), 0)

def differences(t):
    # On product grids 0..t_i every improper assignment contributes zero.
    # Visit every other assignment once, using a smallest-domain branch.
    assigned = {}
    def visit(weight):
        if len(assigned) == len(J):
            return weight * prod(assigned[b] - assigned[a] for a, b in PAIRS)
        choices = None
        for i in J:
            if i in assigned:
                continue
            options = set(range(t[i]+1)) - {assigned[j] for j in NEAR[i] if j in assigned}
            if not options:
                return 0
            if choices is None or len(options) < len(choices):
                edge, choices = i, options
        ans = 0
        for x in choices:
            assigned[edge] = x
            ans += visit(weight * (-1)**(t[edge]-x) * comb(t[edge], x))
            del assigned[edge]
        return ans
    q, rem = divmod(visit(1), prod(factorial(t[i]) for i in J))
    check(rem == 0, "nonintegral coefficient")
    return q

def verify():
    check(len(E) == 24 and E[R] == (2, 8) and sorted(ORDER) == list(range(16)), "graph")
    check(len(PAIRS) == 44 and sorted(p for s in STARS for p in combinations(s, 2)) == PAIRS, "pairs")
    for u, small, rows, pivot in [(2, (5, 7), (3, 4, 23), 3),
                                  (8, (2, 15), (0, 4, 9), 0)]:
        b = {i: 2 - int(u in E[i]) for i in J}
        check(tuple(i for i in J if b[i] == 1) == small and sum(b.values()) == 44, "degrees")
        def coeff(t):
            check(sum(t.values()) == 44 and min(t.values()) >= 0, "target")
            x, y = determinant(t), differences(t)
            check(x == y, ("coefficient mismatch", u, t, x, y))
            return x
        check(coeff(b) == 0, "top coefficient")
        A = {i: [coeff({k: b[k] - (k == i) + (k == j) for k in J}) for j in J] for i in rows}
        z = [-a + c + d for a, c, d in zip(*(A[i] for i in rows))]
        check([x % 3 for x in z] == [int(j == pivot) for j in J], "row identity")
        print("Endpoint", u, "short lists", small, "rows", rows, "pivot", pivot, E[pivot])
        print("Integer combination in J order:", z)
    print("PASS: two top coefficients and 138 matrix entries, by both methods.")

if __name__ == "__main__":
    verify()
