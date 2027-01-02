"""Phase checks for the four seven-cycles. Python 3, standard library."""
from itertools import combinations, product
from check_two_colour_paired import Q, J, compress, read_back, solve_groups, witness

E, m, fixed = witness()
links = set(range(16, 28)) | {40, 41}
regular = [tuple(range(28+3*i, 31+3*i)) for i in range(4)]
extra = [tuple(range(4*i, 4*i+4)) for i in range(4)]
# True side of X,Y,Z versus false side. The indices here are graph edge IDs.
sides = [({28, 29}, {31, 32}), ({30, 33}, {36, 39}), ({34, 35}, {37, 38})]


def conflict(i, j):
    return m[i] != m[j] and any(set(E[f]) & set(E[i]) and set(E[f]) & set(E[j])
                                 for f in links)


def independent(S):
    return not any(conflict(i, j) for i, j in combinations(S, 2))


def cost(D):
    """Return an optimal phase and the remaining uncovered ring indices."""
    assert independent(D)
    done = [i for i, r in enumerate(extra) if set(D).intersection(r)]
    assert len(done) == len(D)
    states = []
    for phase in product((0, 1), repeat=len(sides)):
        allowed = set().union(*(s[1-x] for s, x in zip(sides, phase)))
        miss, picks = [], []
        for i, row in enumerate(regular):
            if i in done:
                continue
            legal = [e for e in row if e in allowed and independent([*D, e])]
            if legal:
                picks.append(legal[0])
            else:
                miss.append(i)
        assert independent([*D, *picks])
        states.append((len(miss), phase, miss, picks))
    return min(states)


def direct(D):
    choices = [tuple(set(r) & set(D)) or regular[i] for i, r in enumerate(extra)]
    ans = []
    for t in product(*choices):
        group = [int(i in links or i in t) for i in range(len(E))]
        w = solve_groups(E, m, group)
        z = solve_groups(E, [4 if a == 3 else a for a in m], group)
        assert independent(t) == (w is not None and z is not None)
        if w is not None and z is not None:
            read_back(E, [Q - {a} for a in m], z)
            ans.append(t)
    return ans


def two_row(D):
    # Encode a ring by alternatives (component index, side) still available.
    masks = [((0, 1), (1, 1)), ((0, 0), (1, 1)), ((1, 0), (2, 1)), ((1, 0), (2, 0))]
    penalties = [[[0, 0], [0, 0]] for _ in range(2)]
    for i, row in enumerate(regular):
        if set(D).intersection(extra[i]):
            continue
        edge = i // 2
        for x, y in product((0, 1), repeat=2):
            possible = set().union(*(sides[j][1-z] for j, z in masks[i]
                                     if (x, y)[j-edge] == z))
            if not any(c in possible and independent((*D, c)) for c in row):
                penalties[edge][x][y] += 1
    dp = (0, 0)
    for mat in penalties:
        dp = tuple(min(dp[x]+mat[x][y] for x in (0, 1)) for y in (0, 1))
    return min(dp)


def connected(k):
    # Replace the internal spare link (24,25) by links (24_i,25_{i+1}).
    edges, miss, group = [], [], []
    for r in range(k):
        for i, (u,v) in enumerate(E):
            v_layer = (r+1) % k if i == 40 else r
            edges.append((28*r+u, 28*v_layer+v))
            miss.append(m[i])
            group.append(int(i in links or i in (0, 31, 36, 37)))
    z = solve_groups(edges, [4 if a == 3 else a for a in miss], group)
    _, stats = read_back(edges, [Q - {a} for a in miss], z)
    assert sum(w for _,_,w in stats) == 3*k


def main():
    assert {i for i in fixed if fixed[i]} == links - {40, 41}
    assert len({v for i in links for v in E[i]}) == 2*len(links) == 28
    for i in range(4):
        R = set(regular[i] + extra[i])
        assert all(m[e] in {3, 4} for e in R)
        assert all(sum(v in E[j] for j in R) == 2 for e in R for v in E[e])
    assert all(m[i] in {1, 2} for i in links)
    all_reg = set().union(*regular)
    forbidden = {tuple(sorted((a, b))) for left, right in sides for a in left for b in right}
    assert forbidden == {tuple(sorted(t)) for t in combinations(all_reg, 2) if conflict(*t)}
    assert not direct(()) and cost(())[0] == two_row(()) == 1
    print("empty D:", cost(()))
    counts, distances = [], []
    for i in range(16):
        d, phase, miss, picks = cost((i,))
        assert d == two_row((i,))
        alts = direct((i,))
        assert (d == 0) == bool(alts)
        counts.append(len(alts))
        distances.append(d)
    print("single release, distances:", distances)
    print("single release, exact grouping counts:", counts)
    assert [i for i, d in enumerate(distances) if d] == [4, 12]
    assert sum(counts) == 99
    D = (0,)
    d, phase, miss, picks = cost(D)
    group = [int(i in links or i in D or i in picks) for i in range(len(E))]
    L = [Q - {a} for a in m]
    z = solve_groups(E, [4 if a == 3 else a for a in m], group)
    old, stats = read_back(E, L, z)
    print("D=(0,):", (d, phase, miss, picks), "flips:", [t for t in stats if t[2]])
    print("J:", J(E, L), J(E, [compress(s) for s in L]))
    print("new and restored:", ''.join(map(str, z)), ''.join(map(str, old)))
    connected(2)
    print("two joined copies verified")
    print("OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
