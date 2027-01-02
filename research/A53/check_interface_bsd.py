"""Construct minimum-lock choices for Hall-covered interfaces.

Python 3.11, NetworkX 3.6.1. Examples use the existing LECC_INTERFACE_RESELECT
graph builder and lift. No attempt to enumerate larger graphs.
"""
from collections import Counter
from itertools import permutations, product

import networkx as nx

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def choose(sizes, rows):
    """sizes[j] = number of options. rows[q] = (obs, bad).

    obs[j][s] is region j's entire observation on q in state s.
    Each entry of bad is a dict j -> forbidden observation. Observations
    are hashable. Only varying columns are listed. Rows and columns may
    use the same names. Hall deficiency is reported, never treated as UNSAT.
    """
    if not all(n > 0 for n in sizes.values()):
        raise ValueError("empty region")
    g = nx.Graph()
    left = [("Q", q) for q in rows]
    g.add_nodes_from(left)
    for q, (obs, bad) in rows.items():
        assert all(b.keys() == obs.keys() for b in bad)
        for j, col in obs.items():
            assert len(col) == sizes[j] and len(set(col)) >= 2
            assert len({b[j] for b in bad}) == len(bad)
            assert all(b[j] in col for b in bad)
            g.add_edge(("Q", q), ("R", j))
    matching = nx.bipartite.hopcroft_karp_matching(g, top_nodes=left)
    if any(v not in matching for v in left):
        raise ValueError("Hall deficiency")
    owner = {matching["Q", q][1]: q for q in rows}
    d = nx.DiGraph()
    d.add_nodes_from(sizes)
    for j, q in owner.items():
        d.add_edges_from((j, k) for k in rows[q][0] if k != j)
    domain = {j: range(n) for j, n in sizes.items()}

    def safe(j, a, k, b):
        obs, bad = rows[owner[j]]
        return all((obs[j][a], obs[k][b]) != (z[j], z[k]) for z in bad)

    def fails(q, x):
        obs, bad = rows[q]
        return {j: col[x[j]] for j, col in obs.items()} in bad

    def try_cycle(cycle):
        # Dynamic programming keeps one path per last state at fixed start.
        first = cycle[0]
        for a in domain[first]:
            paths = {a: {first: a}}
            for u, v in zip(cycle, cycle[1:]):
                paths = {b: path | {v: b} for b in domain[v]
                         for t, path in paths.items() if safe(u, t, v, b)}
            for t, path in paths.items():
                if safe(cycle[-1], t, first, a):
                    return path
        return None

    x = {j: 0 for j in sizes if j not in owner}
    forced = set()
    for component in nx.strongly_connected_components(d):
        if any(v not in component for j in component for v in d[j]):
            continue
        j = next(iter(component))
        if j not in owner:
            continue
        if len(component) == 1:
            q = owner[j]
            x[j] = min(domain[j], key=lambda a: fails(q, {j: a}))
            if fails(q, x):
                forced.add(q)
            continue
        # Exponential worst case. A single successful cycle suffices.
        for cycle in nx.simple_cycles(d.subgraph(component)):
            path = try_cycle(cycle)
            if path is not None:
                x.update(path)
                break
        else:
            forced.add(owner[j])
            x[j] = 0
    # Every remaining vertex reaches a chosen state.
    queue = list(x)
    for k in queue:
        for j in d.predecessors(k):
            if j not in x:
                x[j] = next(a for a in domain[j] if safe(j, a, k, x[k]))
                queue.append(j)
    assert x.keys() == sizes.keys()
    assert {q for q in rows if fails(q, x)} == forced
    return x, forced


def matrix_counts(a):
    """Leibniz expansion. Only used on the two 7 by 7 matrices."""
    n = len(a)
    det = per = 0
    for p in permutations(range(n)):
        t = 1
        for i, j in enumerate(p):
            t *= a[i][j]
        if t:
            inv = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
            det += (-1)**inv * t
            per += abs(t)
    return abs(det), per


def fano():
    import LECC_INTERFACE_RESELECT as old
    G, H, B, phi, words, lines = old.build(7, fano=True, centres=True)
    phases = old.PHASE[:2] + [([1, 2, 3, 2, 3], [2, 3, 1, 1, 1])]
    for ring, cols in phases:
        assert all(c in T for c, T in zip(ring, old.RING))
        assert all(c in T for c, T in zip(cols, old.VERT))
        assert all(len({ring[i-1], ring[i], cols[i]}) == 3 for i in range(5))
        assert all({ring[i-1], ring[i], cols[i]} == old.F for i in (1, 2, 3))
    assert [a[1][1:4] for a in phases] == [[3,3,3], [1,1,1], [3,1,1]]
    assert all(cols[0] == 2 for _, cols in phases)
    # Order each line by its seven-region indices. The matching used by
    # the original builder can change the slot order without affecting counts.
    slots = {q: {j: i for _, h, j, i in ids} for q, (ids, path) in words.items()
             if q[0] == "Q" and q[1] == 0}
    assert {frozenset(row) for row in slots.values()} == set(map(frozenset, lines))
    for j in range(7):
        assert sorted(row[j] for row in slots.values() if j in row) == [1, 2, 3]
    states = {}
    for mode in ("old", "one-extra", "replace"):
        # Region 0 gets one additional state or replaces 111 by 311.
        choices = {j: (0, 1) for j in range(7)}
        choices[0] = {"old": (0,1), "one-extra": (0,1,2), "replace": (0,2)}[mode]
        rows = {}
        for q, row in slots.items():
            obs = {j: tuple(phases[a][1][i] for a in choices[j])
                   for j, i in row.items()}
            bad = [{j: c for j in row} for c in (1, 3)
                   if all(c in col for col in obs.values())]
            rows[q] = ({j: col for j, col in obs.items() if len(set(col)) > 1},
                       [{j: c for j, c in b.items() if len(set(obs[j])) > 1}
                        for b in bad])
        x, forced = choose({j: len(c) for j, c in choices.items()}, rows)
        witness = [choices[j][x[j]] for j in range(7)]
        # Separate direct count on the actual slot colours, without signs or SCCs.
        counts = Counter(sum(len({phases[a[j]][1][i] for j, i in row.items()}) == 1
                             for row in slots.values()) for a in product(*choices.values()))
        print(mode, "one side Z", sorted(counts.items()), "witness", witness)
        assert min(counts) == len(forced) == int(mode == "old")
        assert counts[0] == (0 if mode == "old" else 5)
        assert sum(counts.values()) == (192 if mode == "one-extra" else 128)
        if mode == "one-extra":
            assert witness[0] == 2
        if mode == "replace":
            states = {(h, j): witness[j] for h in (0, 1) for j in range(7)}
    base = [[int(j in row) for j in range(7)] for row in slots.values()]
    # Retain the 311 state in region 0 and use its formal binary complement
    # only to verify the sign calculation. The lift uses real states only.
    twist = [[(-1 if j == 0 and row.get(j) in (2, 3) else 1) * int(j in row)
              for j in range(7)] for row in slots.values()]
    assert matrix_counts(base) == (24, 24)
    assert matrix_counts(twist) == (8, 24)
    print("(|det|,per)", matrix_counts(base), matrix_counts(twist))
    z = {e: phases[states[e[1], e[2]]][int(e[0] == "d")][e[-1]] for e in H}
    old.check(H, z)
    assert not old.blocked(H, B, z, words)
    y = old.lift(G, H, B, z, phi, words)
    for graph, colour in ((G, y), (H, z)):
        used = set()
        assert graph.keys() == colour.keys()
        for key, (u, v, L, row) in graph.items():
            c = colour[key]
            assert u != v and c in L and row in (1, 2, 3)
            for point in (u, v):
                for tag in (("list", point, c), ("row", point, row)):
                    assert tag not in used
                    used.add(tag)
    assert all(y[e] == z[e] for e in B)
    print("G,H (vertices,edges,J*)", old.stats(G)[:3], old.stats(H)[:3],
          "retained", len(B))


def small_cases():
    # Tiny interface systems, not LECC input graphs.
    pair = ({0: (0, 1), 1: (0, 1)}, [{0: a, 1: a} for a in (0, 1)])
    other = ({0: (0, 1), 1: (0, 1)}, [{0: a, 1: 1-a} for a in (0, 1)])
    one = ({2: (0, 1)}, [{2: 0}, {2: 1}])
    tail = ({1: (0, 1), 2: (0, 1), 3: (0, 1)}, [{1: 0, 2: 1, 3: 0}])
    assert len(choose({0:2,1:2}, {0:pair,1:pair})[1]) == 0
    assert len(choose(dict.fromkeys(range(4), 2), dict(enumerate((pair,other,one,tail))))[1]) == 2
    assert not choose(dict.fromkeys(range(4), 2), {1: pair, 2: tail})[1]
    try:
        choose({2: 2}, {0: one, 1: one})
    except ValueError as exc:
        assert str(exc) == "Hall deficiency"
    else:
        raise AssertionError("deficient instance")
    # Two incident observations of a region need not induce the same
    # partition. Each has three states and exactly two values. Vary both
    # partitions independently at both regions and both row polarities.
    cols = [(0, 0, 1), (0, 1, 0), (0, 1, 1)]
    tally = Counter()
    for a, b, c, d in product(cols, repeat=4):
        for s, t in product(range(2), repeat=2):
            rows = {0: ({0: a, 1: b}, [{0: i, 1: i ^ s} for i in (0, 1)]),
                    1: ({0: c, 1: d}, [{0: i, 1: i ^ t} for i in (0, 1)])}
            _, misses = choose({0: 3, 1: 3}, rows)
            v = min(int(a[i] ^ b[j] == s) + int(c[i] ^ d[j] == t)
                    for i, j in product(range(3), repeat=2))
            assert v == len(misses) == int(a == c and b == d and s != t)
            tally[v] += 1
    print("two-row checks", sorted(tally.items()))


if __name__ == "__main__":
    small_cases()
    fano()
    print("PASS")
