"""Finite self-checks for PALETTES.md. Python 3, standard library only.

Rows are 0,...,k-1.  An input edge is (u,v,row,ban); -1 denotes z.
The weighted selection below uses the graph and the bans only.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random


def threshold(k):
    return min(2*k-3, ((k-2)**2+4*k+16)//16, (k*k+5*k+10)//20)


def adjacency(edges):
    at = defaultdict(set)
    ordinary = defaultdict(set)
    for i, (u, v, row, _) in enumerate(edges):
        assert u != v
        for vertex in (u, v):
            assert row not in ordinary[vertex]
            ordinary[vertex].add(row)
            at[vertex].add(i)
    return [(at[u] | at[v]) - {i} for i, (u, v, _, _) in enumerate(edges)]


def lines(edges, neighbors, k, reserve, W):
    """Trace two-row paths and cycles by edge identity, including digons."""
    for p in range(k):
        if p == reserve:
            continue
        pair = {i for i, (_, _, row, ban) in enumerate(edges)
                if row == p or (row == reserve and ban == -1)}
        at = defaultdict(list)
        for i in pair:
            for vertex in edges[i][:2]:
                at[vertex].append(i)
        for start in sorted(at, key=lambda v: len(at[v])):
            pos = start
            seq = []
            while True:
                avail = [i for i in at[pos] if i in pair]
                if not avail:
                    break
                i = min(avail)
                pair.remove(i)
                u, v = edges[i][:2]
                pos = v if pos == u else u
                if i in W:
                    assert edges[i][2] == p
                    seq.append(i)
            if seq:
                yield (pos == start), seq
        assert not pair


def pieces(seq, cyclic, weights):
    lengths = [weights[x] for x in seq]
    total = sum(lengths, F(0))
    count = total // 2
    if cyclic and total < 5:
        return []
    stride = total / count if cyclic else F(2)
    blocks = []
    for j in range(count):
        left = j*stride
        loc = F(0)
        block = {}
        for x, length in zip(seq, lengths):
            overlap = min(left+2, loc+length) - max(left, loc)
            if overlap > 0:
                block[x] = overlap
            loc += length
            if loc >= left+2:
                break
        assert sum(block.values()) == 2
        blocks.append(block)
    spent = defaultdict(F)
    for block in blocks:
        for x, amount in block.items():
            spent[x] += amount
    assert all(spent[x] <= weights[x] for x in seq)
    return blocks


def transversal(blocks, neighbors):
    if not blocks:
        return set()
    ordered = sorted(blocks, key=len)
    for x in sorted(ordered[0], key=lambda y: (len(neighbors[y]), y)):
        rest = [block - neighbors[x] - {x} for block in ordered[1:]]
        if all(rest):
            tail = transversal(rest, neighbors)
            if tail is not None:
                return tail | {x}
    return None


def weighted_selection(edges, k, reserve):
    neighbors = adjacency(edges)
    A = {i for i, (_, _, _, b) in enumerate(edges) if b != -1}
    fixed = {x for x in A if edges[x][2] == reserve}
    W = {x for x in A-fixed if not neighbors[x] & fixed}
    w = {x: F(1, 1+len(neighbors[x] & W)) for x in W}
    chains = list(lines(edges, neighbors, k, reserve, W))
    assert sorted(x for _, seq in chains for x in seq) == sorted(W)
    blocks = [set(block) for cyclic, seq in chains for block in pieces(seq, cyclic, w)]
    chosen = transversal(blocks, neighbors)
    assert chosen is not None and len(chosen) == len(blocks)
    M = fixed | chosen
    assert all(not (M & neighbors[x]) for x in M)
    for cyclic, seq in chains:
        # Maximal gaps suffice since every length is positive.
        if cyclic and (set(seq) & M):
            j = next(j for j, x in enumerate(seq) if x in M)
            seq = seq[j:]+seq[:j]
        current = F(0)
        for x in seq:
            current = F(0) if x in M else current+w[x]
            assert current < (5 if cyclic else 4)
    return M, len(blocks), sum(map(len, blocks))-len(set().union(*blocks))


def chain_test(k):
    """An even cycle with alternating bundles and links.

    Each run of k links bans all k names.  A T-colouring of an
    uninterrupted run would give all links there the same name.
    """
    edges, links = [], []
    n = 4*k+3
    for j in range(n):
        links.append(len(edges))
        edges.append((2*j, 2*j+1, 0, j % k))
        edges.extend((2*j+1, (2*j+2) % (2*n), i, -1) for i in range(1, k))
    M, _, _ = weighted_selection(edges, k, 1)
    assert all(M & {links[(j+t) % n] for t in range(k)} for j in range(n))
    # Fill each remaining path and both ends of every bundle.
    actual = {x: -1 for x in M}
    j = next(j for j, x in enumerate(links) if x in M)
    run = []
    for x in (links[j+1:]+links[:j+1]):
        if x in M:
            valid = set(range(k))-{edges[t][3] for t in run}
            assert valid
            actual.update({t:min(valid) for t in run})
            run = []
        else:
            run.append(x)
    for j, x in enumerate(links):
        valid = sorted(set(range(k))-{actual[x], actual[links[(j+1) % n]]})
        assert len(valid) >= k-1
        actual.update({x+t+1:valid[t] for t in range(k-1)})
    neighbors = adjacency(edges)
    assert all(actual[i] != edges[i][3] and
               all(actual[i] != actual[y] for y in neighbors[i]) for i in range(len(edges)))
    return n


def sharp_test(k):
    """Enumerate the two link colors, filling each uniform bundle by Hall."""
    palette = set(range(k)) | {-1}
    for outside_ban in range(k):
        feasible = []
        for left in range(k):
            for right in palette-{outside_ban}:
                if all(len(palette-{left, right, ban}) >= k-1 for ban in (0, 1)):
                    feasible.append((left, right))
        assert feasible and all(right != -1 for _, right in feasible)
    for a, b in [(0, 1), (1, 0)]:
        assert len(set(range(k))-{a, b}) >= k-2


def random_test():
    rng = Random(177)
    stats = [0, 0, 0]
    for k in (6, 13, 33, 47):
        for prob in (0.05, 0.12, 0.3):
            for reserved_prob in (0, 0.03, 0.1):
                for n in (48, 110, 180):
                    edges = []
                    for i in range(k):
                        vertices = list(range(n))
                        rng.shuffle(vertices)
                        a = reserved_prob if i == 0 else prob
                        edges.extend((u, v, i, rng.randrange(k) if rng.random() < a else -1)
                                     for u, v in zip(vertices[::2], vertices[1::2]))
                    _, blocks, shared = weighted_selection(edges, k, 0)
                    stats[0] += 1
                    stats[1] += blocks
                    stats[2] += shared
    return stats


if __name__ == '__main__':
    assert all(threshold(k) == 2*k-3 for k in range(33, 5001))
    assert threshold(32) < 61
    for k in range(3, 51):
        sharp_test(k)
    print('cutoffs', [(k, threshold(k)) for k in [13, 16, 20, 24, 28, 32, 33, 64]])
    print('sharp four-vertex examples checked for 3 <= k <= 50')
    print('cyclic windows checked', sum(chain_test(k) for k in [6, 12, 18, 33, 47]))
    print('seed 177: instances, blocks, extra copies', random_test())
