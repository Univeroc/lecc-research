"""Finite checks for the scalable construction in LECC_ORDER_WINDOW.md."""
from itertools import permutations, product
from collections import defaultdict

GROUPS = [(0, 1, 2), (4, 5, 6), (3, 7, 8), (9, 10, 11)]
COL = {1, 2, 3, 4}


def local():
    # 0 = first colour, 1 and 2 = shared, 3 = available only on spokes.
    # A mask records all cycle wires whose two ends receive 0.
    masks = defaultdict(list)
    for word in product(range(3), repeat=12):
        if all(word[i-1] != word[i] for i in range(12)):
            masks[tuple(i for i, c in enumerate(word) if not c)].append(word)
    assert len(masks) == 322
    stars = list(permutations((1, 2, 3)))
    both = [0, 0]
    succeeds = [0, 0]
    for mask, words in masks.items():
        for j, group in enumerate(GROUPS[:2]):
            def ok(w, v):
                return all(c not in (w[i-1], w[i]) for c, i in zip(v, group))
            p_first = all(any(ok(w, v) for v in stars) for w in words)
            q_first = all(any(ok(w, v) for w in words) for v in stars)
            assert not q_first
            x, y, z = group
            exception = ((x-1) % 12 in mask and z in mask)
            assert p_first == exception, (mask, group, p_first, exception)
            succeeds[j] += p_first
            both[j] += not (p_first or q_first)
        assert not all((x-1) % 12 in mask and z in mask for x, _, z in GROUPS[:2])
    print("cycle words, masks, P-first passes, both orders fail per triple:",
          sum(map(len, masks.values())), len(masks), succeeds, both)


def base(n):
    # 4n cycles. Row r is indexed from 0. A spoke at i has row i+1 mod 3.
    labels = [a for a in range(1, 5) for _ in range(n)]
    links = []
    for j, (a, b) in enumerate(zip(labels, labels[1:])):
        available = COL - {a, b}
        if links:
            available.discard(links[-1][1])
        links.append((j % 2, min(available)))
    edges = []
    for j, a in enumerate(labels):
        q = COL - {a}
        s = {}
        if j:
            r, c = links[j-1]
            s[r] = c
        if j < len(links):
            r, c = links[j]
            s[r] = c
        for r in range(3):
            if r not in s:
                s[r] = min(q - set(s.values()))
        p = dict(s)
        p[0] = a
        for i in range(12):
            r = i % 3
            edges.append(((j, i), (j, (i+1) % 12), r, p[r], frozenset(p.values())))
        for g, group in enumerate(GROUPS):
            for i in group:
                r = (i+1) % 3
                dest = (j, 12+g)
                if g == 2 and j and r == links[j-1][0]:
                    dest = (j-1, 15)
                if g == 3 and j < len(links) and r == links[j][0]:
                    dest = (j+1, 14)
                edges.append(((j, i), dest, r, s[r], frozenset(q)))
    graph = defaultdict(set)
    used = defaultdict(list)
    assert len(edges) == 96*n
    for u, v, r, c, table in edges:
        assert u != v and v not in graph[u] and c in table and len(table) == 3
        for x, y in [(u, v), (v, u)]:
            graph[x].add(y)
            used[x].append((r, c, table))
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        v = stack.pop()
        for w in graph[v] - seen:
            seen.add(w)
            stack.append(w)
    assert len(graph) == len(seen) == 64*n
    for v in graph:
        assert len(graph[v]) == 3
        assert all(len({e[i] for e in used[v]}) == 3 for i in (0, 1))
        if v[1] < 12:
            assert len({e[2] for e in used[v]}) == 2
    print("n, vertices, edges, mixed vertices:", n, len(graph), len(edges),
          sum(len({e[2] for e in s}) > 1 for s in used.values()))


if __name__ == "__main__":
    local()
    for n in (1, 2, 3, 8, 23):
        base(n)
