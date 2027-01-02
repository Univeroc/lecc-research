"""Small instances for TRANSVERSAL.md. Python standard library only."""
from itertools import combinations


def check(edges, rows, residual, expected, retained, chosen):
    n = len(edges)
    assert len(rows) == len(residual) == n
    adjacent = {e: {f for f, xy in enumerate(edges)
                    if e != f and set(edges[e]).intersection(xy)}
                for e in range(n)}
    assert all(rows[e] != rows[f] for e in range(n) for f in adjacent[e])
    a = {e for e, palette in enumerate(residual) if len(palette) == 2}
    assert all(len(set(p)) == len(p) in (2, 3) for p in residual)
    assert chosen <= a and all(not adjacent[e] & chosen for e in chosen)

    def solve(remaining, assignment):
        if not remaining:
            return assignment
        allowed = {e: set(residual[e]) - {assignment[f] for f in adjacent[e]
                                          if f in assignment}
                   for e in remaining}
        e = min(remaining, key=lambda f: (len(allowed[f]),
                                         -len(adjacent[f] & remaining), f))
        for c in sorted(allowed[e]):
            result = solve(remaining - {e}, {**assignment, e: c})
            if result is not None:
                return result
        return None

    # Every edge subset is classified. A previously found obstruction
    # immediately certifies infeasibility of each of its supersets.
    minimal = []
    checked = 0
    for size in range(n + 1):
        for subset in combinations(range(n), size):
            checked += 1
            S = frozenset(subset)
            if any(K <= S for K in minimal):
                continue
            if solve(S, {}) is None:
                minimal.append(S)
    assert checked == 2**n
    assert set(minimal) == {frozenset(K) for K in expected}
    assert len(expected) == len(retained)
    W = set().union(*retained)
    for K, P in zip(expected, retained):
        assert P <= set(K) & a and P & chosen
        assert {rows[e] for e in P} == {0, 1, 2} and len(P) == 3
        for x, y in combinations(P, 2):
            # Find a two-row path between x,y avoiding all other W edges.
            todo, reached = [x], {x}
            while todo:
                u = todo.pop()
                for v in adjacent[u] - reached - (W - {x, y}):
                    if rows[v] in (rows[x], rows[y]):
                        todo.append(v)
                        reached.add(v)
            assert y in reached
    result = solve(set(range(n)) - chosen, {})
    assert result is not None
    solution = ''.join(result.get(e, 'a') for e in range(n))
    assert all(solution[e] != solution[f] for e in range(n) for f in adjacent[e])
    print(checked, [sorted(K & a) for K in expected], solution)


check([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4),
       (3, 5), (3, 6), (4, 7), (4, 8)],
      [0, 1, 2, 2, 1, 0, 1, 0, 2], ['12'] * 9,
      [{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {3, 5, 6}, {4, 7, 8}],
      [{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {3, 5, 6}, {4, 7, 8}],
      {1, 4, 5})
check([(0, 1), (0, 2), (4, 5), (3, 4), (0, 3), (3, 4),
       (5, 6), (7, 8), (9, 7), (5, 9), (9, 7)],
      [0, 1, 2, 0, 2, 1, 0, 1, 0, 1, 2],
      ['12', '12', '12', '13', '123', '123',
       '12', '12', '14', '124', '124'],
      [{0, 1, 2, 3, 4, 5}, {2, 6, 7, 8, 9, 10}],
      [{0, 1, 2}, {2, 6, 7}], {0, 6})
