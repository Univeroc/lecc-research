"""Exact checks for all 216 equality-list assignments on one 7-shore graph."""
from itertools import permutations, product

F = {"113", "121", "123", "212", "223", "311", "321", "322", "323"}
vertices = {f"v{i}" for i in range(1, 4)} | {f"w{i}" for i in range(1, 4)} | set("abcd")
edges = []


def add(u, v, colors, name):
    edges.append((u, v, set(map(int, colors)), name))


# Triangle and the three P-colored cut edges.
add("v1", "v2", "124", "v12")
add("v2", "v3", "124", "v23")
add("v3", "v1", "134", "v31")
for i in range(1, 4):
    add(f"v{i}", f"w{i}", "123", f"f{i}")

# The three near-perfect matching classes on the seven-vertex shore.
shore_edges = [
    ("w2", "a", "234", "m1a"), ("w3", "b", "134", "m1b"),
    ("c", "d", "123", "m1c"),
    ("w1", "c", "234", "m2a"), ("w3", "a", "124", "m2b"),
    ("b", "d", "123", "m2c"),
    ("w1", "b", "234", "m3a"), ("w2", "d", "134", "m3b"),
    ("a", "c", "123", "m3c"),
]
for u, v, colors, name in shore_edges:
    add(u, v, colors, name)

assert len(vertices) == 10 and len(edges) == 15
assert all(sum(v in (u, w) for u, w, _, _ in edges) == 3 for v in vertices)

# Check the claimed ordinary 3-edge-coloring of the full graph.
shore_classes = [shore_edges[0:3], shore_edges[3:6], shore_edges[6:9]]
triangle_opposites = [("v2", "v3"), ("v3", "v1"), ("v1", "v2")]
for i, (shore_class, opposite) in enumerate(zip(shore_classes, triangle_opposites), 1):
    match = {(f"v{i}", f"w{i}")} | {frozenset(e[:2]) for e in shore_class}
    match.add(frozenset(opposite))
    covered = set().union(*(set(x) for x in match))
    assert len(match) == 5 and covered == vertices
    assert all(sum(v in e for e in match) == 1 for v in vertices)

adjacent = [set() for _ in edges]
for i, (u, v, _, _) in enumerate(edges):
    for j, (x, y, _, _) in enumerate(edges[:i]):
        if {u, v} & {x, y}:
            adjacent[i].add(j)
            adjacent[j].add(i)
order = sorted(range(len(edges)), key=lambda i: (len(edges[i][2]), -len(adjacent[i])))
assignment = {}
boundary_states = set()
coloring_count = 0


def enumerate_colorings(k=0):
    global coloring_count
    if k == len(order):
        coloring_count += 1
        boundary_states.add("".join(str(assignment[i]) for i in (3, 4, 5)))
        return
    i = order[k]
    used = {assignment[j] for j in adjacent[i] if j in assignment}
    for color in edges[i][2] - used:
        assignment[i] = color
        enumerate_colorings(k + 1)
    assignment.pop(i, None)


enumerate_colorings()
escapes = boundary_states - F
print("vertices:", len(vertices), "edges:", len(edges))
print("proper full list colorings:", coloring_count)


def shore_states():
    """Compute the actual shore relation R_W, without coloring the triangle."""
    shore_ids = list(range(6, 15))
    shore_used = {v: set() for v in ("w1", "w2", "w3", "a", "b", "c", "d")}
    states = set()

    def rec(k):
        if k == len(shore_ids):
            available = [set((1, 2, 3)) - shore_used[f"w{i}"] for i in range(1, 4)]
            for a in available[0]:
                for b in available[1]:
                    for c in available[2]:
                        states.add(f"{a}{b}{c}")
            return
        i = shore_ids[k]
        u, v, colors, _ = edges[i]
        for color in colors - shore_used[u] - shore_used[v]:
            shore_used[u].add(color)
            shore_used[v].add(color)
            rec(k + 1)
            shore_used[u].remove(color)
            shore_used[v].remove(color)

    rec(0)
    return states


shore_relation = shore_states()


def triangle_relation():
    """Enumerate A1 states from the three actual triangle lists."""
    states = set()
    for c12 in edges[0][2]:
        for c23 in edges[1][2]:
            for c31 in edges[2][2]:
                if c12 == c23 or c23 == c31 or c31 == c12:
                    continue
                choices = (
                    set((1, 2, 3)) - {c12, c31},
                    set((1, 2, 3)) - {c12, c23},
                    set((1, 2, 3)) - {c23, c31},
                )
                for f1, f2, f3 in product(*choices):
                    states.add(f"{f1}{f2}{f3}")
    return states


triangle_states = triangle_relation()
assert triangle_states == {"".join(x) for x in product("123", repeat=3)} - F
print("actual R_W state count:", len(shore_relation))
print("actual R_W subset F:", shore_relation <= F)
print("actual R_W escape states:", sorted(shore_relation - F))
print("actual R_A1 state count:", len(triangle_states))
print("R_W intersect R_A1:", sorted(shore_relation & triangle_states))
print("R_W intersect R_A1 count:", len(shore_relation & triangle_states))
print("full graph boundary states agree:", boundary_states == shore_relation & triangle_states)

# B=6 equality patterns on each shore matching. The two required missing
# P-colors must occur on distinct edges and the third edge has list 123.
matching_edge_indices = [(6, 7, 8), (9, 10, 11), (12, 13, 14)]
required_missing = [(1, 2, None), (1, 3, None), (1, 2, None)]
all_assignments = [list(permutations(pattern)) for pattern in required_missing]
bad_assignments = []
assignment_count = 0
for assignment_patterns in product(*all_assignments):
    assignment_count += 1
    for edge_index, missing in zip(
        (i for group in matching_edge_indices for i in group),
        (m for group in assignment_patterns for m in group),
    ):
        u, v, _, name = edges[edge_index]
        edges[edge_index] = (u, v, {1, 2, 3, 4} - ({missing} if missing is not None else set()), name)
    order = sorted(range(len(edges)), key=lambda i: (len(edges[i][2]), -len(adjacent[i])))
    assignment = {}
    relation = shore_states()
    if relation <= F:
        bad_assignments.append((assignment_patterns, sorted(relation)))
print("equality list assignments checked:", assignment_count)
print("assignments with R_W subset F:", len(bad_assignments))
if bad_assignments:
    print("first bad assignment:", bad_assignments[0])
