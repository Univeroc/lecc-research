"""Verify the two-triangle obstruction. Standard Python 3.11, assertions on."""
from itertools import combinations, product
from sys import argv

P = "xyz"
R = (1, 2, 3)
E = {e: e[0] ^ e[1] for e in combinations(range(4), 2)}


def edge(a, b):
    return tuple(sorted((a, b)))


def child(t, s):
    return 4 + 3*t + s-1


def expand(t):
    adj = [e for e in E if t in e]
    assert len(adj) == 3
    for e in adj:
        s = E.pop(e)
        E[edge(sum(e)-t, child(t, s))] = s
    for s, z in combinations(R, 2):
        E[edge(child(t, s), child(t, z))] = s ^ z


bare = "--bare" in argv
small = not bare and "--large" not in argv
bound = 7 if bare else (4 if small else 6)
for t in range(bound):
    expand(t)
groups = [
    (10, 13, 2, None), (4, 5, 1, "x"), (6, 15, 1, "y"),
    (11, 12, 2, "z"), (7, 9, 3, "x"), (8, 14, 3, "y")
] if small else [
    (7, 8, 1, "x"), (9, 12, 1, "y"), (10, 11, 2, "x"),
    (13, 14, 2, "y"), (15, 24, 2, "z"), (16, 18, 3, "x"),
    (17, 23, 3, "y"), (20, 21, 3, "z")
] if bare else [
    (7, 9, 1, "x"), (10, 12, 1, "y"),
    (16, 17, 2, "x"), (6, 19, 2, "y"), (18, 21, 2, "z"),
    (8, 14, 3, "x"), (13, 15, 3, "y"), (11, 20, 3, "z")
]
ra, rb = (19, 22) if bare else ((10, 13) if small else (8, 9))
untouched = (ra, rb) if bare else ()
assert sorted(t for s in groups for t in s[:2]) == [
    t for t in range(bound, 4+3*bound) if t not in untouched]
assert E[ra, rb] == 1
root = (ra, rb) if bare else edge(child(ra, 1), child(rb, 1))
mid = dict(E)
for t in range(bound, 4+3*bound):
    if t not in untouched:
        expand(t)
palette = {e: P for e in E}
palette[root] = "xy"
witness = {e: "x" for e in E}
labels = {}

for a, b, k, c in groups:
    j = mid[a, b]
    assert j != k
    i = j ^ k
    center = edge(child(a, j), child(b, j))
    assert E[center] == j
    if c is None:
        assert center == root
        for frozen in [(2, "x"), (2, "y"), (3, "z")]:
            labels[frozen] = center
        sides = [(a, "x", "z"), (b, "y", "z")]
    else:
        labels[k, c] = center
        sides = [(t, c, d) for t, d in zip((a, b), P.replace(c, ""))]
    for t, h, d in sides:
        v, u, w = (child(t, s) for s in (j, i, k))
        vu, vw, uw = edge(v, u), edge(v, w), edge(u, w)
        assert (E[vu], E[vw], E[uw]) == (k, i, j)
        palette[vu] = P.replace(h, "a")
        palette[vw] = P.replace(d, "a")
        witness[uw] = "y"
        witness[vu], witness[vw] = ("a", "z") if h == "z" else ("z", "a")

assert set(labels) == {(k, c) for k in R for c in P if (k, c) != (1, "z")}
assert sum("a" in L for L in palette.values()) == 4*len(groups)
vertices = sorted({v for e in E for v in e})
assert len(vertices) == 6*len(groups)+len(untouched) and 2*len(E) == 3*len(vertices)
assert E[root] == 1
if bare:
    assert all("a" not in palette[e] for e in E if not set(root).isdisjoint(e))
for v in vertices:
    assert sorted(E[e] for e in E if v in e) == [1, 2, 3]
    if not bare:
        assert len({witness[e] for e in E if v in e}) == 3
if not bare:
    assert all(witness[e] in palette[e] for e in E)
print("n",len(vertices),"m",len(E),"B",4*len(groups),"root", root)


def count_extensions(k, c):
    # Local projection on two triangles plus their four boundary edges.
    # Ignore any extra restrictions at far endpoints of the four edges.
    v, z = labels[k, c]
    tri = {s for t in (v, z) for s in range(4 + 3*((t-4)//3), 7 + 3*((t-4)//3))}
    domain = {}
    for e, row in E.items():
        if tri.isdisjoint(e):
            continue
        L = palette[e]
        if "a" in L:
            domain[e] = L
        elif row == k:
            domain[e] = c if c in L else ""
        else:
            domain[e] = L.replace(c, "")
    assert len(domain) == 11
    if bare:
        assert root not in domain
    incident = [[r for r, e in enumerate(domain) if t in e] for t in tri]
    return sum(all(len({seq[r] for r in indexes}) == 3 for indexes in incident)
               for seq in product(*domain.values()))


for (k, c), e in labels.items():
    n = count_extensions(k, c)
    print("frozen", k, c, "center", e, "local extensions", n)
    assert n == 0


# First word: rows after swapping 1/2, in lexicographic order of unmarked
# edges (root included). Second word: final colours on all edges after a 1/3
# swap, 1->x, 2->y, 3->z, and arbitrary proper completion of the marked edges.
words = (
    "322331133123212232213222123123",
    "xzyayxzyxaxzaxzzxayzzyxayzyazxayyzzzayyxayxazyxxzyazax"
) if small else (
    "2313131233113331233123323323321312113112213",
    "yzxzxxazzyxzaxyxzaxzxyzayzzaxxyzyaxazyxzayyzxazayxzzaxyyzaxyzayzxaxyayxxzya"
) if bare else (
    "2213211321123212312112232123233233213213",
    "zayyxzzyxaxzayxxzayzxayxxyzaxyyzxzazyayzayxxayxzyayxzayyxazxazyzxxyzaxya"
)
U = sorted(e for e in E if "a" not in palette[e])
start = {e: E[e] for e in U}
after = dict(zip(U, map(int, words[0]), strict=True))
final = dict(zip(sorted(E), words[1], strict=True))
last = {e: P.index(final[e])+1 for e in U}


def check_step(source, target, i, j):
    pool = {e for e in U if source[e] in (i, j)}
    swapped = []
    assert all(source[e] == target[e] for e in U if e not in pool)
    while pool:
        first = min(pool)
        component = {first}
        active = list(first)
        while active:
            v = active.pop()
            for e in [f for f in pool if v in f]:
                pool.remove(e)
                component.add(e)
                active.append(sum(e)-v)
        flip = target[first] != source[first]
        assert all(target[e] == (i+j-source[e] if flip else source[e])
                   for e in component)
        if flip:
            swapped.append((first, len(component)))
    for v in vertices:
        incident = [target[e] for e in U if v in e]
        assert len(incident) == len(set(incident))
    print("swap", i, j, "(first edge, size)", swapped)


check_step(start, after, 1, 2)
check_step(after, last, 1, 3)
assert all(final[e] in palette[e] for e in E)
for v in vertices:
    assert len({final[e] for e in E if v in e}) == 3
print("two rounds OK, root", root, final[root])

# When deleting the root before all swaps, there are one-round escapes
# in the two smaller graphs. No changes on U would freeze all three rows.
if not bare:
    frozen, word = (
        "z", "xazzyxyazzxxyaxayzxxayzzyyxayxa-zyyyxzzaxzxazyxxyzaxya"
    ) if small else (
        "x", "zaxxyzzyxayzay-xzxyazazxxyyyzxazayxzyayzayxxzyazyayzzyxxzyazazxyyyzxazya"
    )
    esc = dict(zip(sorted(E), word, strict=True))
    assert esc.pop(root) == "-"
    assert all(esc[e] in palette[e] for e in esc)
    for v in vertices:
        F = [esc[e] for e in esc if v in e]
        assert len(set(F)) == len(F)
    ends = [{esc[e] for e in esc if v in e} for v in root]
    assert "x" not in (ends[0] & ends[1]) or "y" not in (ends[0] | ends[1])
    assert all((E[e] == 1) == (esc[e] == frozen) for e in U if e != root)
    print("delete first: one round OK, root-end sets", ["".join(sorted(F)) for F in ends])
