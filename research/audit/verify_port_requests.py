"""Small exact checks for uniform cubic components with pendant requests."""
from fractions import Fraction as Q
from itertools import product


def cycle(req):
    n = len(req)
    outputs = {}
    for edges in product(range(3), repeat=n):
        if any(edges[i] == edges[i-1] for i in range(n)):
            continue
        missing = tuple(3 - edges[i] - edges[i-1] for i in range(n))
        flags = sum(1 << i for i, c in enumerate(missing) if req[i] & (1 << c))
        outputs[flags] = (edges, missing)
    faces = [x for x in range(1 << n) if any(x & y == x for y in outputs)]
    facets = [x for x in faces if all(x == y or (x & y) != x for y in outputs)]
    return outputs, faces, facets


def rank(vectors):
    basis = {}
    for vec in vectors:
        x = {i: Q(z) for i, z in vec.items() if z}
        while x:
            i = min(x)
            if i not in basis:
                basis[i] = {j: a / x[i] for j, a in x.items()}
                break
            c = x[i]
            for j, a in basis[i].items():
                x[j] = x.get(j, Q(0)) - a * c
                if not x[j]:
                    del x[j]
    return len(basis)


def boundary(x):
    return {x ^ b: (-1) ** i for i, b in enumerate(
        1 << j for j in range(x.bit_length()) if (x >> j) & 1)}


def test():
    req = (1, 1, 2, 4)
    out, faces, facets = cycle(req)
    print("C4", facets, out[12], out[7])
    assert 12 in faces and 7 in faces and 13 not in faces and 14 not in faces
    req = (1, 6, 3, 4, 3, 6)
    out, faces, facets = cycle(req)
    print("C6", facets)
    assert facets == [23, 27, 30, 39, 45, 46, 51, 53, 54, 58, 60]
    layers = [[x for x in faces if x.bit_count() == s] for s in range(7)]
    ranks = [rank(map(boundary, layer)) for layer in layers]
    betti = [len(layer) - r - d for layer, r, d in zip(layers, ranks, ranks[1:])]
    print("face counts", list(map(len, layers)), "boundary ranks", ranks,
          "reduced Betti numbers starting at -1", betti)
    assert ranks == [0, 1, 5, 10, 9, 0, 0] and betti == [0, 0, 0, 1, 2, 0]
    assert sum(a.bit_count() for a in req) == 10
    # Inclusion-maximal successful sets still satisfy the counting bound.
    for f in facets:
        assert 3 * f.bit_count() >= sum(a.bit_count() for a in req)


if __name__ == "__main__":
    test()
