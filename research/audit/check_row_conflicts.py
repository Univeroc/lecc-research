"""Local, finite checks for LECC_ROW_CONFLICTS.md. Only standard Python."""

from itertools import product


def fits(lists):
    """Existence of distinct representatives, checked by subset DP."""
    used = {frozenset()}
    for choices in lists:
        used = {s | {c} for s in used for c in choices - s}
    return bool(used)


def star_check(k):
    base = set(range(1, k+1))
    palette = base | {k+1}
    missing = [k+1, *range(1, k+1), k+1]
    steps = [palette - {x} for x in missing]
    relation = {(x, x) for x in base}
    for p, q in zip(steps, steps[1:]):
        bundle = [p] * (k-2) + [q]
        singles = set()
        for x, y in product(p, q):
            assert fits([s - {x, y} for s in bundle])
            if all(len(s & {x, y}) <= 1 for s in bundle):
                singles.add((x, y))
        assert len(singles) == k
        relation = {(x, z) for x, y in relation for j, z in singles if y == j}
    assert relation == {(x, x-1 if x > 1 else k) for x in base}
    domain = {1, 2} | set(range(k+1, 2*k-1))
    assert len(domain) == k
    bad = {(x, y) for x, y in product(domain, base)
           if not fits([base - {x, y}] * (k-1))}
    assert bad == {(x, y) for x in (1, 2) for y in base if x != y}
    for x in domain:
        assert any((x, y) not in bad for y in base)
    for y in base:
        assert any((x, y) not in bad for x in domain)
    # The first k-1 patterns are charged to the left, the rest to the right.
    assert len(bad) == 2*(k-1)
    left = {(x, y) for x, y in bad if x == 1}
    right = bad - left
    assert len(left) == len(right) == k-1
    allowed_l = domain - {x for x, y in left}
    allowed_r = base - {y for x, y in right}
    assert allowed_l == domain - {1} and allowed_r == {2}
    assert not (set(product(allowed_l, allowed_r)) & bad)
    print(k, "permutation", [dict(relation)[x] for x in sorted(base)],
          "bad pairs", len(bad), "Hall capacity", 2*(k-1))


if __name__ == "__main__":
    for k in range(3, 10):
        star_check(k)
