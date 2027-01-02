"""Exact comparison on the fixed 10-vertex record of LECC_ROOT_TRIALS.md."""
from itertools import combinations, product

LISTS = {
    'pu': '012', 'pv': '013', 'pw': '123',
    'uz': '013', 'vx': '013', 'wy': '123', 'vb': '012', 'wb': '123',
    'xy': '012', 'xa': '013', 'ya': '023', 'az': '012', 'zt': '123', 'tb': '123'
}
OUTER = tuple(e for e in LISTS if 'p' not in e)
GAMMA = {'uz': '0', 'vx': '3', 'wy': '3', 'vb': '0', 'wb': '1'}
FREE = tuple(e for e in OUTER if e not in GAMMA)
ROOT = ('pu', 'pv', 'pw')
PLAIN = dict(zip(LISTS, '12321231321312', strict=True))
PAIRS = tuple(map(''.join, combinations('0123', 2)))


def proper(c):
    return all(c[e] != c[f] or set(e).isdisjoint(f) for e, f in combinations(c, 2))


def check_colour(c):
    return proper(c) and all(x in LISTS[e] for e, x in c.items())


def complete(c, edges, choices):
    for values in product(*(choices[e] for e in edges)):
        d = c | dict(zip(edges, values, strict=True))
        if check_colour(d):
            yield d


def can_use(tau, pair):
    # Arbitrary recolouring with these two colours on all outer edges carrying
    # one of them, followed by a completely new legal root assignment.
    keep = {e: x for e, x in tau.items() if x not in pair}
    choices = {e: tuple(set(LISTS[e]) & set(pair)) for e in OUTER if e not in keep}
    return any(next(complete(d, ROOT, LISTS), None) is not None
               for d in complete(keep, tuple(choices), choices))


def switch(tau, z, first):
    colour = tau | {'pv': '1', 'pw': '2'}
    assert check_colour(colour)
    comp = {first}
    while True:
        more = {e for e, x in colour.items() if x in (z, '3')
                and any(set(e) & set(h) for h in comp)}
        if more == comp:
            break
        comp = more
    bad = {e for e in comp if ('3' if colour[e] == z else z) not in LISTS[e]}
    if bad:
        assert 'xy' in bad and colour['xy'] == z
        assert not bad.intersection({'pv', 'vx'} if z == '1' else {'pw', 'wy'})
        return False
    d = colour | {e: ('3' if colour[e] == z else z) for e in comp} | {'pu': z}
    assert check_colour(d) and d.keys() == LISTS.keys()
    return True


def main():
    assert proper(PLAIN) and set(PLAIN.values()) == set('123')
    assert tuple(e for e in OUTER if set(e) & set('uvw')) == tuple(GAMMA)
    solution_sets = []
    print('outer', *FREE, ' | successful pairs')
    for tau in complete(GAMMA, FREE, LISTS):
        w = {p for p in PAIRS if can_use(tau, p)}
        print(''.join(tau[e] for e in FREE), *sorted(w))
        assert switch(tau, '1', 'pv') == ('13' in w)
        assert switch(tau, '2', 'pw') == ('23' in w)
        assert bool('13' in w) != bool('23' in w)
        solution_sets.append(w)
    assert len(solution_sets) == 5 and not set.intersection(*solution_sets)
    print("failure counts", {p: sum(p not in w for w in solution_sets) for p in PAIRS})


if __name__ == '__main__':
    main()
