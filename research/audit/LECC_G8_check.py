"""G8. Run with Python 3.11+, no packages. No Lean installation needed.
By default check the paper-and-pencil proof and every interactive branch.
--source downloads four pinned Tanaka Lean files as plain text and checks their data.
--json PATH writes the branch data for the offline visualization.
"""
import argparse
import json
import re
from itertools import combinations, product, permutations
from pathlib import Path
from urllib.request import urlopen

COMMIT = "4e1f19395224249d74e876b935672eb8b06d6edd"
URL = ("https://raw.githubusercontent.com/truth-mines/"
       f"online-list-edge-colouring-counterexample/{COMMIT}/OnlineListEdgeColouring/")
E = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
     (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]
U = set(range(12))
ADJ = [(i, j) for i, j in combinations(range(12), 2) if set(E[i]) & set(E[j])]
N = [{j for j in U if (min(i, j), max(i, j)) in ADJ} for i in range(12)]


def bits(x):
    return {i for i in U if (x >> i) & 1}


def matching(m):
    return all(not (N[i] & m) for i in m)


MATCHINGS = [bits(x) for x in range(4096) if matching(bits(x))]


def maximal(s):
    return [m for m in MATCHINGS if m <= s and all(N[i] & m for i in s-m)]


def solve(lists):
    """Exact list solver including infeasible suffixes. Keys are the active edges."""
    assignment = {}

    def visit():
        if len(assignment) == len(lists):
            return assignment.copy()
        choices = {i: sorted(set(lists[i]) - {assignment[j] for j in N[i] & assignment.keys()})
                   for i in lists.keys() - assignment.keys()}
        i = min(choices, key=lambda j: (len(choices[j]), j))
        for a in choices[i]:
            assignment[i] = a
            ans = visit()
            if ans is not None:
                return ans
            del assignment[i]
        return None
    return visit()


def proper(lists, sol):
    return (sol is not None and sol.keys() == lists.keys()
            and all(sol[i] in lists[i] for i in sol)
            and all(sol[i] != sol[j] for i, j in ADJ if i in sol and j in sol))


# (closing obstruction, edge order). The first edge of each even cycle has one token.
CLOSE = {
    (1, 8): ('C8', [5, 2, 0, 6, 11, 10, 7, 4]),
    (2, 7): ('star', [8, 10, 11]),
    (2, 10): ('star', [1, 4, 7]),
    (0, 5, 7): ('star', [8, 10, 11]),
    (0, 5, 10): ('star', [1, 4, 7]),
    (0, 7, 8): ('C4', [5, 2, 1, 4]),
    (1, 5, 10): ('C5', [0, 2, 8, 11, 6]),
}
F = {0, 1, 2, 5, 7, 8, 10}


def leaf(moves, kind, order):
    past = {i: [] for i in U}
    live = U.copy()
    for c, (s, m) in enumerate(moves, 1):
        assert m in maximal(s) and s <= live
        for i in s:
            past[i].append(c)
        live -= m
    start = len(moves) + 1
    remaining = {i: list(range(start, start + 3 - len(past[i]))) for i in U}
    assert set(order) <= live
    if kind == 'star':
        assert set.intersection(*(set(E[i]) for i in order)) and len(order) == 3
    if kind.startswith('C'):
        assert len(order) == len(set(order)) == int(kind[1:])
        for j, i in enumerate(order):
            assert N[i] & set(order) == {order[j-1], order[(j+1) % len(order)]}
    if kind in ('C4', 'C8'):
        a, b, c = start, start+1, start+2
        assert [len(remaining[i]) for i in order] == [1] + [2]*(len(order)-1)
        # Both even cycles have the same first, second and last edges.
        # Use one common future Y on all ten edges, including those just painted.
        for i in U - moves[0][1] - moves[1][1] - {order[0], order[1], order[-1]}:
            remaining[i] = [b, c]
        remaining[order[-1]] = [a, c]
    assert all(len(past[i])+len(remaining[i]) == 3 for i in U)
    assert solve({i: remaining[i] for i in order}) is None
    complete = {i: past[i]+remaining[i] for i in U}
    # Hindsight need only change the final decision. Keep all earlier decisions.
    locked = {i: c for c, (_, m) in enumerate(moves[:-1], 1) for i in m}
    options = {}
    for m in maximal(moves[-1][0]):
        tail = solve({i: remaining[i] for i in U - locked.keys() - m})
        if tail is not None:
            options[tuple(sorted(m))] = locked | {i: len(moves) for i in m} | tail
    assert options
    sol = next(iter(options.values()))
    assert all(len(set(x)) == 3 for x in complete.values()) and proper(complete, sol)
    return dict(kind=kind, order=order, safe=list(options), moves=[[sorted(s), sorted(m)] for s, m in moves],
                lists=[complete[i] for i in range(12)], solution=[sol[i] for i in range(12)])


def cases():
    assert set(CLOSE) == {tuple(sorted(m)) for m in maximal(F)}
    eidx = {tuple(sorted(e)): i for i, e in enumerate(E)}
    allcases = {}
    for p in permutations(range(3)):
        v = [0, 1]+[2+i for i in p]+[5+i for i in p]
        edge = [eidx[tuple(sorted((v[a], v[b])))] for a, b in E]
        def rename(s):
            return {edge[i] for i in s}
        r1 = ({3, 4, 5}, rename({3}))
        s2 = rename({6, 9, 11})
        for pick in (6, 9):
            actions = [r1, (s2, rename({pick}))]
            tails = [((), ('spoke', [1, 2, 4, 5, 7, 8, 9, 10, 11]))] if pick == 6 else CLOSE.items()
            for m, (kind, order) in tails:
                moves = actions+([(rename(F), rename(m))] if m else [])
                key = tuple(tuple(sorted(a)) for _, a in moves)
                # Two choices of p give the same spoke branch. Its highlighted set is unordered.
                if key not in allcases:
                    allcases[key] = leaf(moves, kind, [edge[i] for i in order])
    out = list(allcases.values())
    assert len(out) == 45
    # For each fixed two-round history with the second edge in the triangle,
    # the two completions coincide on the first three colours, but the safe
    # maximal third replies (two per completion) are disjoint.
    for case in out:
        if len(case['moves']) == 2:
            continue
        family = [x for x in out if x['moves'][:2] == case['moves'][:2]]
        assert len({tuple(tuple(j for j in L if j <= 3) for L in x['lists']) for x in family}) == 1
        assert len({tuple(map(tuple, x['lists'])) for x in family}) == 2
        a, b = {tuple(x['safe']) for x in family}
        assert len(a) == len(b) == 2 and set(a).isdisjoint(b)
        for x in family:
            assert x['safe'] == next(y['safe'] for y in family if y['lists'] == x['lists'])
    print('Six triangle prefixes: two completions each, disjoint winning replies.')
    for case in out:
        for level, (s, _) in enumerate(case['moves']):
            siblings = [x['moves'][level] for x in out if x['moves'][:level] == case['moves'][:level]]
            assert all(t == s for t, _ in siblings)
            assert {tuple(m) for _, m in siblings} == {tuple(sorted(m)) for m in maximal(set(s))}
    assert proper({i: [1, 2, 3] for i in U}, solve({i: [1, 2, 3] for i in U}))
    print('Short proof: 45 maximal branches, 45 impossible suffixes, 45 static solutions.')
    return out


def coeff(I, target):
    """Forward sparse multiplication truncated coordinate by coordinate."""
    poly = {(0,)*12: 1}
    for i, j in ADJ:
        if i in I or j in I:
            continue
        out = {}
        for powers, c in poly.items():
            for v, sign in [(i, 1), (j, -1)]:
                if powers[v] < target[v]:
                    updated = powers[:v]+(powers[v]+1,)+powers[v+1:]
                    out[updated] = out.get(updated, 0)+sign*c
        poly = {t: c for t, c in out.items() if c}
    return poly.get(tuple(target), 0)


def check_source(source):
    defs = source('ChallengeDefs').split('def g8Edges :', 1)[1].split(']', 1)[0]
    assert E == [(int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', defs)]
    cert = {}
    for t, flag, x in re.findall(r'⟨\[([\d, ]+)\], (true|false), (\d+)⟩', source('ListerCertificate')):
        key = tuple(map(int, t.split(',')))
        assert len(key) == 12 and key not in cert and 0 < int(x) < 4096
        cert[key] = (flag == 'true', bits(int(x)))
    assert len(cert) == 271 and (3,)*12 in cert
    count = 0
    for t, (mark, s) in cert.items():
        assert s <= {i for i in U if t[i] > 0}
        if not mark:
            sub = tuple(c if i in s else 0 for i, c in enumerate(t))
            assert sub in cert and sum(sub) < sum(t)
            continue
        for m in maximal(s):
            count += 1
            if any(t[i] == 1 for i in s-m):
                continue
            sub = tuple(0 if i in m else c-int(i in s) for i, c in enumerate(t))
            assert sub in cert and sum(sub) < sum(t)
    print('Tanaka Lister:', sum(v[0] for v in cert.values()), 'marks,',
          sum(not v[0] for v in cert.values()), 'restrictions,', count, 'maximal replies.')
    orient = source('KernelOrientation')
    out = [bits(int(x)) for x in re.search(r'def g8Out.*?\[([\d, ]+)\]', orient)[1].split(',')]
    assert len(out) == 12 and all(out[i] <= N[i] and len(out[i]) <= 3 for i in U)
    assert all((i in out[j]) != (j in out[i]) for i, j in ADJ)
    for x in range(4096):
        s = bits(x)
        assert any(all(out[i] & m for i in s-m) for m in maximal(s))
    print('Orientation: kernels found afresh for all 4096 induced subsets.')
    assert coeff(set(), (2,)*12) == 0
    witnesses = []
    for im, ds, cap in re.findall(r'⟨(\d+), \[([\d, ]+)\], (\d+)⟩', source('Choosability')):
        I, ds, cap = bits(int(im)), tuple(map(int, ds.split(','))), bits(int(cap))
        assert len(ds) == 12 and I in MATCHINGS and max(ds) <= 2 and all(ds[i] == 0 for i in I)
        assert all(i in cap for i in U if ds[i] == 2 and N[i] & I)
        assert sum(ds) == sum(not (I & {i, j}) for i, j in ADJ) and coeff(I, ds)
        witnesses.append((I, cap))
    assert len(witnesses) == 64
    rest = [s for s in map(bits, range(1, 4096)) if not any(I <= s and not cap & s for I, cap in witnesses)]
    classes = [{i for i in U if v in E[i]} for v in range(8)] + [set(range(9, 12)), set(range(6, 12))]
    assert sorted(map(sorted, rest)) == sorted(map(sorted, classes))
    seen = []
    for a, b in product(range(4), repeat=2):
        mult = [a]*2+[3-a]*3+[a-b]*3+[3-2*a+b, b]
        if min(mult) < 0:
            continue
        lists = {i: [(j, k) for j, s in enumerate(classes) if i in s for k in range(mult[j])] for i in U}
        assert all(len(x) == 3 for x in lists.values()) and proper(lists, solve(lists))
        seen.append((a, b))
    assert len(seen) == 6
    print('Static: 64 coefficients, 4085 excluded supports, 10 residual supports, solutions for', seen)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled.")
    ap = argparse.ArgumentParser()
    ap.add_argument('--source', action='store_true')
    ap.add_argument('--json', type=Path)
    args = ap.parse_args()
    data = cases()
    if args.json:
        args.json.write_text(json.dumps(data, separators=(',', ':')), encoding='utf-8')
    if args.source:
        def source(name):
            with urlopen(URL+name+'.lean', timeout=30) as response:
                return response.read().decode('utf8')
        check_source(source)
