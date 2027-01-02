"""Generate bridge endpoint tuples for each rank 2 and 3 kernel. Python-SAT 1.9.dev27."""

import json
from pathlib import Path
from itertools import product, permutations, combinations

C = range(3)


def norm(w):
    a = list(dict.fromkeys(w))
    return tuple(a.index(c) for c in w)


def schemes(t):
    if not t:
        yield ()
        return
    a, *r = t
    for u in schemes(r):
        yield ((a,),) + u
    for i, b in enumerate(r):
        for u in schemes(r[:i] + r[i + 1 :]):
            yield ((a, b),) + u


def closed(n):
    pats = sorted({norm(w) for w in product(C, repeat=n)})
    lab = {p: i for i, p in enumerate(pats)}
    rules = []
    for p in pats:
        rr = []
        for a, b in combinations(C, 2):
            R = set()
            for s in schemes([i for i, c in enumerate(p) if c in (a, b)]):
                s1 = 0
                for y in product([0, 1], repeat=len(s)):
                    w = list(p)
                    for bit, t in zip(y, s):
                        if bit:
                            for i in t:
                                w[i] = a + b - w[i]
                    s1 |= 1 << lab[norm(w)]
                R.add(s1)
            rr.append(R)
        rules.append(rr)
    return pats, rules


from pysat.solvers import Solver
from pysat.formula import IDPool

import time, functools

T0 = time.time()


@functools.lru_cache(None)
def classes(n):
    return closed(n)


def gen_kernels(r):
    def gen(n, k):
        if n == 0:
            yield []
        for d in range(k, n + 1):
            for s in gen(n - d, d):
                yield [d] + s

    def rec(deg, i, edges):
        if i == len(deg):
            yield tuple(edges)
            return

        def cut(j, a):
            if j == len(deg):
                if not a:
                    yield from rec(deg, i + 1, edges)
                return
            step = 2 if j == i else 1
            for d in range(min(a, deg[j]) // step + 1):
                deg[i] -= d
                deg[j] -= d
                edges.extend([(i, j)] * d)
                yield from cut(j + 1, a - step * d)
                if d:
                    del edges[-d:]
                deg[i] += d
                deg[j] += d

        yield from cut(i, deg[i])

    for seq in gen(2 * r - 2, 1):
        deg = [x + 2 for x in seq]
        seen = set()
        for e in rec(deg[:], 0, []):
            R = {0}
            for _ in deg:
                for x, y in e:
                    if x in R or y in R:
                        R.update([x, y])
            if len(R) != len(deg):
                continue
            perms = [
                p
                for p in permutations(range(len(deg)))
                if all(deg[i] == deg[j] for i, j in enumerate(p))
            ]

            def apply(p):
                return tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in e))

            sig = min(map(apply, perms))
            if sig not in seen:
                seen.add(sig)
                yield deg, sig


def check(deg, edges, mixed):
    cover = []
    v = IDPool()
    slv = Solver(name="cadical195")
    add = slv.add_clause

    def atom(*args):
        return v.id(args)

    def one(a, atleast=True):
        if atleast:
            add(list(a))
        for x, y in combinations(a, 2):
            add([-x, -y])

    YES = atom("T")
    add([YES])
    slot = [[] for _ in deg]
    dom = []
    tips = []
    idx = {}
    owner = []
    for z, (x, y) in enumerate(edges):
        u = []
        for i in [x, y]:
            j = len(dom)
            u.append(j)
            owner.append(i)
            slot[i].append(j)
            dom.append(idx.setdefault((i, j if i in mixed else -1), len(idx)))
        tips.append(tuple(u))
    # Canonical trivalent contact, homogeneous or 3 distinct omissions out of 4.
    counts = [4 if i in mixed else 3 for i in range(len(deg))]

    def local(p, a):
        i = owner[p]
        if i not in mixed:
            return a
        k = slot[i].index(p) + 1
        return a + (a >= k)

    def ep(i, a, j, b):
        if i == j:
            return YES if a == b else -YES
        return atom("eq", *sorted(((i, a), (j, b))))

    def equal(p, x, q, y):
        return ep(owner[p], local(p, x), owner[q], local(q, y))

    for i, j in combinations(range(len(deg)), 2):
        for a in range(counts[i]):
            one([ep(i, a, j, b) for b in range(counts[j])], False)
        for b in range(counts[j]):
            one([ep(i, a, j, b) for a in range(counts[i])], False)
    for i, j, k in combinations(range(len(deg)), 3):
        for x, y, z in product(range(counts[i]), range(counts[j]), range(counts[k])):
            a, b, c = ep(i, x, j, y), ep(j, y, k, z), ep(i, x, k, z)
            add([-a, -b, c])
            add([-b, -c, a])
            add([-a, -c, b])
    # Homogeneous nodes can be aligned from root to child.
    visited = set(mixed) or {0}
    while len(visited) < len(deg):
        for p, q in tips:
            if owner[q] in visited:
                p, q = q, p
            if owner[p] in visited and owner[q] not in visited:
                for a, b in permutations(C, 2):
                    add([-equal(p, a, q, b)])
                visited.add(owner[q])
                break

    def row(p, x):
        return atom("r", p, x)

    for p in range(len(dom)):
        one([row(p, x) for x in C])
    # first appearance numbering of ordinary colours
    add([row(0, 0)])
    for p in range(len(dom)):
        add([-row(p, 2)] + [row(j, 1) for j in range(p)])
    loc = []
    for i, d in enumerate(deg):
        S = slot[i]
        opts = []
        if d == 3:
            for p, q in combinations(S, 2):
                for x in C:
                    add([-row(p, x), -row(q, x)])
            for w in product(C, repeat=3):
                req = tuple(
                    {-equal(S[p], w[p], S[q], w[q]) for p, q in combinations(C, 2)}
                    - {YES}
                )
                if -YES not in req:
                    opts.append((w, req))
        else:
            ps, rs = classes(d)
            allowed = [atom("node", i, z) for z in range(len(ps))]
            for z, conditions in enumerate(rs):
                for k, R in enumerate(conditions):
                    a = []
                    for bit in R:
                        if bit == 1 << z:
                            a = [YES]
                            break
                        u = atom("proof", i, z, k, bit)
                        a.append(u)
                        for j in range(len(ps)):
                            if j != z and bit >> j & 1:
                                add([-u, allowed[j]])
                    add([-allowed[z]] + a)
            for w in product(C, repeat=d):
                u = allowed[ps.index(norm(w))]
                add([u] + [-row(p, x) for p, x in zip(S, w)])
                opts.append((w, (u,)))
        loc.append(opts)
    link = []
    for j, (p, q) in enumerate(tips):
        D = {(a, b): atom("link", j, a, b) for a, b in product(C, repeat=2)}
        link.append(D)
        e = atom("same", j)
        for a, b in product(C, repeat=2):
            add([-row(p, a), -row(q, b), e if a == b else -e])
        F, R, M, U, V = [atom("mode", j, k) for k in range(5)]
        add([-e, F, R, M])
        add([e, U, V])
        for t in [F, R, M]:
            add([-t, e])
        for t in [U, V]:
            add([-t, -e])
        one([F, R, M, U, V])
        for (a, b), u in D.items():
            add([-U, equal(p, a, q, b), u])
            for z in C:
                if z != b:
                    add([-F, -u, equal(p, a, q, z) * -1])
                if z != a:
                    add([-R, -u, equal(p, z, q, b) * -1])
            add([-F, u] + [equal(p, a, q, z) for z in C if z != b])
            add([-R, u] + [equal(p, z, q, b) for z in C if z != a])
        for row_ in [True, False]:
            for a in C:
                f = lambda x, y: D[x, y] if row_ else D[y, x]
                add([f(a, x) for x in C])
                for x in C:
                    add([e] + [f(a, y) for y in C if y != x])
                for b in C:
                    if b > a:
                        for x in C:
                            add([f(c, y) for c in [a, b] for y in C if y != x])
        for x, y in combinations(D.values(), 2):
            add([-V, x, y])
        for t in [0, 1]:
            sel = [atom("wild", j, t, z) for z in C]
            add([-M] + sel)
            for (a, b), u in D.items():
                add([-M, -sel[(a, b)[t]], u])
        pm = [atom("pm", j, z) for z in range(6)]
        add([-M] + pm)
        for z, perm in enumerate(permutations(C)):
            for a, b in enumerate(perm):
                add([-M, -pm[z], D[a, b]])

    def solve():
        opt = [[o for o in O if all(x in model for x in o[1])] for O in loc]
        val = {}
        hits = []

        def dfs(r, req):
            if not r:
                terms = tuple(link[j][val[p], val[q]] for j, (p, q) in enumerate(tips))
                w = "".join(str(val[i]) for i in range(len(dom)))
                cover.append(w)
                hits.append(req + terms)
                return len(hits) >= 15
            t = min(
                r,
                key=lambda i: (
                    len(opt[i]) / (1 + 3 * sum(1 for p in slot[i] if p ^ 1 in val))
                ),
            )
            for w, B in opt[t]:
                val.update(zip(slot[t], w))
                if all(
                    link[p // 2][val[p & ~1], val[p | 1]] in model
                    for p in slot[t]
                    if p ^ 1 in val
                ):
                    if dfs(r - {t}, req + B):
                        return True
                for p in slot[t]:
                    del val[p]

        dfs(set(range(len(deg))), ())
        return hits

    t0 = time.time()
    cnt = 0
    while True:
        if not slv.solve():
            print("OK", deg, edges, mixed, cnt, round(time.time() - t0, 2), flush=True)
            slv.delete()
            return cover
        model = set(slv.get_model())
        hit = solve()
        if not hit:
            print("BAD", deg, edges, mixed, cnt, round(time.time() - t0, 2), flush=True)
            print("dom", dom, "slot", slot)
            print(
                [
                    v.obj(x)
                    for x in sorted(model)
                    if x > 0 and v.obj(x)[0] in ("node", "eq", "mode", "r")
                ]
            )
            print([[a for a, u in D.items() if u in model] for D in link], flush=True)
            slv.delete()
            raise RuntimeError("candidate survived")
        for a in hit:
            add([-x for x in a])
        cnt += 1


def cases(r):
    for d, e in gen_kernels(r):
        perms = [
            p
            for p in permutations(range(len(d)))
            if tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in e)) == e
        ]
        for n in range(d.count(3) + 1):
            for M in combinations(range(d.count(3)), n):
                if M == min(tuple(sorted(p[i] for i in M)) for p in perms):
                    yield d, e, M


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    base = here / "tuples"
    base.mkdir(exist_ok=True)
    for r in (2, 3):
        for i, (d, e, m) in enumerate(cases(r)):
            path = base / f"r{r}_{i:02}.json"
            W = check(d, e, m)
            assert len(set(W)) == len(W)
            path.write_text(
                json.dumps(
                    dict(degrees=d, edges=e, mixed=m, words=W), separators=(",", ":")
                ),
                encoding="ascii",
            )
    print("elapsed", time.time() - T0)
