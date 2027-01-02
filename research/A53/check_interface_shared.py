"""Checks for LECC_INTERFACE_SHARED.md. Python >=3.10, standard library."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

P = frozenset({1, 2})
F = frozenset({1, 2, 3})
W = frozenset({1, 2, 6})


def robust(edges, choices, cycle):
    """edges is a word [(base, channel)]. Return a bad assignment or None.
    The channels here are independent, with repeats read consistently.
    An endpoint pair is for ONE fixed assignment, never unioned across choices.
    This small test implementation copies a history for convenience.
    """
    last = {lab: j for j, (_, lab) in enumerate(edges)}
    states = {((), frozenset()): {}}
    for j, (base, lab) in enumerate(edges):
        nxt = {}
        for (open_tuple, rel), hist in states.items():
            active = dict(open_tuple)
            for t in ([active[lab]] if lab in active else choices[lab]):
                avail = base - {t}
                if not j:
                    newrel = frozenset((c, c) for c in avail)
                else:
                    newrel = frozenset((a, c) for a, b in rel for c in avail if c != b)
                left = dict(active)
                if last[lab] > j:
                    left[lab] = t
                else:
                    left.pop(lab, None)
                key = (tuple(sorted(left.items())), newrel)
                if key not in nxt:
                    nxt[key] = {**hist, lab: t}
        states = nxt
    for (left, rel), hist in states.items():
        assert not left
        if not any(not cycle or a != b for a, b in rel):
            return hist
    return None


def fill_cycle(lists):
    """Independent constructive path DP with explicit pointers."""
    for first in sorted(lists[0]):
        layers = [{first: None}]
        for avail in lists[1:]:
            layer = {}
            for c in sorted(avail):
                for prev in layers[-1]:
                    if c != prev:
                        layer[c] = prev
                        break
            layers.append(layer)
        for end in layers[-1]:
            if end == first:
                continue
            word = [end]
            for layer in reversed(layers[1:]):
                word.append(layer[word[-1]])
            return word[::-1]
    return None


def brute(edges, fixed, cycle):
    return any(all(x != y for x, y in zip(w, w[1:]))
               and (not cycle or w[0] != w[-1])
               for w in product(*(s - {fixed[l]} for s, l in edges)))


def compare_dp():
    rng = Random(104)
    pool = [frozenset(c) for n in (1, 2, 3) for c in combinations(range(1, 5), n)]
    for i in range(300):
        n = rng.randint(3, 8)
        lab = [rng.randrange(4) for _ in range(n)]
        keys = sorted(set(lab))
        options = {x: frozenset(rng.sample(range(1, 5), 3)) for x in keys}
        edges = [(rng.choice(pool), x) for x in lab]
        cycle = bool(i % 2)
        bad = robust(edges, options, cycle)
        if bad is not None:
            assert not brute(edges, bad, cycle)
        expected = all(brute(edges, dict(zip(keys, vals)), cycle)
                       for vals in product(*(options[x] for x in keys)))
        assert expected == (bad is None)
    print("transfer vs direct products: 300 path/cycle samples passed")


def adj(G):
    a = defaultdict(list)
    for e, (u, v, _, _) in G.items():
        assert u != v
        a[u].append(e)
        a[v].append(e)
    return a


def check(G, z=None):
    if z is None:
        z = {e: r for e, (_, _, _, r) in G.items()}
        assert set(z.values()) <= F
    else:
        assert z.keys() == G.keys()
        assert all(z[e] in G[e][2] for e in G)
    assert all(len(es) == len({z[e] for e in es}) == 3 for es in adj(G).values())


def stats(G):
    check(G)
    A = adj(G)
    assert len({frozenset(v[:2]) for v in G.values()}) == len(G)
    def parts(same):
        left, count = set(G), 0
        while left:
            todo = [left.pop()]
            count += 1
            while todo:
                e = todo.pop()
                for v in G[e][:2]:
                    for f in A[v]:
                        if f in left and (not same or G[e][2] == G[f][2]):
                            left.remove(f)
                            todo.append(f)
        return count
    b, cc = parts(True), parts(False)
    J = sum(len({G[e][2] for e in es}) - 1 for es in A.values())
    return len(A), len(G), J, b, cc, J-b+cc


def data(i, mode):
    d, q, p = (1 + (i+j) % 3 for j in range(3))
    if mode == "cut":
        T = frozenset({1, 2, 3, 4} - {d})
        return d, q, p, T, F, frozenset({p, 4, d}), F, p
    T = frozenset({1, 2, 3+i%3})
    return d, q, p, T, T, T, W, 6


def build(n, r, mode):
    assert n >= 3 and n%3 == 0 and (mode == "cut" or n%2 == 1)
    G, H = {}, {}
    for h in range(2*r):
        for i in range(n):
            d, q, p, T, L, R, V, pin = data(i, mode)
            u, v = ("u", h, i), ("u", h, (i+1)%n)
            a, b = ("a", h, i), ("b", h, i)
            x, y = ("z", h, i), ("z", h, (i+1)%n)
            H["t", h, i] = u, v, T, q
            G["l", h, i] = u, a, T, q
            G["m", h, i] = a, b, T, p
            G["r", h, i] = b, v, T, q
            G["f", h, i] = x, a, L, d
            G["g", h, i] = b, y, R, d
            if h%2 == 0:
                G["v", h, i] = H["v", h, i] = u, ("u", h+1, i), V, p
            else:
                G["c", h, i] = x, ("z", (h+1)%(2*r), i), V, q
    a, b = (10, 6) if mode == "cut" else (8, 4)
    assert stats(G) == (8*n*r, 12*n*r, a*n*r, b*n*r, 1, 4*n*r+1)
    assert stats(H) == (2*n*r, 3*n*r, 4*n*r, 3*n*r, r, n*r+r)
    return G, H


def word(n, mode):
    edges, choices = [], {}
    for i in range(n):
        d, q, p, T, L, R, V, pin = data(i, mode)
        pin2 = data(i+1, mode)[7]
        A, B = L-{pin}, R-{pin2}
        if mode == "cut":
            assert A == {d, q} and B == {p, 4} and not A & B
        edges.extend([(A, i), (T, i), (B, i)])
        choices[i] = T
    return edges, choices

def all_small(H):
    A = adj(H)
    z = {}
    def visit():
        if len(z) == len(H):
            yield z.copy()
            return
        free = {}
        for e, (u, v, T, _) in H.items():
            if e not in z:
                free[e] = T - {z[f] for w in (u, v) for f in A[w] if f in z}
        e = min(free, key=lambda k: len(free[k]))
        for x in sorted(free[e]):
            z[e] = x
            yield from visit()
            del z[e]
    yield from visit()


def restore(G, H, z, n, r, mode):
    check(H, z)
    sol = {e: x for e, x in z.items() if e[0] == "v"}
    for h in range(1, 2*r, 2):
        for i in range(n):
            sol["c", h, i] = data(i, mode)[7]
    repairs = 0
    for h in range(2*r):
        t = [z["t", h, i] for i in range(n)]
        for i in range(n):
            sol["l", h, i] = sol["r", h, i] = t[i]
        if mode == "cut":
            for i in range(n):
                d, q, p, T, *_ = data(i, mode)
                right = p if t[i] != p else 4
                sol["f", h, i] = d
                sol["g", h, i] = right
                sol["m", h, i], = T-{t[i], right}
        else:
            lists = [data(i, mode)[3]-{t[i]} for i in range(n) for _ in range(3)]
            w = fill_cycle(lists)
            if w is None:
                assert all(a == P for a in lists)
                x = min(P-{z["v", h-h%2, 0]})
                sol["l", h, 0] = x
                w = [t[0]] + [3-x, x]*((3*n-1)//2)
                repairs += 1
            for j, x in enumerate(w):
                sol[("f", "m", "g")[j%3], h, j//3] = x
    check(G, sol)
    assert all(sol[e] == z[e] for e in H if e in G)
    return repairs


def run_examples():
    for mode in ("cut", "odd"):
        G, H = build(3, 1, mode)
        hist = defaultdict(int)
        for z in all_small(H):
            hist[restore(G, H, z, 3, 1, mode)] += 1
        print(mode, "all small solutions", sum(hist.values()), dict(sorted(hist.items())))
        for n, r in [(3, 2), (9, 3), (45, 7)]:
            G, H = build(n, r, mode)
            edges, choices = word(n, mode)
            bad = robust(edges, choices, True)
            if mode == "cut":
                assert bad is None
                z = {e: row for e, (_, _, _, row) in H.items()}
                assert restore(G, H, z, n, r, mode) == 0
            else:
                assert bad == {i: 3+i%3 for i in range(n)}
                z = {e: (6 if e[0] == "v" else bad[e[2]]) for e in H}
                assert restore(G, H, z, n, r, mode) == 2*r
                for i in range(n):
                    lists = [T-{bad[x]} if x != i else T for T,x in edges]
                    assert fill_cycle(lists) is not None
            print(mode, n, r, stats(G), "->", stats(H))



def separated(n, r):
    # Two independent endpoint cycles for each i, around 2r >= 4 copies.
    G, H = build(n, r, "odd")
    keep = lambda e: e[0] != "v"
    G, H = ({e: g[e] for e in g if keep(e)} for g in (G, H))
    bad, good = {}, {}
    for h in range(2*r):
        for i in range(n):
            d, q, p, T, *_ = data(i, "odd")
            left, right = ("L", h, i), ("R", h, i)
            H["t", h, i] = left, right, T, q
            for name, v, k in [("l", left, 0), ("r", right, 1)]:
                e = name, h, i
                ends = list(G[e])
                ends[k] = v
                G[e] = tuple(ends)
                link = "link"+name, h, i
                G[link] = H[link] = v, (v[0], (h+1)%(2*r), i), W, (d,p)[h%2]
                bad[link] = 1+h%2
                good[link] = (2,6)[h%2]
            bad["t", h, i] = 3+i%3
            good["t", h, i] = 1
    check(G)
    check(H, bad)
    check(H, good)
    verify = {e:z for e,z in good.items() if e[0] != "t"}
    for h in range(2*r):
        for i in range(n):
            for e in ("l","r"):
                a, b, T, _ = G[e,h,i]
                v = a if e == "l" else b
                used = {bad["link"+e,hh,i] for hh in (h,(h-1)%(2*r))}
                assert T-used == {bad["t",h,i]}
                verify[e,h,i] = 1
            if h%2:
                verify["c",h,i] = 6
        es = [(k,h,i) for i in range(n) for k in ("f","m","g")]
        assert fill_cycle([G[e][2]-{bad["t",h,e[2]]} for e in es]) is None
        w = fill_cycle([G[e][2]-{1} for e in es])
        assert w
        verify.update(zip(es,w))
    check(G,verify)
    tight = {e:v for e,v in bad.items() if e[0] != "t"}
    for h in range(2*r):
        if h%2 == 0:
            tight["linkl",h,0] = 6
        for i in range(n):
            tight["l",h,i] = 1 if i==0 else bad["t",h,i]
            tight["r",h,i] = bad["t",h,i]
            if h%2:
                tight["c",h,i] = 6
        es = [(k,h,i) for i in range(n) for k in ("f","m","g")]
        tight.update(zip(es, [3]+[2,1]*((3*n-1)//2)))
    check(G,tight)
    assert sum(tight[e]!=bad[e] for e in set(G)&set(H)) == r
    for start in (bad,good):
        out = dict(start)
        for h in range(2*r):
            for k in ("linkl","linkr"):
                out[k,h,0] = (2,6)[h%2]
            out["t",h,0] = 1
        check(H,out)
        copy = {e:v for e,v in out.items() if e[0] != "t"}
        for h in range(2*r):
            for i in range(n):
                copy["l",h,i] = copy["r",h,i] = out["t",h,i]
                if h%2:
                    copy["c",h,i] = 6
            es = [(k,h,i) for i in range(n) for k in ("f","m","g")]
            w = fill_cycle([G[e][2]-{out["t",h,e[2]]} for e in es])
            assert w
            copy.update(zip(es,w))
        check(G,copy)
        assert sum(copy[e]!=start[e] for e in set(G)&set(H)) <= 4*r
    print("tight cost",r,"and two-cycle reset verified")
    print("separated", n, r, "blocked even with free centre; alternative verified", stats(G), stats(H))


def binary_check():
    # Project forbidden pairs onto the input switches. +r means choose option 1.
    rng = Random(99)
    def eliminate(clauses, m):
        for j in range(1,m+1):
            a = [c-{j} for c in clauses if j in c]
            b = [c-{-j} for c in clauses if -j in c]
            clauses = {c for c in clauses if j not in c and -j not in c}
            for x, y in product(a,b):
                z = x | y
                if not any(-u in z for u in z):
                    assert len(z) <= 2
                    clauses.add(z)
        return clauses
    trials = 0
    for case in range(180):
        s = 2 + case%3
        m = 2*s
        options = [tuple(rng.sample(range(1,6),2)) for _ in range(m)]
        T = [tuple(rng.sample(range(1,6),3)) for _ in range(s)]
        v = list(range(m))
        rng.shuffle(v)
        centers = [v[j:j+3] for j in range(0,m,3)]
        cls = set()
        def lit(j,b):
            return j+1 if not b else -(j+1)
        def sw(i,k):
            return m+3*i+k+1
        for j in range(m):
            for b,c in enumerate(options[j]):
                for k,t in enumerate(T[j//2]):
                    if t == c:
                        cls.add(frozenset((-sw(j//2,k),lit(j,b))))
        for j,l in combinations(range(m),2):
            same = any(j in g and l in g for g in centers)
            for a,b in product(range(2),repeat=2):
                x,y = options[j][a],options[l][b]
                if (same and x==y) or (j//2==l//2 and x!=y and {x,y}<=set(T[j//2])):
                    cls.add(frozenset((lit(j,a),lit(l,b))))
        proj = eliminate(cls,m)
        assert all(all(x < -m for x in c) for c in proj)
        assignments = [w for w in product(*options) if all(len({w[j] for j in g})==len(g) for g in centers)]
        for ks in product(range(3),repeat=s):
            ts = [T[i][k] for i,k in enumerate(ks)]
            opened = {-sw(i,k) for i,k in enumerate(ks)}
            sat = not any(c<=opened for c in proj)
            real = any(all(t!=w[2*i] and t!=w[2*i+1] and
                           set(T[i])-{t,w[2*i],w[2*i+1]} for i,t in enumerate(ts)) for w in assignments)
            assert sat == real
            trials += 1
    print("2-CNF projection vs direct assignments: 180 systems,", trials, "inputs passed")


if __name__ == "__main__":
    binary_check()
    separated(3,2)
    separated(9,3)
    compare_dp()
    run_examples()
    print("PASS")
