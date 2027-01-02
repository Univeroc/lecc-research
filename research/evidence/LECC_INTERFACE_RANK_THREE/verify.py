"""Check the finite covers independently of generate.py. Python 3.10+, standard library.
Use with CaDiCaL and lrat-check on PATH. Defaults to transient proof files.
"""

import argparse, itertools as it, json, subprocess, tempfile, hashlib, functools
from pathlib import Path

R = range(3)
P = list(it.permutations(R))
Q = list(it.product(R, repeat=2))


def need(b, msg):
    if not b:
        raise ValueError(msg)


# Independent enumeration: nondecreasing edge multisets, including loops.
def inventory(rank):
    expected = set()
    for n in range(1, 2 * rank - 1):
        V = range(n)
        for e in it.combinations_with_replacement(
            it.combinations_with_replacement(V, 2), n + rank - 1
        ):
            d = tuple(sum(t.count(i) for t in e) for i in V)
            if min(d) < 3 or sorted(d) != list(d):
                continue
            visited = {0}
            for _ in V:
                for edge in e:
                    if not visited.isdisjoint(edge):
                        visited.update(edge)
            if len(visited) != n:
                continue
            autos = []
            for p in it.permutations(V):
                if any(d[i] != d[p[i]] for i in V):
                    continue
                f = tuple(sorted(tuple(sorted([p[a], p[b]])) for a, b in e))
                if f < e:
                    break
                if f == e:
                    autos.append(p)
            else:
                tri = [i for i in V if d[i] == 3]
                for flags in it.product([0, 1], repeat=len(tri)):
                    M = tuple(i for i, f in zip(tri, flags) if f)
                    M = min(tuple(sorted(p[i] for i in M)) for p in autos)
                    expected.add((d, e, M))
    return expected


def orbit(w):
    return min(tuple(p[t] for t in w) for p in P)


def exchanges(w, a, b):
    # Pair arbitrary two singleton paths until at most one singleton is left.
    # Only simultaneous flips of both are then used. The family can only shrink.
    U = tuple(i for i, c in enumerate(w) if c in {a, b})
    if len(U) % 2:
        U += (-1,)
    matchings = set()
    for order in it.permutations(U):
        matchings.add(
            tuple(sorted(tuple(sorted(z)) for z in zip(order[::2], order[1::2])))
        )
    options = set()
    for m in matchings:
        imgs = {w}
        for pair in m:
            imgs |= {
                tuple(a + b - x if i in pair else x for i, x in enumerate(t))
                for t in imgs
            }
        options.add(tuple(sorted({orbit(t) for t in imgs} - {w})))
    return sorted(options)


@functools.lru_cache(None)
def signatures(d):
    return {
        w: [exchanges(w, a, b) for a, b in it.combinations(R, 2)]
        for w in sorted(set(map(orbit, it.product(R, repeat=d))))
    }


class CNF:
    def __init__(self):
        self.s = {}
        self.rows = []

    def name(self, *key):
        if key not in self.s:
            self.s[key] = len(self.s) + 1
        return self.s[key]

    def add(self, *xs):
        z = list(dict.fromkeys(xs))
        if any(-x in z for x in z):
            return
        self.rows.append(z)

    def encode(self):
        body = "".join(" ".join(map(str, c)) + " 0\n" for c in self.rows)
        return ("p cnf %d %d\n" % (len(self.s), len(self.rows)) + body).encode("ascii")


def compile_case(h, words):
    d, edges, mix = h
    V = range(len(d))
    E = range(len(edges))
    ports = list(it.chain.from_iterable(edges))
    ix = [[k for k, v in enumerate(ports) if v == i] for i in V]
    sizes = [4 if i in mix else 3 for i in V]

    def palette(k):
        v = ports[k]
        return [
            (v, i) for i in range(sizes[v]) if v not in mix or i != 1 + ix[v].index(k)
        ]

    S = list(map(palette, range(len(ports))))
    c = CNF()
    var = c.name
    cl = c.add
    T = var("true")
    cl(T)

    def eq(a, b):
        if a[0] == b[0]:
            return T if a == b else -T
        return var("eq", *sorted([a, b]))

    # Equalities of colour names form an equivalence relation. Local names differ.
    names = [(i, j) for i in V for j in range(sizes[i])]
    for x, y, z in it.combinations(names, 3):
        a, b, f = eq(x, y), eq(y, z), eq(z, x)
        cl(-a, -b, f)
        cl(-a, -f, b)
        cl(-b, -f, a)
    # Number each free three-colour palette from its first visited neighbour.
    seen = set(mix) or {0}
    while len(seen) != len(d):
        j = next(j for j, (a, b) in enumerate(edges) if (a in seen) != (b in seen))
        u, v = edges[j]
        seen.update((u, v))
        for a, b in it.permutations(R, 2):
            cl(-eq(S[2 * j][a], S[2 * j + 1][b]))

    # For nodes of degree >=4 allow arbitrary unions of orbits subject to exchanges.
    def live(i, w):
        return var("live", i, orbit(w))

    for i in V:
        if d[i] < 4:
            continue
        for w, rows in signatures(d[i]).items():
            for k, opts in enumerate(rows):
                if () in opts:
                    continue
                yes = []
                for j, targets in enumerate(opts):
                    u = var("flips", i, w, k, j)
                    yes.append(u)
                    for q in targets:
                        cl(-u, live(i, q))
                cl(-live(i, w), *yes)

    # Enumerate all possible boundary words of the ordinary witness.
    # Keep only the per-path equality bits and patterns on high-degree nodes.
    def same(j):
        return var("same", j)

    choices = [P if t == 3 else list(it.product(R, repeat=t)) for t in d]
    ordinary = set()
    for w in it.product(*choices):
        col = [None] * len(ports)
        for i, t in enumerate(w):
            for u, x in zip(ix[i], t):
                col[u] = x
        bits = tuple(col[2 * j] == col[2 * j + 1] for j in E)
        high = tuple((i, orbit(t)) for i, t in enumerate(w) if d[i] >= 4)
        ordinary.add((bits, high))
    witness = []
    for k, (bits, high) in enumerate(sorted(ordinary)):
        z = var("witness", k)
        witness.append(z)
        for j, b in enumerate(bits):
            cl(-z, same(j) if b else -same(j))
        for i, t in high:
            cl(-z, live(i, t))
    cl(*witness)

    # The abstract relations need only be subsets of actual path relations.
    def edge(j, a, b):
        return var("allowed", j, a, b)

    for j in E:
        L, H = S[2 * j : 2 * j + 2]
        F, B, M, U, X = [var("mode", j, t) for t in range(5)]
        cl(-same(j), F, B, M)
        cl(same(j), U, X)
        # F and B transmit true shared colours. U admits every unequal pair.
        for a, b in Q:
            q = edge(j, a, b)
            cl(-F, q, *(eq(L[a], H[y]) for y in R if y != b))
            cl(-B, q, *(eq(L[x], H[b]) for x in R if x != a))
            cl(-U, q, eq(L[a], H[b]))
        # X omits at most one ordered pair.
        for (a, b), (x, y) in it.combinations(Q, 2):
            cl(-X, edge(j, a, b), edge(j, x, y))
        # M has a full row, a full column and a transversal.
        for axis in (0, 1):
            flags = [var("full", j, axis, t) for t in R]
            cl(-M, *flags)
            for a, b in Q:
                cl(-flags[(a, b)[axis]], edge(j, a, b))
        flags = [var("match", j, p) for p in P]
        cl(-M, *flags)
        for z, p in zip(flags, P):
            for i, t in enumerate(p):
                cl(-z, edge(j, i, t))
    # A purported bad template must reject EACH word of this finite subset.
    # Impossible or missing candidate words only weaken the test.
    for w in words:
        w = tuple(map(int, w))
        need(len(w) == len(ports) and set(w) <= set(R), "bad word")
        fail = [-edge(j, w[2 * j], w[2 * j + 1]) for j in E]
        for i in V:
            if d[i] > 3:
                fail.append(-live(i, tuple(w[k] for k in ix[i])))
            else:
                chosen = [S[k][w[k]] for k in ix[i]]
                fail.extend(eq(x, y) for x, y in it.combinations(chosen, 2))
        cl(*fail)
    return c


def run(args):
    here = Path(__file__).resolve().parent
    allcases = {}
    total = 0
    for r in (2, 3):
        actual = {}
        for p in sorted((here / "tuples").glob(f"r{r}_*.json")):
            x = json.loads(p.read_text(encoding="ascii"))
            h = (tuple(x["degrees"]), tuple(map(tuple, x["edges"])), tuple(x["mixed"]))
            need(h not in actual, "duplicate template")
            actual[h] = p.stem
            allcases[p.stem] = (h, x["words"])
        need(set(actual) == inventory(r), "incomplete inventory")
        print(
            "rank",
            r,
            "graphs",
            len({h[1] for h in actual}),
            "templates",
            len(actual),
            flush=True,
        )
    for name, (h, W) in allcases.items():
        if args.only and name not in args.only:
            continue
        c = compile_case(h, W)
        data = c.encode()
        root = Path(args.output)
        root.mkdir(exist_ok=True, parents=True)
        cnf = root / (name + ".cnf")
        proof = root / (name + ".lrat")
        cnf.write_bytes(data)
        status = "CNF"
        if not args.cnf_only:
            if args.existing:
                base = Path(args.existing)
                proof = base / (name + ".lrat")
                need((base / (name + ".cnf")).read_bytes() == data, "CNF mismatch")
            else:
                s = subprocess.run(
                    [args.solver, "--lrat", "--no-binary", "-q", str(cnf), str(proof)],
                    capture_output=True,
                )
                need(
                    s.returncode == 20 and b"s UNSATISFIABLE" in s.stdout,
                    (name, s.returncode, s.stdout[-300:], s.stderr[-200:]),
                )
            v = subprocess.run(
                [args.checker, str(cnf), str(proof)], capture_output=True
            )
            need(
                v.returncode == 0 and b"c VERIFIED" in [line.strip() for line in v.stdout.splitlines()],
                (name, v.returncode, v.stdout[-300:], v.stderr[-200:]),
            )
            status = "VERIFIED " + str(proof.stat().st_size)
            if not args.keep and not args.existing:
                proof.unlink()
        print(
            name,
            len(W),
            len(c.s),
            len(c.rows),
            hashlib.sha256(data).hexdigest(),
            status,
            flush=True,
        )
        if not args.keep and not args.cnf_only:
            cnf.unlink()
        total += 1
    need(
        total == (len(set(args.only)) if args.only else len(allcases)),
        "incomplete check",
    )
    print("finished", total, flush=True)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--only", nargs="+")
    a.add_argument(
        "--existing", help="check supplied CNF/LRAT folder without running a solver"
    )
    a.add_argument("--solver", default="cadical")
    a.add_argument("--checker", default="lrat-check")
    a.add_argument("--keep", action="store_true")
    a.add_argument("--cnf-only", action="store_true")
    a.add_argument("--output", help="new, empty directory for proof files")
    args = a.parse_args()
    need(not (args.existing and args.cnf_only), "incompatible options")
    if args.output:
        root = Path(args.output)
        need(not root.exists() or not any(root.iterdir()), "use an empty directory")
        run(args)
    else:
        need(not args.cnf_only and not args.keep, "set --output to keep files")
        with tempfile.TemporaryDirectory() as d:
            args.output = d
            run(args)
