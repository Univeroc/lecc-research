"""Python 3.11+. Run without -O. Edge identity is the integer index."""
from collections import Counter, defaultdict
from itertools import product, combinations

BLANK = "-"

def incident(edges, ids):
    adj = defaultdict(list)
    for i in ids:
        u, v = edges[i]
        assert u != v
        adj[u].append(i)
        adj[v].append(i)
    return adj

def chains(edges, ids):
    """Walk paths first, then cycles, including parallel digons."""
    adj = incident(edges, ids)
    assert all(len(a) <= 2 for a in adj.values())
    live = set(ids)
    for start in sorted(adj, key=lambda x: len(adj[x])):
        v, order = start, []
        while True:
            i = next((f for f in adj[v] if f in live), None)
            if i is None:
                break
            live.remove(i)
            order.append(i)
            u, w = edges[i]
            v = u if v == w else w
        if order:
            yield order, v == start
    assert not live

def ok(b, c):
    return b == BLANK or b != c

def walk(options, closed):
    # Nonnegative polynomial: keep first and most recent colour and degree.
    states = Counter((b, b, int(b == BLANK)) for b in options[0])
    for row in options[1:]:
        nxt = Counter()
        for (first, last, k), n in states.items():
            for b in row:
                if ok(last, b):
                    nxt[first, b, k + (b == BLANK)] += n
        states = nxt
    poly = Counter()
    for (a, b, k), n in states.items():
        if not closed or ok(a, b):
            poly[k] += n
    return poly

def multiply(p, q):
    out = Counter()
    for i, r in p.items():
        for j, s in q.items():
            out[i+j] += r*s
    return out

def score(E, L, pins):
    # Freeze one edge at each remaining degree-three vertex if needed.
    # This loop enumerates colours (including blank), not revised decisions.
    adj = incident(E, range(len(E)))
    if any(c not in L[i] for i, c in pins.items()):
        return Counter()
    free = set(range(len(E))) - pins.keys()
    cut = []
    for group in adj.values():
        assert len(group) <= 3
        if all(i in free for i in group) and len(group) == 3:
            free.remove(group[0])
            cut.append(group[0])
    parts = list(chains(E, free))
    out = Counter()
    for pick in product(*(L[i]+BLANK for i in cut)):
        chosen = dict(pins)
        chosen.update(zip(cut, pick))
        used = {v: [chosen[i] for i in group if chosen.get(i, BLANK) != BLANK]
                for v, group in adj.items()}
        if any(len(s) != len(set(s)) for s in used.values()):
            continue
        rows = {i: [c for c in L[i] + BLANK
                    if all(c not in used[v] for v in E[i])] for i in free}
        p = Counter({pick.count(BLANK): 1})
        for part, closed in parts:
            p = multiply(p, walk([rows[i] for i in part], closed))
        out.update(p)
    return out

def direct(E, L, pins, budget):
    # Independent backtracking with exactly 'budget' uncoloured edges.
    used = {v: set() for e in E for v in e}
    def visit(left, cost):
        if cost < 0 or cost > len(left):
            return 0
        if not left:
            return 1
        def choices(j):
            u, v = E[j]
            return [c for c in L[j] if (j not in pins or c == pins[j])
                    and c not in used[u] and c not in used[v]]
        i = min(left, key=lambda j: (j not in pins, len(choices(j))))
        u, v = E[i]
        rest = left - {i}
        s = visit(rest, cost-1) if cost and i not in pins else 0
        for c in choices(i):
            used[u].add(c)
            used[v].add(c)
            s += visit(rest, cost)
            used[u].remove(c)
            used[v].remove(c)
        return s
    return visit(set(range(len(E))), budget)

def proper(E, L, witness):
    assert len(E) == len(witness) == len(L)
    assert all(c in l for c, l in zip(witness, L))
    for group in incident(E, range(len(E))).values():
        assert len(set(witness[i] for i in group)) == len(group)

def fixed(E, names):
    return {E.index(f): "4" for f in names.split()}

def check(E, L, names, r, witness=None):
    pins = fixed(E, names)
    p = score(E, L, pins)
    assert min(p) == r
    for k in range(r+1):
        assert direct(E, L, pins, k) == p[k]
    if witness:
        proper(E, L, witness)
        assert all(witness[i] == b for i, b in pins.items())
    print(names, "R =", r, "full =", p[0], "minimum-layer count =", p[r])
    return p[0]

def outside(E, L, ports, i, j, extra, brute=False):
    # H=012345, W=uppercase letters. Nonactive ports fixed at 4.
    aw = {f[1] for f in ports if f not in (i, j)}
    for f in extra.split():
        assert "4" in L[E.index(f)] and aw.isdisjoint(f)
        aw.update(f)
    ids = [k for k, f in enumerate(E) if f.isalpha() and f not in extra.split()]
    F = set()
    for b, c in product("12", repeat=2):
        taken = {v: "4" for v in aw}
        taken[i[1]] = taken.get(i[1], "") + b
        taken[j[1]] = taken.get(j[1], "") + c
        row = {k: [a for a in L[k] if all(a not in taken.get(v, "") for v in E[k])]
               for k in ids}
        good = all(walk([row[k] for k in part], closed)[0]
                   for part, closed in chains(E, ids))
        if brute:
            allowed = any(all(len({trial[k] for k in group}) == len(group)
                              for group in incident(E, ids).values())
                          for vals in product(*(row[k] for k in ids))
                          for trial in [dict(zip(ids, vals))])
            assert good == allowed
        if good:
            F.add(b+c)
    return F

def interior(E, L, ports, i, j, extra):
    # Enumerate the actual inner boundary relation from scratch.
    ids = [k for k, f in enumerate(E) if f.isdigit()]
    ids.extend(E.index(f) for f in ports)
    graph = [tuple(E[k]) for k in ids]
    lists = [L[k] for k in ids]
    R = set()
    for b, c in product("12", repeat=2):
        pin = {ids.index(E.index(f)): "4" for f in extra.split()+ports if f not in (i,j)}
        pin[ids.index(E.index(i))] = b
        pin[ids.index(E.index(j))] = c
        if direct(graph, lists, pin, 0):
            R.add(b+c)
    return R

def nine(E, L, i, j, pins, S):
    # W costs for each pair, then charge blanks on i,j exactly once.
    raw, total = [], []
    for b,c in product("12-", repeat=2):
        ids = [k for k,f in enumerate(E) if f.isalpha() or
               (f[1].isalpha() and f[0].isdigit() and k in pins)]
        boundary = {k:pins[k] for k in ids if k in pins}
        for f,x in [(i,b),(j,c)]:
            if x != BLANK:
                ids.append(E.index(f))
                boundary[E.index(f)] = x
        out = score([E[k] for k in ids], [L[k] for k in ids],
                    {ids.index(k):x for k,x in boundary.items()})
        w = min(out, default=float("inf"))
        raw.append(w)
        gap = (b+c).count(BLANK)
        total.append(w + gap + int(not gap and b+c not in S))
    assert min(total) == min(score(E,L,pins))
    print(i,j,"outer cost",raw,"total",total)
    return total

def main():
    # One distant 3-list cannot ensure avoidance at a chosen contact.
    assert walk(["12", "123", "12", "12"], True)[0] > 0
    assert walk(["2", "123", "12", "2"], True)[0] == 0
    # Exercise non-simple graphs, a blocked pin and all polynomial coefficients.
    for E, L, pins in [
            (["01"]*3, ["123"]*3, {}),
            (["01"]*3, ["123"]*3, {0: "1", 1: "1"}),
            ("01 02 03 12 13 23".split(), ["123"]*6, {0: "1"}),
            ("01 01 12 23 23 30".split(), ["124"]*6, {3: "4", 0: "1"})]:
        p = score(E, L, pins)
        assert all(p[k] == direct(E, L, pins, k) for k in range(len(E)+1))

    E = "01 12 23 34 45 50 AB BC CD DE EF FA 03 1A 2D 4E 5B CF".split()
    L = "124 124 134 134 124 124 234 123 134 134 123 234".split()+["123"]+["124"]*5
    proper(E, ["012"]*18, "12"*6+"0"*6)
    ports = E[13:17]
    F = {(i,j): outside(E,L,ports,i,j,"CF",True) for i,j in combinations(ports,2)}
    print("12-point exterior", {k:sorted(v) for k,v in F.items()})
    assert all(F.values()) and F["1A","2D"] == {"12"}
    assert interior(E,L,ports,"1A","2D","01 23") == {"11","22"}
    assert interior(E,L,ports,"1A","4E","01 34") == {"11","12","21","22"}
    check(E,L,"1A 2D 4E 5B CF",1)
    check(E,L,"01 23 4E 5B CF",1)
    nine(E,L,"1A","2D",fixed(E,"01 23 4E 5B CF"),{"11","22"})
    assert check(E,L,"01 34 2D 5B CF",0,"421412231313314244") == 11
    # The other two branches of section 3.3 start with only CF fixed.
    assert interior(E,L,ports,"2D","5B","50 23") == {"11","12","21","22"}
    assert interior(E,L,ports,"4E","5B","50 34") == {"11","22"}
    assert check(E,L,"50 23 1A 4E CF",0) == 9
    assert check(E,L,"50 34 1A 2D CF",0) == 8

    E = "01 12 23 34 45 50 AB BC CD DE EF FG GH HI IJ JA 03 1A 2C 4E 5G BF DI HJ".split()
    L = "124 124 134 134 124 124".split()+["124"]*7+["123","123","124","123"]+["124"]*7
    proper(E, ["012"]*24, "12"*8+"0"*8)
    ports = E[17:21]
    assert all(not outside(E,L,ports,i,j,"BF DI HJ",True) for i,j in combinations(ports,2))
    print("16-point exterior with BF DI HJ: six empty tables")
    F = outside(E,L,ports,"1A","4E","AB EF DI HJ",True)
    assert F and interior(E,L,ports,"1A","4E","01 34") == {"11","12","21","22"}
    print("16-point exterior with AB EF DI HJ:",sorted(F))
    # When only these three pins are specified there are ten degree-three
    # vertices. Check the first two layers directly without building Q.
    assert [direct(E,L,fixed(E,"BF DI HJ"),k) for k in [0,1]] == [0,182]
    base = fixed(E,"01 34 2C 5G DI HJ")
    assert score(E,L,base)[0] == direct(E,L,base,0) == 18
    one = "413421421242123122414144"
    proper(E,L,one)
    assert all(one[i] == x for i,x in base.items()) and one[E.index("BF")] == "1"
    matrices = {"1":[0,1,1,0,1,1,1,2,2],
                "2":[1,0,1,1,0,1,2,1,2], "4":[2]*9}
    for c,r,n in (("1",0,11),("2",0,7),("4",2,296)):
        pins = dict(base)
        pins[E.index("BF")] = c
        assert nine(E,L,"1A","4E",pins,{"11","12","21","22"}) == matrices[c]
        p = score(E,L,pins)
        assert min(p) == r and p[r] == n
        assert all(direct(E,L,pins,k) == p[k] for k in range(r+1))
        print("BF =",c,"R =",r,"full =",p[0],"minimum-layer count =",n)
    assert check(E,L,"01 34 2C 5G AB EF DI HJ",0,"413412412141212112424244") == 18
    print("OK")

if __name__ == "__main__":
    main()
