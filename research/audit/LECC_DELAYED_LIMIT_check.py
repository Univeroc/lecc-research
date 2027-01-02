"""Check the indexing and actual colourings of the two-level replacement.

The executable uses Kk,k for the innermost bipartite graph. The conclusions
for all ordinary rows, N, and girths follow from the proof, not this test.
Run with Python 3 and NetworkX. No input files are needed.
"""
import networkx as nx
from itertools import combinations, count, permutations


def require(ok):
    if not ok:
        raise ValueError("wiring or colouring check failed")


def put(G, u, v, row, col, missing):
    require(u != v and (G.is_multigraph() or not G.has_edge(u, v)) and col != missing)
    G.add_edge(u, v, row=row, col=col, missing=missing)


def base(n):
    G = nx.Graph()
    for u, v in combinations(range(3), 2):
        put(G, u, v, 3-u-v, 3-u-v, 3)
    m = 8*n
    for r in range(3):
        def rel(c):
            return c if c == 3 else (r+c) % 3

        def link(u, v, row, col, missing=3):
            put(G, u, v, rel(row), rel(col), rel(missing))

        word = ['a'] + [q for i in range(1, m+1) for q in (i, i-1)] + [m, 'c', 0]
        nodes = [(r, j) for j in range(len(word))]
        link(3, nodes[0], 0, 0)
        link(r, nodes[-2], 0, 0)
        ms = [3, 3, 0, 2, 1, 0, 3, 3]*n+[3]
        mc = [0, 0, 1, 0, 0, 2, 0, 0]*n+[0]
        for i in range(m+1):
            a, b = [x for x, w in zip(nodes, word) if w == i]
            link(a, b, 0, mc[i], ms[i])
        labels = {(0, 1): 3}
        for i, (x, y) in enumerate([(0, 3), (2, 2), (0, 1), (0, 1),
                                      (3, 0), (3, 3)], 2):
            labels[i-2, i], labels[i-1, i] = x, y
        cc = [1, 2, 3, 2, 1, 3, 2, 3, 1, 3, 1, 3, 1, 2, 1, 2]*n+[1, 2, 1, 2]
        require(len(cc) == len(nodes))
        for j, col in enumerate(cc):
            t = (j+1) % len(nodes)
            u, v = word[j], word[t]
            h = 3
            if isinstance(u, int) and isinstance(v, int) and u//8 == v//8 < n:
                h = labels[tuple(sorted((u % 8, v % 8)))]
            link(nodes[j], nodes[t], 1+j % 2, col, h)
    require(len(G) == 16 + 48*n)
    return G


def lines(n, k):
    G = nx.MultiGraph()
    fresh = count(2)
    missing = [k] + (list(range(k))+[k])*n
    for row in range(k):
        u = 0
        actual = [row if h != row else k for h in missing]
        other = sorted(set(range(k)) - {row})
        for j, h in enumerate(missing):
            end = j == len(missing)-1
            v = 1 if end else next(fresh)
            put(G,u,v,row,actual[j],h)
            if not end:
                u = next(fresh)
                available = sorted(set(range(k+1)) - set(actual[j:j+2]))
                col = next(c for c in permutations(available,k-1)
                           if all(h != a for h,a in enumerate(c)))
                for label, r in enumerate(other):
                    put(G,v,u,r,col[label],label)
    require(G.number_of_edges() == k*(1+k*(k+1)*n))
    return G


def inspect(G, k):
    require(nx.is_connected(G))
    W = set()
    for v in G:
        arms = [e for _,_,e in G.edges(v,data=True)]
        require(len(arms) == k and {e['row'] for e in arms} == set(range(k)))
        require(len({e['col'] for e in arms}) == k)
        if len({e['missing'] for e in arms}) > 1:
            W.add(v)
    return W


def lift(G, k):
    J = nx.Graph()
    side = {v: 0 for v in G}
    nxt = count(1+max(x for x in G if isinstance(x,int)))

    def vertex(s):
        x = next(nxt)
        side[x] = s
        return x

    for u, v, spec in G.edges(data=True):
        row, col, h = (spec[t] for t in ['row', 'col', 'missing'])
        names = {row: col}
        names.update(zip(sorted(set(range(k))-{row}), sorted(set(range(k+1))-{h,col})))

        def join(x, y, i):
            put(J, x, y, i, names[i], h)

        def pole(x, i):
            # x lies in A. The right outlet of Kk,k minus one edge also lies in A.
            left = [vertex(1) for _ in range(k)]
            right = [vertex(0) for _ in range(k)]
            join(x, left[0], i)
            for a, b in ((a,b) for a in range(k) for b in range(k) if a or b):
                join(left[a], right[b], (i+a+b) % k)
            return right[0]

        a, b = vertex(1), vertex(1)
        join(u, a, row)
        join(b, v, row)
        for t in sorted(set(range(k))-{row}):
            x, y = vertex(0), vertex(0)
            join(a, x, t)
            join(y, b, t)
            for j in sorted(set(range(k))-{t}):
                join(pole(x, j), pole(y, j), j)
    return J, side


def check(n, k=3):
    G = base(n) if k == 3 else lines(n,k)
    W = inspect(G,k)
    J, side = lift(G,k)
    require(inspect(J,k) == W)
    F = [(u,v) for u,v in J.edges if side[u] == side[v]]
    require(len(F) == (k-1)**2*G.number_of_edges())
    if k == 3:
        require(len(F) == 96+288*n)
    else:
        require(len(W) == 2*k*(k+1)*n)
    require(all(side[u] == 0 for u,v in F))
    require(len(set(x for e in F for x in e)) == 2*len(F))
    for v in W:
        require(len(set(nx.single_source_shortest_path_length(J, v, cutoff=3)) & W) == 1)
    for u,v in J.edges:
        around = [(s,t) for s,t in J.edges([u,v]) if t not in (u,v)]
        require(len(around) == 2*(k-1))
        require(sum(t not in W for s,t in around) >= k)
        require(sum(s not in W and t not in W for s,t in around) >= k-1)
    print(f"k={k}, N={n}: |V(base)|={len(G)}, |V(lift)|={len(J)}, |W|={len(W)}, f={len(F)}")


if __name__ == '__main__':
    check(1)
    check(2)
    check(1,4)
    check(1,5)
