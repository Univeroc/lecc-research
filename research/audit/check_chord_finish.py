"""Construct the colouring in LECC_CHORD_FINISH.md. Python 3 + networkx.

Use integer labels for vertices and colours. Real edges are indexed by order.
The 38-vertex test uses only the graph() generator, never a supplied colouring.
"""

from collections import defaultdict, Counter, deque
import networkx as nx


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Graph:
    def __init__(self, triples):
        self.end = {}
        self.L = {}
        self.at = defaultdict(set)
        for i, (u, v, L) in enumerate(triples):
            self.end[i] = (u, v)
            self.L[i] = frozenset(L)
            require(u != v and len(self.L[i]) == 3, ("edge", i))
            for w in (u, v):
                self.at[w].add(i)
                require(len(self.at[w]) <= 3, ("degree", w))
        self.E = set(self.L)
        self.adj = {i: (self.at[u] | self.at[v]) - {i}
                    for i, (u, v) in self.end.items()}

    def vertices(self, es):
        return {w for i in es for w in self.end[i]}

    def components(self, es):
        todo = set(es)
        while todo:
            comp = {todo.pop()}
            todo.difference_update(comp)
            q = list(comp)
            while q:
                new = self.adj[q.pop()] & todo
                q.extend(new)
                comp.update(new)
                todo.difference_update(new)
            yield comp

    def verify(self, assignment):
        require(set(assignment) == self.E, "incomplete")
        for i, c in assignment.items():
            require(c in self.L[i], ("list", i, c))
        for v, star in self.at.items():
            require(len({assignment[e] for e in star}) == len(star), ("clash", v))

    def offer(self, a, x, i):
        """Colours protecting the remaining incidence at x."""
        avoid = set().union(*(self.L[f] - {a} for f in self.at[x] - {i}))
        return self.L[i] - avoid

    def extra(self, a):
        S = {i for i in self.E if a in self.L[i]}
        P = self.vertices(S)
        return {i for i in self.E - S for u, v in [self.end[i]]
                if u in P and v in P and self.at[u] - S == self.at[v] - S == {i}
                and self.offer(a,u,i) & self.offer(a,v,i)}

    def certificate(self, a, x=None, j=None, augment=True):
        """Perfect matching, optionally omitting x and requiring an a-edge at y."""
        S = {i for i in self.E if a in self.L[i]}
        P = self.vertices(S)
        edges = S.copy()
        if augment:
            edges.update(self.extra(a))
        if j is not None:
            require(x in P and self.at[x] - S == {j} and self.offer(a,x,j), "port")
            require(set(self.end[j]) <= P, "chord")
            y, = set(self.end[j]) - {x}
            edges -= self.at[y] - S
        else:
            require(x is None, "missing chord")
        A = nx.Graph()
        A.add_nodes_from(sorted(P - {x}))
        for i in sorted(edges):
            u, v = self.end[i]
            if x not in (u, v):
                A.add_edge(u, v, key=i)
        matching = nx.max_weight_matching(A, maxcardinality=True)
        require(2 * len(matching) == len(P - {x}), "no matching")
        N = {A[u][v]["key"] for u, v in matching}
        return N & S, N - S

    def finish(self, a, x, j, M, J=frozenset()):
        P = self.vertices(i for i in self.E if a in self.L[i])
        Z = set(self.at) - P
        N = M | J
        require(len(self.vertices(N)) == 2 * len(N) and self.vertices(N) == P - {x},
                "wrong covered vertices")
        require(all(a in self.L[i] for i in M), "matching colour")
        require(J <= self.extra(a), "unprotected extra")
        D = {i for i in self.E if set(self.end[i]) <= Z}
        require(len(self.vertices(D)) == 2 * len(D), "outside not a matching")
        R = self.E - N - D - {j}
        base = {i: self.L[i] - {a} for i in R}
        phi = {i: a for i in M}
        for h in J:
            p, q = self.end[h]
            phi[h] = min(self.offer(a,p,h) & self.offer(a,q,h))
        if j is not None:
            require(x in P and j in self.at[x] and a not in self.L[j]
                    and set(self.end[j]) - {x} <= self.vertices(M)
                    and all(a in self.L[i] for i in self.at[x] - {j}), "wrong chord")
            phi[j] = min(self.offer(a, x, j))
        else:
            require(x is None, "unrepaired vertex")
        components = list(self.components(R))

        # Each end of an outside matching edge vetoes at most one label.
        veto = {e: set() for e in D}
        for C in components:
            V = self.vertices(C)
            if not (len(C) % 2 and all(len(self.at[v] & C) == 2 for v in V)):
                continue
            fixed = [i for i in sorted(C) if Z.isdisjoint(self.end[i])]
            require(fixed, "odd alternating cycle")
            B = base[fixed[0]]
            if len(B) > 2 or any(base[i] != B for i in fixed):
                continue
            require(V & Z, ("unbroken uniform odd cycle", sorted(C)))
            for z in sorted(V & Z):
                for e in self.at[z] & D:
                    f = min(self.at[z] & C)
                    if B <= base[f]:
                        veto[e].update(base[f] - B)
        for e in sorted(D):
            require(len(veto[e]) <= 2, "too many vetoes")
            phi[e] = min(self.L[e] - veto[e])

        def choices(i):
            return self.L[i] - {phi[f] for f in self.adj[i] if f in phi}

        def outside(C, core):
            dist = dict.fromkeys(core, 0)
            q = deque(sorted(core))
            while q:
                i = q.popleft()
                for h in sorted((self.adj[i] & C) - dist.keys()):
                    dist[h] = dist[i] + 1
                    q.append(h)
            require(dist.keys() == C, "disconnected")
            for i in sorted(C - core, key=lambda h: (-dist[h], h)):
                phi[i] = min(choices(i))

        def cycle_order(C):
            # Cyclic order from a simple cycle in the residual graph.
            H = nx.Graph()
            for i in sorted(C):
                H.add_edge(*self.end[i], eid=i)
            vs = min(nx.minimum_cycle_basis(H), key=len)
            vs = set(vs)
            start = cur = min(vs)
            prev = None
            seq = []
            while True:
                nxt = min((set(H[cur]) & vs) - {prev})
                seq.append(H[cur][nxt]["eid"])
                prev, cur = cur, nxt
                if cur == start:
                    break
            require(len(seq) == len(vs), "cycle")
            return seq

        def cycle_possible(seq):
            return len(seq) % 2 == 0 or len(choices(seq[0])) > 2 or any(
                choices(i) != choices(seq[0]) for i in seq)

        def cycle_fill(seq):
            A = [choices(i) for i in seq]
            require(min(map(len, A)) >= 2, "short cycle list")
            n = len(seq)
            for k in range(n):
                if len(A[k]) > 2:
                    for t in range(1, n + 1):
                        i = seq[(k + t) % n]
                        phi[i] = min(choices(i))
                    return
                if A[k] - A[k-1]:
                    phi[seq[k]] = min(A[k] - A[k-1])
                    for t in range(1, n):
                        i = seq[(k + t) % n]
                        phi[i] = min(choices(i))
                    return
            require(n % 2 == 0, "uniform odd cycle")
            pair = sorted(A[0])
            for t, i in enumerate(seq):
                phi[i] = pair[t % 2]

        kinds = Counter()
        for C in components:
            slack = {i: len(choices(i)) - len(self.adj[i] & C) for i in C}
            require(min(slack.values()) >= 0, "degree condition")
            root = max(sorted(C), key=slack.get)
            if slack[root] > 0:
                outside(C, {root})
                phi[root] = min(choices(root))
                kinds["slack"] += 1
                continue
            order = cycle_order(C)
            cyc = set(order)
            if cyc != C:
                f = min(set().union(*(self.adj[i] for i in cyc)) & (C - cyc))
                outside(C, cyc | {f})
                for t in sorted(choices(f)):
                    phi[f] = t
                    if cycle_possible(order):
                        break
                else:
                    raise AssertionError("no good colour on the branch")
                kinds["branch"] += 1
            else:
                kinds["cycle"] += 1
            cycle_fill(order)
        self.verify(phi)
        return phi, veto, kinds


def tests():
    from check_hole_38 import graph
    G = Graph(graph())
    a = 0
    S = {i for i in G.E if a in G.L[i]}
    u = set()
    v = set()
    for i in S:
        p, q = G.end[i]
        u.add(p)
        v.add(q)
    require(u.isdisjoint(v) and len(u) == len(v)+1, "sides")
    data = []
    for x in sorted(u):
        for j in sorted(G.at[x] - S):
            if set(G.end[j]) <= u | v:
                M, _ = G.certificate(a, x, j, False)
                phi, _, types = G.finish(a, x, j, M)
                word = "".join(str(phi[i]) for i in sorted(G.E))
                data.append((x, j, phi[j], word))
                print(x, j, phi[j], dict(types), word)
    print("checked all", len(data), "eligible end incidences")
    require(data, "no root")

    # z=9,10 each sees two equal short-list candidates. Their common edge
    # must avoid 3 at vertex 9 and 4 at vertex 10. No enumeration is needed.
    triples = [(i, i+1, (0,1,2)) for i in range(8)]
    triples += [(4,0,(1,2,3)), (1,9,(1,2,3)), (2,9,(1,2,3)),
                (6,10,(1,2,4)), (7,10,(1,2,4)), (9,10,(3,4,5))]
    T = Graph(triples)
    M, _ = T.certificate(0, 4, 8, False)
    phi, veto, types = T.finish(0, 4, 8, M)
    require(veto[13] == {3,4} and phi[13] == 5, "two vetoes")
    print("two odd cycles", veto, dict(types), "last edge", phi[13])

    # A genuine residual parallel pair.
    mult = [(1,2,(0,1,2)), (3,4,(0,1,2)), (0,3,(0,1,2)),
            (0,1,(1,2,3)), (0,3,(0,1,2))]
    T = Graph(mult)
    phi, _, types = T.finish(0,0,3,{0,1})
    require(types["slack"] == 1 and phi[2] != phi[4], "parallel pair")
    print("parallel", dict(types), phi)

    # Two residual copies of K2,3 with no slack.
    T = Graph([(i, i+5, (0,1,2)) for i in range(3)] +
              [(s+u, s+v, (1,2,3)) for s in (0,5) for u in range(3) for v in (3,4)])
    _, _, types = T.finish(0, None, None, {0,1,2})
    require(types["branch"] == 2, "branches")
    print("theta", dict(types))

    # The prism admits a complete list colouring, but forcing all three
    # vertical edges to 0 leaves the top triangle with the same pair.
    T = Graph([(i, (i+1)%3, (0,1,2)) for i in range(3)] +
              [(i, i+3, (0,1,2)) for i in range(3)] +
              [(i+3, (i+1)%3+3, (1,2,3)) for i in range(3)])
    T.verify(dict(enumerate([0,1,2,1,2,0,3,1,2])))
    M,J = T.certificate(0)
    require(M == {3,4,5} and not J, "prism matching")
    try:
        T.finish(0,None,None,M,J)
    except ValueError as err:
        require(err.args == (("unbroken uniform odd cycle", [0,1,2]),), "prism failure")
        print("prism: rejects the prescribed matching, full colouring verified")
    else:
        raise AssertionError("prism should not pass")

    # A cycle with a common pair and a cycle with a change in its lists.
    for twist in (False, True):
        T = Graph([(i, (i+1)%4, (0,1,3) if i == 1 and twist else (0,1,2))
                   for i in range(4)] + [(i,i+4,(0,1,2)) for i in range(4)])
        _, _, types = T.finish(0,None,None,{4,5,6,7})
        require(types["cycle"] == 1, "cycle")
        print("cycle, different lists", twist, dict(types))

    # Each K3,2 component of the 0-support has odd order. A single
    # omitted vertex cannot suffice. An augmented matching covers them all.
    for n in (4, 8, 20):
        edges, ranks = [], []
        for s in range(n):
            for t in range(3):
                for p in (0,1):
                    edges.append((5*s+t, 5*s+3+p, set(range(4))-{3-t}))
                    ranks.append((t+1+p) % 3)
            t = s % 2
            edges.append((5*s+t, 5*((s+1) % n)+t, (1,2,3)))
            ranks.append(t)
            if s < n//2:
                edges.append((5*s+2, 5*(s+n//2)+2, (1,2,3)))
                ranks.append(2)
        T = Graph(edges)
        require(all({ranks[i] for i in star} == {0,1,2} for star in T.at.values()), "rows")
        M, J = T.certificate(0)
        _, _, types = T.finish(0,None,None,M,J)
        require(2*len(J) >= n, "augmentation")
        print("blocks", n, "chords", len(J), dict(types))


if __name__ == "__main__":
    tests()
