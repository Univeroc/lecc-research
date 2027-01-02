"""Finite checks for BIPARTITECORE.md.  Python >= 3.10, standard library."""
from collections import defaultdict, deque, Counter
from itertools import combinations


class Instance:
    def __init__(self, k):
        self.k = k
        self.e = []
        self.slot = {}
        self.pair = {}
        self.star = defaultdict(list)
        self.internal = defaultdict(list)
        self.omega = set(range(k + 1))

    def add(self, x, y, i, miss):
        assert x != y and 0 <= i < self.k and miss in self.omega
        a = len(self.e)
        assert (x,y) not in self.pair and (y,x) not in self.pair
        self.pair[x,y] = self.pair[y,x] = a
        for v in [x,y]:
            assert (v,i) not in self.slot
            self.slot[v,i] = a
            self.star[v].append(a)
        if x[1] == y[1]:
            self.internal[i].append(a)
        else:
            assert x[1] == 0 and y[1] == 1
        self.e.append((x,y,i,miss))
        return a

    def check(self):
        assert all(len(s) == self.k for s in self.star.values())
        seen = {next(iter(self.star))}
        todo = list(seen)
        while todo:
            v = todo.pop()
            for a in self.star[v]:
                for w in self.e[a][:2]:
                    if w not in seen:
                        seen.add(w)
                        todo.append(w)
        assert len(seen) == len(self.star)

    def solution(self, color):
        assert set(color) == set(range(len(self.e)))
        assert all(c in self.omega and c != self.e[a][3]
                   for a,c in color.items())
        assert all(len(set(color[a] for a in s)) == len(s)
                   for s in self.star.values())

    def wave(self, i, t):
        # The label t is replaced by spare k exactly when the list misses t.
        def val(a):
            return self.k if self.e[a][3] == t else t
        q = deque(self.internal[i])
        used = {a:val(a) for a in q}
        while q:
            a = q.popleft()
            for v in self.e[a][:2]:
                for h in self.star[v]:
                    x,y,j,m = self.e[h]
                    if x[1] == y[1] or i == j or used[a] == m:
                        continue
                    weak, strong = (y,x) if i < j else (x,y)
                    if v != weak:
                        continue
                    p = self.slot.get((strong,i))
                    if p is None:
                        continue
                    b = val(p)
                    if b != used[a] and b != m:
                        return None
                    if p not in used:
                        used[p] = b
                        q.append(p)
        return used

    def complete(self, start):
        # Direct check of residual rank bounds, then Gale-Shapley in each color.
        color = dict(start)
        for s in self.star.values():
            cs = [color[a] for a in s if a in color]
            assert len(cs) == len(set(cs))
        un = set(range(len(self.e))) - set(color)
        by = defaultdict(list)
        for a in un:
            x,y,i,m = self.e[a]
            assert x[1] != y[1]
            forbidden = {color[b] for v in (x,y) for b in self.star[v] if b in color}
            rem = self.omega - {m} - forbidden
            ranks = sum(self.e[b][2] < i for b in self.star[x] if b in un)
            ranks += sum(self.e[b][2] > i for b in self.star[y] if b in un)
            assert len(rem) > ranks
            for c in rem:
                by[c].append(a)
        for c in sorted(by):
            options = defaultdict(list)
            for a in by[c]:
                if a in un:
                    options[self.e[a][0]].append(a)
            for s in options.values():
                s.sort(key=lambda a: -self.e[a][2])
            free = list(options)
            held = {}
            while free:
                x = free.pop()
                if not options[x]:
                    continue
                a = options[x].pop()
                y = self.e[a][1]
                old = held.get(y)
                if old is None or self.e[old][2] < self.e[a][2]:
                    held[y] = a
                    if old is not None:
                        free.append(self.e[old][0])
                else:
                    free.append(x)
            for a in held.values():
                color[a] = c
                un.remove(a)
        assert not un
        self.solution(color)


def positive(k,r):
    assert r >= 2 and k % 2 == 0 and k >= 8*r+4
    n = r + 2*k
    g = Instance(k)
    def v(b,d,s):
        return (b,d,s%k)
    def target(b):
        return None if b < r else (b-r)//2
    def mark(b,s):
        return s if (b-r)%2 == 0 else s+1
    cut = set()
    blocks = []
    last = None
    for b in range(n-1):
        i = max(set(range(r,k)) - {last,target(b),target(b+1)})
        last = i
        start = 4*r if b == 0 else 0
        for s in range(start,start+k//2+1):
            assert s < k
            for t in (b,b+1):
                assert (t,s,i) not in cut
                cut.add((t,s,i))
            for u,w in ((b,b+1),(b+1,b)):
                g.add(v(u,0,s),v(w,1,s+i),i,b if b < r else 1)
    shifted = {}
    for b in range(n):
        for s in range(k):
            for j in range(k):
                if (b,s,j) in cut:
                    continue
                if b == 0 and j < r and s in (0,j+1):
                    if s == 0:
                        g.add(v(0,0,0),v(0,0,j+1),j,k)
                        g.add(v(0,1,j),v(0,1,2*j+1),j,k)
                    continue
                shift = b == 0 and j < r and s == 2*r+j
                m = j if shift else k if b < r else mark(b,s)
                a = g.add(v(b,0,s),v(b,1,s+j),j,m)
                if shift:
                    shifted[j] = a
    g.check()
    assert len(g.e) == n*k*k and len(g.star) == 2*n*k
    assert set(g.internal) == set(range(r))
    # F-only precoloring fails the sum bound for every choice of colors.
    av = Counter(v for D in g.internal.values() for a in D for v in g.e[a][:2])
    assert max(av.values()) == r and sum(av.values()) == 4*r
    assert all(g.e[h][3] == k for v in av for h in g.star[v])
    loss = sum(max(av[x],av[y]) for x,y,i,m in g.e if x[1] != y[1])
    budget2 = sum(d*(k-d) for d in av.values())
    assert 2*loss > budget2
    # Two opposite constraints force either equality or a swap. Every link
    # belongs to a triangle, forbidding the swap. The two constants conflict.
    for b in range(r,n):
        i = target(b)
        neigh = defaultdict(set)
        for s in range(k):
            a = g.slot[v(b,0,s),i]
            assert g.e[a][1:] == (v(b,1,s+i),i,mark(b,s))
        for s,t in combinations(range(k),2):
            a = g.pair.get((v(b,0,s),v(b,1,t+i)))
            d = g.pair.get((v(b,0,t),v(b,1,s+i)))
            if a is None or d is None:
                continue
            assert (g.e[a][3],g.e[d][3]) == (mark(b,s),mark(b,t))
            neigh[s].add(t)
            neigh[t].add(s)
        assert min(len(neigh[s]) for s in range(k)) >= k-5
        assert all(neigh[s] & neigh[t] for s in range(k) for t in neigh[s])
        forced = g.omega - {mark(b,s) for s in range(k)}
        assert forced == ({k} if (b-r)%2==0 else {0})
        if (b-r)%2 == 0:
            links = [e for e in g.e if e[0][0] == b and e[1][0] == b+1]
            assert links and all(e[2] != i and e[3] not in forced|{0} for e in links)
    # Test every candidate and all pairwise compatibilities.
    waves = {}
    for i in range(r):
        for t in range(r):
            p = g.wave(i,t)
            assert p is not None and all(g.e[a][0][0] <= t for a in p)
            if i == t:
                assert p[shifted[i]] == k
            waves[i,t] = p
    for i,j in combinations(range(r),2):
        for t in range(r):
            for u in range(r):
                a,b = waves[i,t],waves[j,u]
                hit = any((p:=g.slot[v,j]) in b and b[p]==c
                          for e,c in a.items() for v in g.e[e][:2])
                assert hit == (t == u)
    start = {a:c for i in range(r) for a,c in waves[i,i].items()}
    g.complete(start)
    print('positive',k,r,'V',len(g.star),'E',len(g.e),'F',2*r,
          'precolored',len(start),'loss>=',loss,'budget',budget2//2,
          'blocked full rows',k,'solution checked')


def limitation(d):
    k = 2*d+1
    n = d+1
    g = Instance(k)
    actual = {}
    for side in (0,1):
        for i in range(n):
            m = i+n*side
            a = g.add((i,side,0),(i,side,1),0,m)
            actual[a] = k if m == 0 else 0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            masks = set()
            for s in (0,1):
                for t in (0,1):
                    row = 2*((j-i)%n-1)+(s^t)+1
                    m = [0,k,1 if row != 1 else 2,0][2*s+t]
                    masks.add(m)
                    a = g.add((i,0,s),(j,1,t),row,m)
                    actual[a] = row
            assert len(masks) >= 3
    g.check()
    g.solution(actual)
    assert all(g.wave(0,t) is None for t in range(k))
    print('limit',k,'V',len(g.star),'E',len(g.e),'solution checked, all labels fail')


if __name__ == '__main__':
    for k,r in [(20,2),(28,3),(36,4)]:
        positive(k,r)
    for d in (2,3,6):
        limitation(d)
