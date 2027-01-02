"""Local checks for JOINT_BOUNDARY.md. Python 3.11+, no third-party packages."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product

def check_parity():
    # histogram of the four possible supports -> three degrees
    for k in range(1, 16):
        for odd in (0, 1):
            seen = set()
            shapes = [m for m in range(8) if m.bit_count() % 2 == odd]
            for row in combinations_with_replacement(shapes, k):
                deg = tuple(sum((m >> i) & 1 for m in row) for i in range(3))
                assert deg not in seen
                seen.add(deg)
                if odd:
                    t = (sum(deg) - k)//2
                    assert t == row.count(7)
                    assert all(deg[i]-t == row.count(1 << i) for i in range(3))
                else:
                    for i in range(3):
                        assert sum(deg)//2-deg[i] == row.count(7 ^ (1 << i))
    print("three sites: histogram test k=1..15 OK")

def check_five():
    ends = [[(6+j,j+1+i) for i in range(3)] for j in range(3)]
    ends.append([(4,5),(5,1),(1,2)])
    triples = ("234","413","214","231")
    for k in (3,4,5,8,17):
        star = defaultdict(list)
        for j,block in enumerate(ends):
            palette = {1,2,3,4}-{j+1}
            for r in range(1,k+1):
                i = r-1 if r<=3 else 0
                if r>3:
                    palette.add(4*r+j)
                c = int(triples[j][i]) if r<=3 else 4*r+j
                assert c in palette
                for x in block[i]:
                    star[x].append((r,c,j))
            assert len(palette)==k
        assert len(star)==8
        for x,L in star.items():
            assert len(L)==len({r for r,c,j in L})==len({c for r,c,j in L})==k
            assert (len({j for r,c,j in L})>1)==(x<=5)
    print("five sites: k=3,4,5,8,17 OK")

def jump_test():
    # Types 0,1,2 = forced at A, forced at B, neither.  Four contact names.
    # All other rows are summarized by their FREE counts. Only two rows move.
    checked = jumps = 0
    sides = list(permutations(range(4), 2))
    def free(row, typ):
        return [x for i, x in enumerate(row) if typ != i]
    def bad(count, m):
        return [i for i in range(4) if sum(count.values())-count[i] < m]
    for m in range(1, 5):
        # A transfer needs T=2m or 2m+1 or 2m+2 (larger T cannot jump).
        for total in range(2*m, 2*m+3):
            for a,b in product(sides, repeat=2):
                for x,y in permutations(range(3),2):
                    diff = free(a,x)+free(b,y)
                    if len(diff)>total:
                        continue
                    for rest in combinations_with_replacement(range(4), total-len(diff)):
                        pre = Counter(list(rest)+diff)
                        post = Counter(list(rest)+free(a,y)+free(b,x))
                        i,j = bad(pre,m),bad(post,m)
                        assert len(i)<=1 and len(j)<=1
                        checked += 1
                        if i and j and i != j:
                            jumps += 1
                            assert total == 2*m and {x,y} == {0,1}
                            assert a[x] == b[y] == j[0] and a[y] == b[x] == i[0]
                            pre[i[0]] -= 1
                            pre[j[0]] += 1
                            assert not bad(pre,m)
    print("two-row transitions:", checked, "transfers:", jumps)

paths = ((0,5,7,2), (0,1,2), (0,4,9,6,8,3,2))
matching = ((3,4),(7,9),(8,5),(1,6))

def check_petersen():
    E = list(matching)+[e for p in paths for e in zip(p,p[1:])]
    base = [(i,(i+1)%5) for i in range(5)] + [(i+5,(i+2)%5+5) for i in range(5)]
    base += [(i,i+5) for i in range(5)]
    assert {frozenset(e) for e in E} == {frozenset(e) for e in base}
    # Remove both vertices 0,2; keep all six port edges, detached at that end.
    ports = [[e for e in E if i in e] for i in (0,2)]
    # Choose an edge with the largest number of colored neighbors, no symmetry cuts.
    adj = {e:{f for f in E if f!=e and (set(e)&set(f))-{0,2}} for e in E}
    count = Counter()
    def rec(col):
        if len(col)==len(E):
            count[tuple(len({col[e] for e in port}) for port in ports)] += 1
            return
        e = max((e for e in E if e not in col),key=lambda e:len(adj[e]&col.keys()))
        for c in {1,2,3}-{col[f] for f in adj[e] if f in col}:
            col[e] = c
            rec(col)
            del col[e]
    rec({})
    assert count and all(3 not in x for x in count)
    print("Petersen six ports, numbers of distinct colors:", sorted(count.items()))

def build(t):
    # 0..N-1, pair (missing ordinary row, chosen true color) has period 12.
    N = 12*t
    Q = {1,2,3,4}
    E = []
    def add(x,y,r,c,S):
        assert x!=y and r in (1,2,3) and c in S and len(S)==3
        E.append((x,y,r,c,frozenset(S)))
    for g in range(N):
        z,a = 1+g%3,1+g%4
        rows = [None]+sorted({1,2,3}-{z})+[z]
        names = [None]+sorted(Q-{a})+[a]
        def e(u,v,r,c,miss=4):
            add((g,u),(g,v),rows[r],names[c],Q-{names[miss]})
        for h in (0,1):
            for x,y in matching:
                e((h,x),(h,y),3,3)
            for j,p in enumerate(paths):
                i = 3*h+j
                line = [('v',i)]+[(h,x) for x in p[1:-1]]+[('w',i)]
                for l,(x,y) in enumerate(zip(line,line[1:])):
                    e(x,y,1+((int(j!=0)+h+l)%2),1+l%2)
                last = 1+((int(j!=0)+h+len(p)-2)%2)
                e(('w',i),('u',i),3-last,(2,1,1)[j],j+1)
                e(('u',i),('v',(i+1)%6),last,(3,3,2)[j],j+1)
        for j in range(3):
            e(('w',j),('w',j+3),3,4,1+j)
            e(('v',j),('v',j+3),3,4,1+(j-1)%3)
            if j:
                e(('u',j),('u',j+3),3,4,1+j)
        for h in (0,1):
            e(('u',3*h),('ring',h),3,4,1)
            # Ring edge uses the remaining ordinary row and the color two steps on.
            c = 1+(g+2)%4
            add((g,('ring',h)),((g+1)%N,('ring',h)),1+(g+2)%3,c,Q-{1+g%4})
    return E

def check_base(t):
    E = build(t)
    star = defaultdict(list)
    seen = set()
    for q,(x,y,*_) in enumerate(E):
        star[x].append(q)
        star[y].append(q)
        assert frozenset((x,y)) not in seen
        seen.add(frozenset((x,y)))
    assert len(E)==648*t and len(star)==432*t
    for edges in star.values():
        assert len(edges)==3
        assert all(len({E[q][k] for q in edges})==3 for k in (2,3))
    W = {v for v,L in star.items() if len({E[q][4] for q in L})>1}
    todo = [next(iter(star))]
    marked = set(todo)
    while todo:
        v = todo.pop()
        for q in star[v]:
            for w in E[q][:2]:
                if w not in marked:
                    todo.append(w)
                    marked.add(w)
    assert len(marked)==len(star)
    # Trace actual two-row cycles, in both directions. Other cycles are irrelevant.
    for z,a in product(range(1,4),range(1,5)):
        bad = 0
        for g in range(12*t):
            if (1+g%3,1+g%4)!=(z,a):
                continue
            root = (g,('v',0))
            for first in [q for q in star[root] if E[q][2]!=z]:
                v,q = root,first
                cycle = []
                while True:
                    assert q not in cycle
                    cycle.append(q)
                    x,y = E[q][:2]
                    v = y if x==v else x
                    if v==root:
                        break
                    q, = [e for e in star[v] if e!=q and E[e][2]!=z]
                assert len(cycle)==34
                pos = [a in E[q][4] for q in cycle]
                starts = [i for i in range(34) if pos[i] and not pos[i-1]]
                assert len(starts)==6
                for i in starts:
                    assert pos[(i+1)%34] and not pos[(i+2)%34]
                covered = set().union(*(set(E[cycle[i]][:2]) for i in starts))
                deficit = 0
                for side in ('v','w'):
                    for h in (0,1):
                        triple = [(g,(side,j+3*h)) for j in range(3)]
                        assert set(triple)<=W
                        if all(x in covered for x in triple):
                            continue
                        assert not covered.intersection(triple)
                        forced = set()
                        for x in triple:
                            pp = [E[q][4] for q in star[x] if a in E[q][4]]
                            assert len(pp)==2 and pp[0]==pp[1]
                            c, = set(range(1,5))-pp[0]
                            forced.add(c)
                        assert len(forced)==3
                        deficit += 1
                assert deficit==2
            bad += 2
        assert bad==2*t
    print(f"t={t}: V={len(star)} E={len(E)} W={len(W)} min certified triples={2*t}")

if __name__=="__main__":
    check_parity()
    check_five()
    jump_test()
    check_petersen()
    for t in (1,2,5):
        check_base(t)
