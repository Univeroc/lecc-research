"""Python 3.11, standard library. Run without -O. All edges have distinct indices."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product

def solutions(E, L, hole=None):
    # Full-colouring oracle, with per-vertex colour sets and no repair rules.
    used = defaultdict(set)
    z = ['-'] * len(E)
    def visit(i):
        if i == len(E):
            yield ''.join(z)
            return
        if i == hole:
            yield from visit(i+1)
            return
        u, v = E[i]
        for c in sorted(set(L[i]) - used[u] - used[v]):
            z[i] = c
            used[u].add(c)
            used[v].add(c)
            yield from visit(i+1)
            used[u].remove(c)
            used[v].remove(c)
            z[i] = '-'
    return list(visit(0))

def neighbours(E):
    return [{j for j, f in enumerate(E) if j != i and set(f) & set(e)}
            for i, e in enumerate(E)]

def repair(E, L, x, a, h=None, pins=()):
    adj = neighbours(E)
    I = set(range(len(E)))
    A = {i for i in I if x[i] == a}
    D = {i for i in A if a not in L[i]}
    H = {h} if h is not None else set()
    P = set(pins)
    U = {i for i in I - A - P if a in L[i]}
    assert H <= U and all(x[i] in L[i] for i in I-D-H)
    assert all(x[i] != x[j] for i in I for j in adj[i])
    def free(i, S):
        if i in P:
            return set()
        return set(L[i]) - {a} - {x[j] for j in adj[i]-S}
    def matching(S):
        return all(not adj[j] & S for j in S)
    def read(S):
        y = list(x)
        for j in S:
            y[j] = a
        for i in A:
            if i in D or adj[i] & S:
                if free(i, S):
                    y[i] = min(free(i, S))
                else:
                    assert i in D and not adj[i] & S
        assert all(y[j] == x[j] for j in P)
        return ''.join(y)
    @cache
    def walk(S):
        # Return exact success probability and one successful readout.
        B = {i for i in A if (i in D or adj[i] & S) and not free(i, S)}
        if not B:
            return Fraction(1), read(S)
        i = min(B)
        children = set()
        if i not in P:
            for b in set(L[i])-{a}:
                W = {j for j in adj[i]-S if x[j] == b}
                assert W
                if W <= U and matching(W | S):
                    children.add(S | W)
        if not children:
            return Fraction(0), None
        vals = [walk(T) for T in sorted(children, key=sorted)]
        return (sum(p for p, _ in vals)/len(vals),
                next((y for p, y in vals if p), None))
    def prune(N):
        # N need not contain h. Failure to include h costs one.
        S = U & set(N)
        assert matching(S)
        while True:
            kill = set()
            for i in A:
                if not free(i, S):
                    kill.update(S & adj[i])
            if not kill:
                break
            S -= kill
        loss = len(H-S) + sum(not free(i, S) for i in D)
        return S, loss, read(S)
    return walk(frozenset(H)), prune

def centered(x, y, a):
    return all(s == t or a in (s, t) for s, t in zip(x, y))

def direct_sets(x, F, a):
    return [frozenset(i for i, (s, t) in enumerate(zip(x, y))
                      if s != t and t == a)
            for y in F if centered(x, y, a)]

def rows(E):
    return {frozenset(i for i, c in enumerate(z) if c == '1')
            for z in solutions(E, ['123']*len(E))}

def holes(E, L, h, expected):
    F = set(solutions(E, L))
    X = solutions(E, L, h)
    R = [N for N in rows(E) if h in N]
    assert F and X and R
    cnt = Counter()
    for x in X:
        level = 3
        for a in L[h]:
            (p, y), prune = repair(E, L, x, a, h)
            W = [w for w in F if centered(x, w, a)]
            assert bool(W) == bool(p) and 0 <= p <= 1 and (not p or y in W)
            for N in R:
                S, loss, recovered = prune(N)
                fits = [w for w in W if all(s == t or s == a or i in N
                        for i, (s, t) in enumerate(zip(x, w)))]
                assert bool(fits) == (loss == 0)
                if not loss:
                    assert recovered in fits
            for w in W:
                changes = {c for s,t in zip(x,w) if s != t for c in (s,t)}-{'-'}
                level = min(level, len(changes)-1 if len(changes) < 3 else 2)
            if E == U and x == '1112222334-1331221' and a == '1':
                print('U mixed, probability and witness', p, y)
                assert p == Fraction(1, 2) and len(W) == 2
        cnt[level] += 1
        if level == 3:
            other = any(all(s == t or i == h or b in (s,t)
                            for i,(s,t) in enumerate(zip(x,w)))
                        for b in set().union(*map(set,L)) for w in F)
            cnt['other'] += int(other)
            if E == G and L == J:
                assert x == '2143-3234142'
                assert '214143234312' in F and other
    out = (len(F), len(X), *(cnt[i] for i in range(4)), cnt['other'])
    print('hole', E[h], out)
    assert expected is None or expected == out

def endpoints(E, e, h):
    L = ['123'] * len(E)
    F = solutions(E,L)
    X = solutions(E,L,h)
    Y = solutions(E,L,e)
    for c,b in product('123',repeat=2):
        A = [x for x in X if x[e] == c]
        B = [x for x in Y if x[h] == b]
        Z = [y for y in F if y[e] == c and y[h] == b]
        for V, i, j, a in ((A,h,e,b),(B,e,h,c)):
            ans = [repair(E,L,x,a,i,{j})[0] for x in V]
            assert all(y in Z for p,y in ans if p)
            assert bool(Z) == any(p for p,y in ans)
        if E == K:
            assert bool(Z) == (c == b)
        if E == G:
            assert bool(Z) == (c != b)
            if c == '1' and b in '12':
                bits = Counter(tuple(int(any(t == b and v in E[i]
                               for i,t in enumerate(x))) for v in E[h]) for x in A)
                assert bits == ({(0,0):2,(1,1):2} if b=='2' else {(1,1):4})
                print('pins', c, b, bits)

def prism():
    L, L1 = [[set('1234')-{c} for c in m]
             for m in ('334132222122241','334134444144441')]
    F, X = set(solutions(P,L)), solutions(P,L1)
    stats = [0,0,0]
    R = rows(P)
    for x in X:
        (p, y), prune = repair(P,L,x,'2')
        W = [w for w in F if centered(x,w,'2')]
        assert bool(p) == bool(W) and (not p or y in W)
        two = any(all(s == t or {s,t} == {'2','4'} for s,t in zip(x,w))
                  for w in W)
        stats[0 if two else 1 if W else 2] += 1
        for N in R:
            S, loss, z = prune(N)
            assert (not loss) == any(T <= N for T in direct_sets(x,W,'2'))
            if not loss:
                assert z in W
        if x == '142421321232133':
            assert not two and '123421341234123' in W
        if x == '142321323232114':
            assert not W
    print('prism',len(F),len(X),stats)
    assert (len(F),len(X),stats) == (270,198,[162,20,16])

def ordinary_start():
    M = {0,5,6,10}
    N = [n for n in rows(G) if not M & n]
    # Here the unselected edges form the third perfect matching.
    assert M in rows(G) and len(N)==2
    B = [{'1'} if i in M else set(t)-{'1'} for i,t in enumerate(J)]
    F = set(solutions(G,J))
    X = solutions(G,B)
    vals = [0,0,0]
    for x in X:
        (p,y), prune = repair(G,J,x,'1')
        W = direct_sets(x,F,'1')
        assert bool(p)==bool(W) and (not p or y in F)
        found = False
        for n in N:
            S, loss, z = prune(n)
            fits = [t for t in W if t <= n]
            assert (not loss)==bool(fits)
            if fits:
                assert S == set().union(*fits) and z in F
                found = True
        vals[0 if found else 1 if W else 2] += 1
        if x == '134221143312':
            assert W == [{1,3,8}] and not found
            assert '314123241312' in F
        if x == '143221143312':
            assert not W
    assert '132324143231' in F and '132321143214' in X
    print('ordinary start',len(X),vals)
    assert (len(X),vals)==(15,[12,2,1])

K = '01 02 03 12 13 23'.split()
G = '01 12 20 03 14 25 36 46 56 37 47 57'.split()
J = '123 134 234 123 124 234 124 234 134 123 134 124'.split()
P = '01 12 23 34 40 56 67 78 89 95 05 16 27 38 49'.split()
U = [tuple(map(int,e)) for e in '16 02 34 05 47 12 36 15 67 04 58 78'.split()]
U += [(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)]
LU = ['123']*18
LU[2] = LU[9] = '134'


def gap():
    L = [set('1234')-{c} for c in '334132222122241']
    x,a = '413214132322214','2'
    A = {3,8,10,11,12}
    U = {0,1,2,4,9,13,14}
    assert A in rows(P)
    assert all(x[i]!=x[j] for i,t in enumerate(neighbours(P)) for j in t)
    assert all((c==a)==(i in A) and (i in A or c in L[i]) for i,c in enumerate(x))
    assert U == {j for j,c in enumerate(x) if c != a and a in L[j]}
    adj = neighbours(P)
    M0, M1 = {0,2,14}, {1,4,13,9}
    local = {3:({13,14},{2,4}),8:({14},{9,13}),
             10:({4},{0,9}),11:({1},{0}),12:({2},{1})}
    def good(i,S):
        return sorted(L[i]-{a}-{x[j] for j in adj[i]-S})
    def is_matching(S):
        return all(not adj[j]&S for j in S)
    assert is_matching(M0) and is_matching(M1) and set(local)==A
    for i,(R,T) in local.items():
        assert R|T == adj[i]&U and not R&T
        assert is_matching(R) and is_matching(T)
        assert good(i,R) and good(i,T)
        print(P[i],good(i,R),good(i,T))
    matchings = []
    for bits in product((0,1),repeat=len(U)):
        S = {j for j,b in zip(sorted(U),bits) if b}
        if is_matching(S):
            matchings.append(S)
            assert any((a not in L[i] or S & adj[i]) and not good(i,S) for i in A)
    assert len(matchings) == 34
    F = solutions(P,L)
    assert len(F)==270 and not direct_sets(x,F,a)
    assert repair(P,L,x,a)[0][0] == 0
    B = [{a} if i in A else z-{a} for i,z in enumerate(L)]
    X = solutions(P,B)
    assert x in X and '141241312422233' in X
    assert len(X) == 20 and sum(bool(direct_sets(w,F,a)) for w in X)==13
    assert '121241314234433' in F and centered('141241312422233','121241314234433',a)
    assert '232132321311132' in solutions(P,['123']*len(P))
    assert is_matching(M0) and M0|M1 == U and not M0&M1
    print('local marginals',len(matchings),'global repairs',0)


def tree_bound(E,L,x,a,h=None):
    """Local zero-loss patterns, arc consistency, one tree per component."""
    I = set(range(len(E)))
    A = {i for i in I if x[i]==a}
    U = {j for j in I-A if a in L[j]}
    adj = neighbours(E)
    owner = {v:i for i in A for v in E[i]}
    inc = {i:set() for i in A}
    pair = {}
    for j in sorted(U):
        uv = tuple(owner.get(v,('v',v)) for v in E[j])
        pair[j] = uv
        for node in uv:
            inc.setdefault(node,set()).add(j)
    choices = {}
    for i,J0 in inc.items():
        choices[i] = []
        for bits in product((0,1),repeat=len(J0)):
            R = {j for j,b in zip(sorted(J0),bits) if b}
            if h in J0 and h not in R:
                continue
            # Only enforce conflicts at vertices represented by i.
            vs = E[i] if i in A else [i[1]]
            if any(sum(v in E[j] for j in R)>1 for v in vs):
                continue
            if i in A and (R or a not in L[i]):
                if not set(L[i])-{a}-{x[j] for j in adj[i]-R}:
                    continue
            choices[i].append(R)
    tree = set()
    unseen = set(inc)
    order = []
    for root in inc:
        if root not in unseen:
            continue
        unseen.remove(root)
        queue = [(root,None,None)]
        for i,par,e in queue:
            order.append((i,par,e))
            for j in sorted(inc[i]):
                u,v = pair[j]
                n = u if v==i else v
                if n in unseen:
                    tree.add(j)
                    unseen.remove(n)
                    queue.append((n,i,j))
    while True:
        before = sum(map(len,choices.values()))
        for j in sorted(tree):
            u,v = pair[j]
            for i,k in [(u,v),(v,u)]:
                choices[i] = [r for r in choices[i] if
                              any((j in r)==(j in t) for t in choices[k])]
        if before == sum(map(len,choices.values())):
            break
    if not all(choices.values()):
        return None
    # Transfer along each path, without looking at the tree leaves.
    parent = {i:(par,e) for i,par,e in order}
    mu = {}
    for i,par,e in order:
        if par is None:
            mu[i] = [Fraction(1,len(choices[i]))]*len(choices[i])
            continue
        vec = []
        for r in choices[i]:
            b = e in r
            mass = sum(t for t,s in zip(mu[par],choices[par]) if (e in s)==b)
            vec.append(mass/sum((e in s)==b for s in choices[i]))
        mu[i] = vec
        assert min(vec)>0 and sum(vec)==1
    def up(i):
        path = [i]
        while parent[i][0] is not None:
            i = parent[i][0]
            path.append(i)
        return path
    def avoid(j):
        u,v = pair[j]
        if u==v:
            return Fraction(0)
        c,d = up(u),up(v)
        w = next(i for i in c if i in d)
        path = c[:c.index(w)]+[w]+d[:d.index(w)][::-1]
        ans = Fraction(0)
        for bit in (True,False):
            g = [p if (j in r)==bit else Fraction(0)
                 for r,p in zip(choices[u],mu[u])]
            for l,r in zip(path,path[1:]):
                k = parent[l][1] if parent[l][0]==r else parent[r][1]
                def cond(b):
                    total = sum(p for s,p in zip(choices[l],mu[l]) if (k in s)==b)
                    sub = sum(p for s,p in zip(choices[l],g) if (k in s)==b)
                    return sub/total
                g = [p*cond(k in s) for s,p in zip(choices[r],mu[r])]
            ans += sum(p for s,p in zip(choices[v],g) if (j in s)!=bit)
        return ans
    bound = sum(avoid(j) for j in U-tree)
    # Tiny instances only. Enumerate the tree distribution as a separate check.
    z = {}
    def visit(k,p):
        if k == len(order):
            loss = sum((j in z[u]) != (j in z[v]) for j,(u,v) in pair.items())
            yield p,loss
            return
        i,par,e = order[k]
        options = [r for r in choices[i] if par is None or (e in r)==(e in z[par])]
        assert options
        for r in options:
            z[i] = r
            yield from visit(k+1,p/len(options))
    leaves = list(visit(0,Fraction(1)))
    assert sum(p for p,l in leaves)==1
    d = sum(p*l for p,l in leaves)
    w = sum(p for p,l in leaves if not l)
    assert d==bound
    assert w>=1-d and bool(w)==bool(repair(E,L,x,a,h)[0][0])
    return len(U)-len(tree),d,w,len(leaves)

def check_transfer():
    L = [set('1234')-{c} for c in '334132222122241']
    for x,expected in [
        ('142421321232133',(1,Fraction(2,3),Fraction(1,3),3)),
        ('142321323232114',(1,1,0,1)),
        ('413214132322214',(3,Fraction(71,36),0,42)),
        ('141241312422233',(3,1,Fraction(9,32),18))]:
        r = tree_bound(P,L,x,'2')
        print('tree',x,r)
        assert r==expected
    r = tree_bound(U,LU,'1112222334-1331221','1',10)
    assert r==(6,Fraction(13,4),Fraction(1,80),84)
    # Keep the single centre condition, then release it on this fixed example.
    old = '1112222333-1331221'
    assert old in solutions(U,['123']*18,10)
    assert not any(all(s==t or i==10 or a in (s,t)
                       for i,(s,t) in enumerate(zip(old,y)))
                   for y in solutions(U,['123']*18) for a in '123')
    assert '112212332313311223' in solutions(U,['123']*18) and all(
        '112212332313311223'[i]=='1' for i in (4,10,13))

if __name__ == '__main__':
    check_transfer()
    gap()
    endpoints(K,0,5)
    endpoints(G,3,4)
    endpoints('01 01 12 23 23 30'.split(),0,3)
    T = '01 12 23 34 15'.split()
    X = [x for x in solutions(T,['123']*5,2) if x[0]=='3' and x[3]!='3']
    A,B = [[x for x in X if (x[1]==x[3])==v] for v in (True,False)]
    assert len(A)==len(B)==2
    assert all(Counter(x[i] for x in A)==Counter(x[i] for x in B) for i in range(5))
    assert [sum('1' not in (x[1],x[3]) for x in Z) for Z in (A,B)]==[1,0]
    holes(K,['123']*6,5,(6,6,6,0,0,0,0))
    holes(G,['123']*12,4,(12,12,12,0,0,0,0))
    holes(G,J,4,(263,322,225,92,4,1,1))
    holes(U,['123']*18,10,(24,72,24,12,0,36,0))
    holes(U,LU,10,(144,296,144,108,36,8,8))
    prism()
    ordinary_start()
    print('OK')
