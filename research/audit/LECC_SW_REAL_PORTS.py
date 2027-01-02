"""Python 3.11+, no dependencies. Run with --dump for all six/ten solutions."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import sys

P = (1, 2, 3)
Q = (1, 2, 4)
W = tuple(product(P, repeat=2))

def read(edges, lists):
    return [(tuple(map(int, e)), tuple(map(int, L)))
            for e, L in zip(edges.split(), lists.split(), strict=True)]

six = read("02 03 14 15 24 24 35 35", "123 123 124 124 234 234 134 134")
ten = read("05 06 53 54 67 68 32 79 21 24 34 78 89 91",
           "123 123 123 123 123 123 134 234 123 134 124 124 234 123")
k33 = read("02 03 14 15 24 25 34 35", "123 123 123 123 124 123 123 123")

def structural(G):
    degree = Counter([0, 1])
    for (u,v), L in G:
        assert u != v and len(set(L)) == len(L) == 3
        degree.update([u,v])
    assert all(d == 3 for d in degree.values())
    reach = {0}
    for _ in degree:
        for e,_ in G:
            if reach.intersection(e):
                reach.update(e)
    assert reach == set(degree)

def states(G):
    """Generate every proper internal assignment and both sets of free names."""
    used = {u:set() for e,L in G for u in e}
    def rec(i, cols):
        if i == len(G):
            yield cols, sorted(set(P)-used[0]), sorted(set(P)-used[1])
            return
        (u,v), L = G[i]
        for z in L:
            if z not in used[u] and z not in used[v]:
                used[u].add(z)
                used[v].add(z)
                yield from rec(i+1, cols+(z,))
                used[u].remove(z)
                used[v].remove(z)
    yield from rec(0, ())

def fixed(G, x, y):
    """Precolour the ports, then use an independent edge conflict graph."""
    A = [set(e) for e,L in G]
    lists = [set(L)-({x} if 0 in e else set())-({y} if 1 in e else set())
             for e,L in G]
    nb = [{j for j,b in enumerate(A) if i!=j and a&b} for i,a in enumerate(A)]
    def rec(todo, phi):
        if not todo:
            yield tuple(phi[i] for i in range(len(G)))
            return
        options = {i: lists[i]-{phi[j] for j in nb[i] if j in phi} for i in todo}
        i = min(todo, key=lambda j: (len(options[j]), -j))
        for c in options[i]:
            yield from rec(todo-{i}, {**phi, i:c})
    return set(rec(set(range(len(G))), {}))

def matrix(G, name=None):
    structural(G)
    found = {p:set() for p in W}
    n = 0
    for col, left, right in states(G):
        n += 1
        for p in product(left,right):
            assert col not in found[p]
            found[p].add(col)
    if name:
        for p in W:
            assert fixed(G,*p) == found[p]
            if '--dump' in sys.argv and name in ('six','ten'):
                for col in sorted(found[p]):
                    print(name, *p, ''.join(map(str,col)))
    mat = [[len(found[x,y]) for y in P] for x in P]
    if name:
        print(name, "internal",n,"port-labelled",sum(map(sum,mat)),mat)
    return mat

def ordinary(G, word):
    H = [(e,P) for e,L in G]
    assert tuple(map(int,word)) in fixed(H,3,3)
    M = matrix(H)
    assert all(M[i][j] == (M[0][0] if i == j else 0)
               for i,j in product(range(3),repeat=2))
    return M[0][0]

def interpolation(G):
    """Exact numerical checks of the signed formula, independent of port counts."""
    n = (2*len(G)+2)//3
    inc = [[i for i,(e,L) in enumerate(G) if v in e] for v in range(n)]
    def delta(a,b,c):
        return (b-a)*(c-a)*(c-b)
    def num(col,x,y):
        return prod(delta(*([col[i] for i in row] + ([x] if v==0 else [y] if v==1 else [])))
                    for v,row in enumerate(inc))
    N = 0
    same = [0]*len(G)
    for c in fixed([(e,P) for e,L in G],3,3):
        sg = num(c,3,3)//(2**n)
        assert abs(sg)==1
        N += sg
        for i,z in enumerate(c):
            if z==3:
                same[i] += sg
    for z in ({1:1,2:4,3:9,4:16},{1:-5,2:1,3:3,4:8}):
        H = [(e,tuple(z[c] for c in L)) for e,L in G]
        terms = []
        for c,_,_ in states(H):
            den = prod(x-y for x,(_,L) in zip(c,H) for y in L if x!=y)
            terms.append((c,Fraction((-1)**(n//2),den)))
        def value(x,y):
            return sum(num(col,x,y)*wt for col,wt in terms)
        b2 = sum((3*d-N)*sum(L) for d,(_,L) in zip(same,H))
        K = value(0,0)
        for x,y in product([*z.values(),0], repeat=2):
            assert 2*value(x,y)==2*N*(x*x+x*y+y*y)+b2*(x+y)+2*K
        if G in (six,ten):
            assert b2 == -3*N*(z[1]+z[2])
    print("N",N,"W",[N-3*d for d in same])

def chain_graph(n, simple=False):
    # K4 minus 01, two spokes to 3 are replaced by n double-edge units.
    G = [((0,2),P),((1,2),P),((2,3),P)]
    nxt = 4
    for u in (0,1):
        prev, L = u,P
        for _ in range(n):
            G.append(((prev,nxt),L))
            L = Q if L==P else P
            if simple:
                G.extend([((nxt+i,nxt+j),L) for i,j in
                          ((0,2),(0,3),(1,2),(1,3),(2,3))])
            else:
                G.extend([((nxt,nxt+1),L)]*2)
            prev = nxt+1
            nxt += 4 if simple else 2
        G.append(((prev,3),L))
    return G

def skeleton():
    # Enumerate the 7 labelled positions of the compressed K4 minus 01.
    H = {p:Counter() for p in W}
    for x,y in W:
        for b,c,g,a,d,e,f in product(P,repeat=7):
            if any(len(set(t))!=3 for t in [(x,a,b),(y,d,c),(b,c,g),(e,f,g)]):
                continue
            if (a==3 or a==e) and (d==3 or d==f):
                H[x,y][int(a!=e)+int(d!=f)]+=1
    for x,y in W:
        expected = {0:2} if x==y else {1:1} if 3 in (x,y) else {2:2}
        assert H[x,y]==expected
    print("skeleton", [dict(H[p]) for p in W])

def family():
    # All equality patterns on p1,q1,p2,q2, including the distinguished 3.
    hist = Counter()
    for p,q,r,s in product(range(3,8),repeat=4):
        if p==q or r==s:
            continue
        G = list(zip((e for e,L in six),
            [(1,2,z) for z in (p,r,q,s)] + [(1,p,q)]*2 + [(2,r,s)]*2))
        M = matrix(G)
        assert M[0][0]==M[1][1]==0 and M[0][1]==M[1][0]==4
        assert min(M[2]) and M[0][2] and M[1][2]
        hist[M[0][2],M[1][2]]+=1
    print("six tight family",sorted(hist.items()))
    assert min(max(a,b) for a,b in hist)==16

def ten_branches():
    A = matrix(read("02 03 12 13 23","123 123 134 134 124"))
    B = matrix(read("02 03 12 13 23","123 123 234 234 124"))
    print("ten branches", A,B)
    return [[sum(A[a][c]*B[b][d] for a,b,c,d in product(range(3),repeat=4)
                 if len({i,a,b})==len({j,c,d})==3)
             for j in range(3)] for i in range(3)]

def main():
    for G,name,word,expected in [
        (six,"six","12122313",[[0,4,20],[4,0,20],[16,16,80]]),
        (ten,"ten","12231333121212",[[0,4,24],[4,0,24],[20,20,88]]),
        (k33,"k33","12122331",[[7,3,3],[3,7,3],[3,3,6]])]:
        print("ordinary per diagonal",ordinary(G,word))
        assert matrix(G,name)==expected
        interpolation(G)
    assert len({frozenset(e) for e,L in ten}|{frozenset((0,1))})==15
    assert ten_branches()==matrix(ten)
    family()
    skeleton()
    for n in (1,2,4):
        T = [[2,6,2],[6,2,2],[2,2,2]] if n==1 else [
             [2,2*n*n,n],[2*n*n,2,n],[n,n,2]]
        assert matrix(chain_graph(n),"chain"+str(n))==[[a*4**n for a in row] for row in T]
        if n<=2:
            G = chain_graph(n,True)
            assert len({frozenset(e) for e,L in G}|{frozenset((0,1))})==len(G)+1
            assert matrix(G,"simple"+str(n))==[[a*4**n for a in row] for row in T]
    print("OK")

if __name__ == "__main__":
    main()
