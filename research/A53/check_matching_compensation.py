from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb

# The first nineteen edges form the support of colour 4.
E = "AU AV CU CV Uu Vv BR Bb DS Dd Rr Ss RS u0 v1 b2 d3 r4 s5 AB CD".split()
row = [1,2,2,1,3,3,1,2,1,2,2,2,3] + [1]*6 + [3,3]
T = [set((2,3))]*6 + [set((1,3))]*2 + [set((1,2))]*2
T += [{1,3},{1,2},{2,3}] + [{1,2}]*6 + [{1,2,3}]*2
H = [{0,2,4},{1,3,5},{0,1,6,7,19},{2,3,8,9,20},{6,8,10,11,12},
     {0,1,6,8,11,12,19},{2,3,6,8,10,12,20},{0,1,2,3,6,8,12,19,20}]
P = [s & set(range(19)) for s in H]
adj = [{j for j,f in enumerate(E) if set(e) & set(f)} for e in E]
V = set(''.join(E))
assert len(set(map(frozenset,E))) == len(E) == len(T) == len(row)
assert all(len(set(e))==2 for e in E)
assert all(row[i]!=row[j] for i in range(len(E)) for j in adj[i]-{i})
assert not any(len(set(''.join(c)))==3 for c in combinations(E,3))
assert all(len(T[i])+(i<19)==3 for i in range(len(E)))
assert all(len(adj[i])==2 for i in range(13,19))
print("vertices, edges, P sizes",len(V),len(E),list(map(len,P)))

# Check all claimed minimal obstructions and every maximal avoiding subset.
def colour(S,used):
    if not S:
        return used
    D = {i:T[i]-{used[j] for j in adj[i] if j in used} for i in S}
    i = min(S,key=lambda j:len(D[j]))
    for c in D[i]:
        result = colour(S-{i},used | {i:c})
        if result is not None:
            return result
    return None

def check(S):
    data = colour(S,{})
    if data is None:
        return False
    assert set(data)==S
    assert all(data[i] in T[i] and
               all(data[i]!=data[j] for j in (adj[i]&S)-{i}) for i in S)
    return True

for K in H:
    assert not check(K) and all(check(K-{e}) for e in K)
core = list(range(13))+[19,20]
def avoids(S):
    return all(not K<=S for K in H)
n = 0
for b in range(1<<len(core)):
    S = {j for i,j in enumerate(core) if (b>>i)&1}
    if avoids(S) and all(not avoids(S|{i}) for i in set(core)-S):
        assert check(S)
        n += 1
print("maximal avoiding subsets checked",n)

def mask(S):
    return sum(1<<i for i in S)
def bits(t):
    while t:
        b = t&-t
        yield b.bit_length()-1
        t ^= b

A = set(range(19))
closed = [mask(s&A) for s in adj[:19]]
p = list(map(mask,P))
def hood(t):
    s = 0
    for i in bits(t):
        s |= closed[i]
    return s

def experiment(w):
    assert len(w)==19 and all(t>0 for t in w[:13]) and min(w)>=0
    @cache
    def miss(t):
        if not t:
            return Q(1)
        v = hood(t)
        return sum((w[i]*miss(t&~closed[i]) for i in bits(v&~t) if w[i]),Q(0))/sum(w[i] for i in bits(v))
    # Independent cross-check via joint selection of an independent subset.
    @cache
    def take(t):
        if not t:
            return Q(1)
        if any(closed[i]&t != 1<<i for i in bits(t)):
            return Q(0)
        return sum((w[i]*take(t^(1<<i)) for i in bits(t)),Q(0))/sum(w[i] for i in bits(hood(t)))
    tab = [(-1)**t.bit_count()*take(t) for t in range(1<<13)]
    for i in range(13):
        for t in range(1<<13):
            if t&(1<<i):
                tab[t] += tab[t^(1<<i)]
    def joint(t):
        s = 0
        for j in bits(t):
            s |= p[j]
        assert miss(s)==tab[s]
        return miss(s)
    j = [joint(t) for t in range(256)]
    return j

def stats(j,m):
    a = [sum(j[t] for t in range(1<<m) if t.bit_count()==k) for k in range(m+1)]
    dist = [sum((-1)**(k-i)*comb(k,i)*a[k] for k in range(i,m+1)) for i in range(m+1)]
    q = [j[1<<i] for i in range(m)]
    pairs = sorted(((j[(1<<i)|(1<<k)],i,k) for i,k in combinations(range(m),2)),reverse=True)
    cc = list(range(m))
    tree = []
    for r,i,k in pairs:
        if cc[i]!=cc[k]:
            tree.append((i,k,r))
            cc = [c if c!=cc[k] else cc[i] for c in cc]
    h = sum(r for i,k,r in tree)
    assert len(tree)==m-1 and sum(dist)==1 and min(dist)>=0
    assert sum(i*r for i,r in enumerate(dist))==a[1]==sum(q)
    assert dist[0]==1-a[1]+sum((i-1)*dist[i] for i in range(2,m+1))
    assert dist[0]>=1-a[1]+h
    print("m",m,"q",q,"mean",a[1],"tree",tree,"upper",a[1]-h,"all",dist[0])
    return q,a[1],a[1]-h,dist[0]

j0 = experiment([1]*19)
q5,s5,b5,p5 = stats(j0,5)
assert (s5,b5,p5)==(Q(421,420),Q(63,80),Q(1513751,4656960))
assert j0[5]==Q(65,1008) and 1-s5+j0[5]==Q(313,5040)
q8,s8,b8,p8 = stats(j0,8)
assert (s8,b8,p8)==(Q(44,35),Q(4463,5040),Q(49201,158760))
q1,s1,b1,p1 = stats(experiment([1]*13+[0]*6),8)
assert s1==Q(683,840) and max(q1)==Q(1,6)
w = [1]*4+[2,2,1,2,1,2,1,1,2]+[0]*6
q2,s2,b2,p2 = stats(experiment(w),8)
assert s2==Q(23,30) and max(q2)==Q(11,100)<Q(1,8)
theta = Q(49,103)
assert theta*s8+(1-theta)*s2==1
assert theta*(s8-b8)==Q(13111,74160)
assert b8**18<Q(1,8)<=b8**17
wchain = [1]*4+[22,22,1,22,1,22,1,1,66]+[1]*6
qc,sc,bc,pc = stats(experiment(wchain),8)
assert sc==Q(2212469099,7681149000)>Q(1,4)
assert bc==Q(100877236849,430144344000)<Q(47,200)<Q(1,4)

M = {0,5,7,10}
for x,expected,grey in [(None,{3},2),(2,{5},1),(15,{2,5},1),(1,set(),None)]:
    if x is not None:
        M = (M-adj[x])|{x}
    assert all(adj[i]&M=={i} for i in M)
    assert {i for i,S in enumerate(P) if not M&S}==expected
    assert all(grey in H[i] for i in expected)
    assert check(set(range(21))-M-{grey})
    print("swap",sorted(M),"miss",sorted(expected),"grey",grey)

# Six-candidate refinement. List all nonsingleton sets in descending size,
# then ascending mask. Renumber the candidates of the first largest set.
def profiles(left,heads=()):
    pool = [i for i,d in enumerate(left) if d]
    yield heads+tuple(1<<i for i,d in enumerate(left) for _ in range(d))
    top = heads[-1].bit_count() if heads else 4
    for h in range(2,top+1):
        for subset in (combinations(pool,h) if heads else [range(h)]):
            z = mask(subset)
            if heads and h==top and z<heads[-1]:
                continue
            if any((z&y).bit_count()>2 for y in heads):
                continue
            r = list(left)
            for i in subset:
                r[i] -= 1
            yield from profiles(r,heads+(z,))

def upper(H, target=63):
    @cache
    def B(s):
        if not s:
            return Q(1)
        live = [z for z in H if z&s]
        return sum((B(s&~z) for z in live),Q(0))/(s.bit_count()+len(live))
    return B(target)

count = calls = 0
best = Q(0)
for H0 in profiles([2]*6):
    count += 1
    if sum(z.bit_count()==4 for z in H0)>=2:
        # At least one singleton was padded. Keep all possibilities.
        variants = {H0[:i]+H0[i+1:] for i,z in enumerate(H0) if z.bit_count()==1}
    else:
        variants = {H0}
    for h in variants:
        calls += 1
        best = max(best,upper(h))
assert count==2468 and best==Q(187,1260)
print("six profiles, tested, bound",count,calls,best)

u = [Q(1),Q(2,3),Q(1,2),Q(13,36),Q(2,7),Q(2,9),Q(1,6)]
for n in range(7,11):
    u.append(max(2*u[n-h]/(h+2) for h in range(1,5)))
assert u[7:]==[Q(13,108),Q(2,21),Q(2,27),Q(1,18)]
for h in range(1,5):
    assert 270*u[6-h] <= 41+19*h+18*(h==4)
assert upper((15,3,4),15)==Q(67,280)
assert upper((15,1,2,4),15)==Q(15,64)
for h in range(1,4):
    assert 42*u[4-h]<=11+5*h+2*(h==3)
v,r=Q(17,144),Q(169,3024)
for h in range(1,4):
    assert {1:u[6],2:Q(5,24),3:u[4]}[h]<=v+r*h
for j in range(3):
    assert (14-4*j)*r+j*(u[3]-v)<=7*v
assert 3*(u[3]-v)+max(2*(u[6]-v),Q(5,24)-v)==7*v
b = {3:Q(1,3),4:Q(11,42),5:Q(25,126),6:Q(41,270),7:v,8:u[8]}
for sizes in [(3,5,6,6,6),(4,5,5,6,6),(5,6,6,6,6,6),(3,3,7,7,8),(6,)*6,(7,)*8]:
    slack = 1-sum(b[s] for s in sizes)
    print("slack",sizes,slack)
    assert slack>0
from itertools import combinations_with_replacement
assert j0[3]==Q(5,336)
assert 1-Q(1,3)-Q(5,24)-3*Q(41,270)==Q(1,360)
assert 1-Q(2,7)-2*Q(5,24)-2*best==Q(1,1260)
sizes = [v for v in combinations_with_replacement(range(3,9),5) if v[0]<5<=v[-1]]
assert len(sizes)==190
for cap,number in [(Q(41,270),99),(best,98)]:
    b[6]=cap
    todo=[v for v in sizes if sum(b[x] for x in v)>=1]
    assert len(todo)==number
    print("mixed size patterns",len(sizes),"unresolved by sum",number)
    front=[v for v in todo if not any(v!=y and all(r<=s for r,s in zip(v,y)) for y in todo)]
    print("maximal unresolved",front)
print("OK")
