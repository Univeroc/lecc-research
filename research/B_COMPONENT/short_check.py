# Python 3.11.1. 0=a, (1,2)=P1, (3,4)=P2.
from itertools import combinations, permutations, product

palette = frozenset(range(5))
lists = [frozenset(x) for x in combinations(sorted(palette), 3)]
pairs = [frozenset(x) for x in combinations(sorted(palette), 2)]
leaves = [x for x in pairs if 0 not in x]

def sets(*words):
    return tuple(frozenset(map(int, w)) for w in words)

def signature(assignment):
    return tuple(sum(c in l for l in assignment) for c in range(5))

def star_ok(assignment, blockers):
    residual = tuple(l - t for l, t in zip(assignment, blockers))
    return any(all(c in l for c, l in zip(cs, residual))
               for cs in permutations(range(5), 3))

def show(ls):
    return ' '.join(''.join(map(str, sorted(l))) for l in ls)

old = sets("012", "034", "123")
all_states = list(product(leaves, leaves, pairs))
bad = [s for s in all_states if not star_ok(old, s)]
assert len(all_states) == 360 and len(bad) == 16
print("bad boundary states:", len(bad))
for i, s in enumerate(bad):
    print(i, show(s))
avoid_full = [s for s in bad if s[:2] != sets("12", "34")]
for assignment in (sets('123','134','123'), sets('123','234','123'),
                   sets('124','234','123'), sets('124','134','123')):
    print("target", show(assignment), "positive on",
          [show(s) for s in avoid_full if star_ok(assignment, s)])

fixture = [sets(t, "34", p)
           for t, p in [("13", "13"), ("14", "13"), ("23", "23"), ("24", "23")]]
dominators = [l for l in product(lists, repeat=3)
              if all(not star_ok(l, s) for s in fixture)]
assert {show(l) for l in dominators} == {
    "012 034 123", "012 034 012", "012 034 013", "012 034 023"}
for l in dominators:
    counts = (12,22,22,21,13)
    after = [s + d - e for s,d,e in zip(counts, signature(l), signature(old))]
    delta = sum(t*t-s*s for t,s in zip(after,counts))
    assert delta <= 0 and min(after)>0
    print('fixture', show(l), signature(l), 'potential change', delta)
for l in (sets("123","034","123"), sets("124","034","123"),
          sets("012","134","123"), sets("012","234","123")):
    assert any(star_ok(l,s) for s in fixture)
print("four single-edge modifications have local extensions")

# Independent truth-table check of the three-edge-path replacement.
# In the old exterior, fix y's old color beta as the only option,
# x has alpha != beta, and a leaf is blocked entirely or not specified.
# 'not specified' uses an empty blocker set and is the weakest case.
P1, P2, P3 = {1,2}, {3,4}, {5,6}
new_conflicts = 0
for tu, tw in product(sorted(P1 | P3), repeat=2):
    z = min(P1 - {tw})
    for alpha, beta in [(3,4),(4,3)]:
        for A,B in [(P1,set()),(set(),P3)]:
            e1 = (P1 | {3}) - A - {alpha}
            e3 = (P3 | {z}) - B
            y = {z,4,tw} - {alpha,tw}
            for c1,c2,c3,cy in product(e1,{3,4,z},e3,y):
                new_conflicts += (c1 != c2 and
                    len({c2,c3,cy}) == 3 and c1 != alpha and c2 != alpha)
assert new_conflicts == 0
print("three-edge certificate: 16 third-colour pairs, two orders, two blocking sides")

# Explicit example. Inner vertices oxypqjtsuv and outer 0..9.
inner = 'ox oy oj xp pq qj xt js yu yv'.split()
ilists = '012 034 123 123 123 123 234 123 123 124'.split()
rays = [v+str(i) for i,v in enumerate('spvtusvtqu')]
outer = [str(i)+str((i+1)%10) for i in range(10)]
edges = inner + rays + outer
# Three explicit strings give a free solution in the order above.
plain = '1323132112' + '3213223123' + '1321312312'
frozen = '1311122232' + '04'*5
tabs = sets(*(ilists + ['123']*10 + ['04'+c for c in plain[-10:]]))
assert len(edges)==len(plain)==len(tabs)==30
assert len(set(map(frozenset,edges)))==30 and all(u!=v for u,v in edges)
assert all(len(t)==3 for t in tabs)
assert signature(tabs)==counts
vs=sorted(set(''.join(edges)))
assert len(vs)==20 and all(sum(x in e for e in edges)==3 for x in vs)
def proper(cols):
    used = {v:set() for v in vs}
    for e,t,c in zip(edges,tabs,cols):
        if c is None: continue
        if c not in t or any(c in used[v] for v in e): return False
        for v in e: used[v].add(c)
    return True
assert proper(list(map(int,plain)))
assert proper([None]*10+list(map(int,frozen)))
observed = set()
for t in product(*tabs[3:10]):
    trial=[None]*3+list(t)+list(map(int,frozen))
    if proper(trial):
        observed.add(tuple(frozenset(c for e,c in zip(edges,trial)
                                     if v in e and c is not None) for v in 'xyj'))
assert observed == set(fixture)
print('free solution, frozen states, supports:', plain, len(observed), signature(tabs))
# Check connectedness and absence of forbidden cuts by bit masks.
masks = [sum(1<<vs.index(v) for v in e) for e in edges]
seen=0
for part in range(1,1<<(len(vs)-1)):
    size=part.bit_count()
    cut=sum((part&m).bit_count()==1 for m in masks)
    assert cut>0
    assert not (3<=size<=17 and size%2==1 and cut==3)
    seen+=1
print('nonempty proper cuts up to complement:',seen)

