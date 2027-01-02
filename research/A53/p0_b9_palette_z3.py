"""Independent row test using Boolean indicators for the first and second copy and all allocations."""
from itertools import combinations, product, permutations
import z3

P = set("xyz")
A = "abc"
rows = range(3)
T = [set(t) for t in combinations("xyzabc",3) if set(t)!=P]
s = z3.SolverFor("QF_FD")
s.set(timeout=45000)
m = {(i,j,t):z3.Bool(f"m_{i}_{j}_{t}") for i in rows for j in range(len(T)) for t in (0,1)}
# No marked list can occur 3 times in one row since every deficit is at most 2.
for i,j,t in m:
    if t: s.add(z3.Implies(m[i,j,1],m[i,j,0]))
def terms(cond):
    return [(n,1) for (i,j,t),n in m.items() if cond(i,T[j])]
def need(cond):
    s.add(z3.Or([n for n,_ in terms(cond)]))
for i,c in product(rows, "xyz"):
    if (i,c)!=(0,"z"):
        need(lambda r,L: r==i and c not in L)
for a in A:
    s.add(z3.PbEq(terms(lambda r,L: a in L),3))
    for b in set("xyzabc")-{a}:
        need(lambda r,L: a in L and b in L)
checks = 0
for v in permutations("xyz"):
    if v[0]=='z':
        continue
    for owners in product(rows,repeat=3):
        # A colour owned by a row may repair arbitrarily many of its matching edges.
        need(lambda i,L: v[i] not in L and all(q not in L or owner!=i
              for q,owner in zip(A,owners)))
        checks+=1
print("allocations",checks)
result = s.check()
print(result)
if result!=z3.unsat:
    raise RuntimeError("Unexpected result")
