from pysat.solvers import Solver
from itertools import combinations
def check(E):
    m=len(E)
    def sat(mask):
        with Solver(name='g4') as s:
            for i,j in combinations(range(m),2):
                if mask>>i&1 and mask>>j&1 and set(E[i])&set(E[j]):
                    s.add_clause([i+1,j+1])
                    s.add_clause([-i-1,-j-1])
            return s.solve()
    F=[]
    for mask in range(1<<m):
        if not sat(mask) and all(sat(mask^(1<<i)) for i in range(m) if mask>>i&1):
            F.append(tuple(i for i in range(m) if mask>>i&1))
    print(E,F)
    assert len(F)==3 and max(sum(i in f for f in F) for i in range(m))==2
check([(0,1),(0,2),(1,2),(0,3),(3,4),(3,5)])
check([(0,1),(0,1),(0,2),(1,3),(2,4),(2,5)])
