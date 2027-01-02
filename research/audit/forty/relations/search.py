from itertools import combinations,product
from pysat.solvers import Solver
def run(E,k,u,v,limit):
    # colours 0..k, omitted k on left, k-1 on right
    m=len(E)
    def x(i,c):return i*(k+1)+c+1
    def one(s,V):
        s.add_clause(V)
        for a,b in combinations(V,2):s.add_clause([-a,-b])
    with Solver(name='g4') as candidate,Solver(name='g4') as real:
        for i in range(m+2):
            one(real,[x(i,c) for c in range(k+1)])
            if i<m:one(candidate,[x(i,c) for c in range(k+1)])
        F=E+[(u,-1),(v,-2)]
        for i,j in combinations(range(m+2),2):
            if set(F[i])&set(F[j]):
                for c in range(k+1):real.add_clause([-x(i,c),-x(j,c)])
        real.add_clause([-x(m,k)])
        real.add_clause([-x(m+1,k-1)])
        for c in range(k-1):real.add_clause([-x(m,c),-x(m+1,c)])
        real.add_clause([-x(m,k-1),-x(m+1,k)])
        for n in range(limit):
            candidate.conf_budget(5000)
            ans=candidate.solve_limited()
            if ans is None:return 'open',n
            if not ans:return 'excluded',n
            forbidden=[a for a in candidate.get_model() if a>0]
            assert len(forbidden)==m
            if not real.solve([-a for a in forbidden]):return 'candidate',forbidden
            sol=[a for a in real.get_model() if 0<a<=m*(k+1)]
            assert len(sol)==m
            candidate.add_clause(sol)
        return 'open',limit
def examples():
    # K3,3 with one left vertex replaced by triangle
    H=[(0,1),(1,2),(2,0),(0,3),(1,4),(2,5)]+list(product((6,7),(3,4,5)))
    for i in (0,3,6):
        yield 'G8-'+str(i),H[:i]+H[i+1:],3,*H[i]
    # odd ladder with antipodal chords on 8-cycle
    for n in (8,12,16):
        H=[(i,(i+1)%n) for i in range(n)]+[(i,i+n//2) for i in range(n//2)]
        for i in (0,n):
            yield 'M'+str(n)+'-'+str(i),H[:i]+H[i+1:],3,*H[i]
if __name__=='__main__':
    for name,E,k,u,v in examples():
        print(name,run(E,k,u,v,3000),flush=True)
