from design import *
from pysat.solvers import Solver
from pysat.formula import IDPool
import pysat
E,L,M,r=make()
X=sorted(L);U=[e for e in X if L[e]==P]
T=sorted(set(X)-set(U))
def find(word,fixed=True):
    n=len(word)
    I=IDPool()
    v=lambda t,e,i:I.id((t,e,i))
    s=Solver(name='g4')
    def diff(xs):
        for a,b in combinations(xs,2):s.add_clause([-a,-b])
    for t in range(n+1):
        es=U if t<n else X
        for e in es:
            domain=[E[e]] if t==0 else R if t<n else ['xyza'.index(c)+1 for c in L[e]]
            xs=[v(t,e,i) for i in range(1,5)]
            s.add_clause([v(t,e,i) for i in domain])
            diff(xs)
        for a in range(90):
            for i in range(1,5):diff([v(t,e,i) for e in es if a in e])
        if t>0:
            for e in U:
                i=word[t-1]
                x,y=v(t-1,e,i),v(t,e,i)
                s.add_clause([x,-y]);s.add_clause([-x,y])
    if fixed:
        for e in X:
            if set(e)&set(r):s.add_clause([-v(n,e,1)])
    if s.solve():
        m=set(s.get_model())
        for t in range(n+1):
            print(''.join(('01234' if t<n else '.xyza')[next(i for i in range(1,5) if v(t,e,i) in m)] if t==n or e in U else "." for e in X))
        return True
    s.delete()
print(pysat.__version__,r,len(E),len(U),len(T))
for w in product(R,repeat=3):
    if w[0]==w[1] or w[1]==w[2]:continue
    print(w)
    if find(w):break
