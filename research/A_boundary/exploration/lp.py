from iter import *
import pickle
from ortools.linear_solver import pywraplp
def solve(Z):
    s=pywraplp.Solver.CreateSolver('GLOP')
    w=[s.NumVar(0,1,'') for i in range(27)]
    y=s.NumVar(0,1,'y')
    s.Add(sum(w)==1)
    for m in Z:s.Add(sum(w[i] for i in range(27) if m>>i&1)>=y)
    s.Maximize(y);s.Solve()
    return y.solution_value(),[round(x.solution_value(),3) for x in w]
if __name__=='__main__':
 z=pickle.load(open('store4','rb'))
 for c,R in z.items():
    Z=mins(R+tab[c])
    r,v=solve(Z)
    print(c,len(R),len(Z),round(r,4),min(t.bit_count() for t in R),v if r<=.50001 else '')
