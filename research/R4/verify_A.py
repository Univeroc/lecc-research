from ortools.sat.python import cp_model as cp
from itertools import combinations,product
m=cp.CpModel()
# slots: 3 cut lists first (first entries name a failed rainbow), 6 internal
V=[m.NewIntVar(0,26,'v%d'%i) for i in range(27)]
for i in range(3):m.Add(V[3*i]==i)
for i in range(9):
    a,b,c=V[3*i:3*i+3]
    m.Add(b<c)
    if i<3:m.Add(a!=b);m.Add(a!=c)
    else:m.Add(a<b)
p=2
for i,v in enumerate(V):
    m.Add(v<=p+1)
    q=m.NewIntVar(2,26,'p%d'%i)
    m.AddMaxEquality(q,[v,p]);p=q
eq={}
def same(i,j):
    if j<i:return same(j,i)
    if (i,j) not in eq:
        b=m.NewBoolVar('e%d_%d'%(i,j))
        m.Add(V[i]==V[j]).OnlyEnforceIf(b);m.Add(V[i]!=V[j]).OnlyEnforceIf(b.Not())
        eq[i,j]=b
    return eq[i,j]
I=range(3)
C=list(product(I,repeat=3))
bad={t:m.NewBoolVar(str(t)) for t in C}
m.Add(bad[0,0,0]==1)
for x in C:
    m.AddBoolOr([bad[t] for t in C if any(t[i]==x[i] for i in I)])
    W=[]
    for t in C:
        for i,j in combinations(I,2):
            if x[i]!=t[i] and x[j]!=t[j]:
                w=m.NewBoolVar('w')
                m.AddImplication(w,bad[t]);m.AddImplication(w,same(i*3+t[i],j*3+t[j]).Not());W.append(w)
    m.AddBoolOr(W)
pairs=list(combinations(I,2))+list(combinations(range(3,6),2))+[(i,i+3) for i in I]
for a in product(I,repeat=6):
    y=[9+3*i+a[i] for i in range(6)]
    internal=[same(y[i],y[j]) for i,j in pairs]
    for t in C:
        m.AddBoolOr([bad[t].Not()]+internal+[same(y[i],3*(i%3)+t[i%3]) for i in range(6)])
s=cp.CpSolver();s.parameters.num_search_workers=6;s.parameters.max_time_in_seconds=180
status=s.Solve(m);print(s.ResponseStats())
if status in (cp.OPTIMAL,cp.FEASIBLE):print([s.Value(v) for v in V])
