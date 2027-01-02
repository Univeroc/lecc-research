from ortools.sat.python import cp_model as cp
from itertools import combinations,permutations
def test(rows,groups,no_cut=False,extra=False):
    m=cp.CpModel(); I=range(4); r=max(rows)+1
    a=[[m.NewIntVar(0,15,f'{i}-{j}') for j in I] for i in range(r)]
    for i in range(r):m.Add(a[i][0]==i)
    for j in I:m.AddAllDifferent([a[i][j] for i in range(r)])
    def same(x,y):
        b=m.NewBoolVar('')
        m.Add(x==y).OnlyEnforceIf(b);m.Add(x!=y).OnlyEnforceIf(b.Not())
        return b
    if no_cut:
        for i,j in combinations(range(r),2):
            for u in I:
                m.Add(sum(same(a[i][u],v) for v in a[i]+a[j])<=3)
    if extra:
        m.AddMaxEquality(m.NewIntVar(r,15,''),sum(a,[]))
        if r==4:
            if r==4:
                m.AddBoolOr([same(y,4) for y in sum(a,[])])

            m.AddMaxEquality(m.NewIntVar(5,15,''),sum(a,[]))
    for perm in permutations(I,len(rows)):
        m.AddBoolOr([same(a[rows[i]][perm[i]],a[rows[j]][perm[j]]) for i,j in combinations(range(len(rows)),2) if groups[i]==groups[j]])
    s=cp.CpSolver();s.parameters.num_search_workers=1
    status=s.Solve(m)
    print(rows,groups,no_cut,extra,s.StatusName(status))
    if status==cp.OPTIMAL:print([[s.Value(y) for y in x] for x in a])
test([0,1,2],[0]*3,extra=True)
for args in [([0,0,0,1],[0,1,2,0]),([0,0,1,1],[0,1,0,1]),([0,0,1,2],[0,1,0,1]),([0,0,1,2],[0,1,0,0]),([0,1,2,3],[0,0,1,1]),([0,1,2,3],[0,0,0,1]),([0,1,2,3],[0]*4)]:
    test(*args,no_cut=True,extra=(args[1]==[0]*4))

