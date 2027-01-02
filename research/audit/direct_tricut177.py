from itertools import product
from direct_allrow_verify import E,L,N,M,solve
for v in '0123456789':
    J=[i for i,e in enumerate(E) if v in e]
    P=list(solve([s if i not in J else {9+i} for i,s in enumerate(L)]))
    failed=[w for w in product(range(6),repeat=3) if not any(all(all(c[j]!=a for j in N[i] if j not in J) for i,a in zip(J,w)) for c in P)]
    def block(I):
        B=list(I)
        return all(any(len(L[i]-{w[t] for t,j in enumerate(B) if j in N[i]})==1 for i in range(15) if i not in I and i not in J) for w in product(*(L[j] for j in B)))
    print(v,J,[block(I) for I in M],len(P),len(failed))
    assert not failed
    if v=='1':
        assert J==[0,3,4] and len(P)==614
        assert [block(I) for I in M]==[True,False,True]
        assert 3 in M[1]
from itertools import combinations
for cut in combinations(E,2):
    V={'0'}
    for _ in range(9):
        for e in E:
            if e not in cut and V.intersection(e):V.update(e)
    assert len(V)==10
print('verified')
