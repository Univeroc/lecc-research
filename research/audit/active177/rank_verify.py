"""Exact verifier using both enumerators from audit/check_signed_pairs.py."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_signed_common_row import data,rank,subtree
from check_signed_pairs import colorings,stars,require

E=[tuple(map(int,t)) for t in '01 03 05 09 13 16 17 24 25 28 29 34 35 45 48 67 68 69 78 79'.split()]
M=(0,7,12,16,19)
T=[(0,16),(0,17),(0,19),(7,16),(12,17)]

def rem(x,D):
    x=tuple(map(Q,x))
    for i,row in D.items():
        a=x[i]
        if a:x=tuple(u-a*v for u,v in zip(x,row))
    return x
def normal(x):
    lead=next((u for u in x if u),None)
    return tuple(u/lead for u in x) if lead else tuple(x)
def basis(rows):
    D={}
    for x in rows:
        y=normal(rem(x,D))
        if any(y):D[next(i for i,u in enumerate(y) if u)]=y
    return D
def test(E,M,T):
    m=len(E)
    k,F,N,R,C,w=data(E,both=True)
    require(k==4,'degree')
    require(M in w,'nonzero row')
    L=[t for t in R if N[t[0]][t[1]]%3]
    require(all(t in L for t in T),'all eligible')
    require(subtree(m,T,M) is not None,'connected')
    n=rank(N)
    d=rank(N+[R[t] for t in T])-n
    v=[[Q(-u,N[i][j]) for u in R[i,j]] for i,j in T]
    a=rank(N+[[x-y for x,y in zip(row,v[0])] for row in v[1:]])-n
    require(d==3 and a<=2,'critical affine test')
    H=[e for j,e in enumerate(E) if j not in M]
    res=sum(s for s,_ in colorings(H,stars(H)))
    require(abs(res)==abs(w[M]),'residual')
    print('n',m//2,'k',k,'F',len(F),'C',sum(s for s,_ in F),'rank_nu',n,'active_rows',len(w),'links',len(L))
    print('row',M,'w',w[M],'residual',res,'T',T,'nu',[N[i][j] for i,j in T],'d',d,'affine',a)
    # Every successful old tree is contained in the closure of a subset
    # of at most two nonzero residual directions of eligible links.
    D=basis(N)
    require(len(D)==n,'second elimination')
    Z={t:normal(rem(R[t],D)) for t in L}
    W=sorted(set(y for y in Z.values() if any(y)))
    sizes=Counter()
    for r in range(3):
        for U in combinations(W,r):
            A=basis(U)
            J=[e for e,x in Z.items() if not any(rem(x,A))]
            sizes[r]+=1
            require(rank(N+[R[e] for e in J])-n<=2,'closure rank')
            require(not any(subtree(m,J,P) is not None for P in w),'older tree found')
    print('eligible_rows',sum(subtree(m,L,P) is not None for P in w),'directions',len(W),'tests_by_size',dict(sizes),'old_tree_found',False)
if __name__=='__main__':test(E,M,T)
