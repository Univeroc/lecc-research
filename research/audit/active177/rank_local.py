"""Verify a graph with both affine and ordinary rational gaps 3."""
from rank_verify import *
from check_signed_pairs import pivots
from itertools import product

L=[(0, 2), (0, 5), (0, 8), (0, 13), (1, 3), (1, 4), (1, 8), (1, 10), (2, 4), (2, 7), (2, 12), (3, 7), (3, 12), (3, 13), (4, 5), (4, 10), (5, 9), (5, 10), (6, 7), (6, 9), (6, 12), (6, 13), (7, 11), (8, 9), (8, 11), (9, 10), (11, 12), (11, 13)]
m=(0, 6, 12, 14, 18, 25, 27)
def basis_local(rows,p):
    # Reduction over Z_(p). Pick a unit after rescaling the entire row.
    def val(t):
        s=0
        while t%p==0:
            s+=1
            t//=p
        return s
    def v(a):return val(a.numerator)-val(a.denominator)
    D={}
    for x in rows:
        y=rem(x,D)
        if any(y):
            j=min((a for a in range(len(y)) if y[a]),key=lambda a:v(y[a]))
            D[j]=tuple(z/y[j] for z in y)
            require(all(z.denominator%p for z in D[j]),'row regular')
    return D
def mod3(x):return tuple((u.numerator*pow(u.denominator,-1,3))%3 for u in x)
def test_local(L,m):
    k,F,N,R,C,w=data(L,both=True)
    J=[t for t in R if N[t[0]][t[1]]%3]
    D=basis_local(N,3)
    Z={t:tuple(-a/N[t[0]][t[1]] for a in rem(R[t],D))for t in J}
    h=Z[J[0]]
    d=len(basis(Z.values()))
    a=len(basis(tuple(x-y for x,y in zip(z,h))for z in Z.values()))
    print('F',len(F),'active_rows',len(w),'M_weight',w[m],'rank_nu',len(D),'rank_nu_mod3',len(pivots(N,3)[0]),'J',len(J),'d',d,'affine',a)
    require(d==a==3 and w[m] and subtree(len(L),J,m) is not None,'critical')
    require(len(D)==rank(N),'rational rank')
    A=[t for t in J if all(u in m for u in t)]
    alpha=max(r for r in range(8) if any(all(t not in A for t in combinations(s,2)) for s in combinations(m,r)))
    print('M-links',A,'alpha',alpha)
    require(alpha<4,'independence criterion')
    H=[e for j,e in enumerate(L)if j not in m]
    res=sum(s for s,_ in colorings(H,stars(H)))
    require(abs(res)==abs(w[m]),'residual')
    print('residual',res)
    cols=pivots([mod3(z)for z in Z.values()],3)[1]
    B={e:tuple(mod3(z)[j]for j in cols)for e,z in Z.items()}
    hh=B[J[0]]
    print('d_mod',len(cols),'aff_mod',len(pivots([[x-y for x,y in zip(z,hh)] for z in B.values()],3)[0]),'labels',Counter(B.values()))
    sep=[u for u in product(range(3),repeat=len(cols)) if not subtree(len(L),[e for e,y in B.items()if sum(a*b for a,b in zip(u,y))%3],m)]
    print('disconnecting functionals',sep,'rank',len(pivots(sep,3)[0]))
    print('disconnecting labels',[z for z in set(B.values())if not subtree(len(L),[e for e,y in B.items()if y!=z],m)])
if __name__=='__main__':test_local(L,m)
