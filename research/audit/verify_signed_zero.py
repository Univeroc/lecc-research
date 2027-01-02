"""Algebra tests of the two specializations in LECC_SIGNED_CHARACTERISTIC_ZERO.

Pure Python. Tests are on signed, artificial row records with cancelling
one-slot marginals, not on conjectural graphs or a list-colouring solver.
Run python -X utf8 audit/verify_signed_zero.py
"""
from itertools import combinations, permutations
from fractions import Fraction as Q
from math import prod, factorial
from random import Random

def require(ok,*detail):
    if not ok:
        raise AssertionError(detail)

def sym(A,z):
    return tuple(sum(prod(z[i] for i in I) for I in combinations(A,n))
                 for n in range(1,4))

def cubic(k,rng):
    n=2*k+1
    A,B=(rng.sample(range(n),k) for _ in range(2))
    rows=[rng.choices(range(n),k=3*k) for _ in range(k)]
    z=[rng.randrange(-8,9) for _ in range(n)]
    x,y,w=sym(A,z)
    m,o,l=sym(B,z)
    X,Y,_=zip(*(sym(M,z) for M in rows))
    h=[a*a-b for a,b in zip(X,Y)]
    H,U=sum(h),sum(X)
    U2=sum(z[i]**2 for M in rows for i in M)
    alpha=[a-Q(U,k) for a in X]
    A2=[sum(z[i]**2 for i in M)-Q(U2,k) for M in rows]
    H0=sum(t*t for t in alpha)
    p,q=k-1,k-2
    nu,R,R2,T,D,L,Quad,old=0,0,0,0,0,0,0,0
    for i in range(k):
        for sign,j in [(1,i),(-1,(i+1)%k)]:
            eq=i==j
            nu+=sign*eq
            a,b=alpha[i],alpha[j]
            T+=sign*eq*X[i]
            R+=sign*eq*k*a
            R2+=sign*eq*k*A2[i]
            D-=sign*p*k*(A2[i]*b-A2[j]*a)
            L-=sign*p*(a-b)*(H0+k*a*b)
            Quad+=sign*p*(2*p*a*b-eq*(k*a*a+H0))
            old+=sign*(-H*(X[i]-X[j])-k*(h[i]*X[j]-h[j]*X[i])
                       +(x-m)*(p*X[i]*X[j]+eq*(U*X[i]-k*Y[i]-H)))
    pair=q*(y*m-x*o)-k*(w-l)
    lhs=2*(p*old+(y-o)*(U*nu-k*T)+nu*pair)
    rhs=2*nu*pair-2*(y-o)*R+p*(x-m)*R2+(x-m)*Quad+L+D
    require(lhs==rhs,k,'cubic',lhs,rhs)
    return int(D!=0)

def field(k):
    for p in range(1+(k-1)*100,20000,k-1):
        if any(p%d==0 for d in range(2,int(p**.5)+1)): continue
        roots=[i for i in range(1,p) if pow(i,k-1,p)==1]
        if len(roots)==k-1:
            return p,roots

def node(k,rng):
    # Average the constant terms before splitting by zero-node cases.
    # First two powers suffice: W has order 0, first marker order >=0,
    # second marker order >=-1. Obtain marker coefficients by evaluating
    # the normalized negative derivative at each node, using the polynomial
    # X^k-rho^(k-1)X. All arithmetic is exact in a small prime field.
    mod,roots=field(k)
    def inv(x):return pow(x,-1,mod)
    p,q=k-1,k-2
    n=k+3
    z=rng.sample(range(1,mod),n)
    A,B=(rng.sample(range(n),k) for _ in range(2))
    rows=[rng.choices(range(n),k=2*k) for _ in range(k)]
    X=[sum(z[i] for i in M)%mod for M in rows]
    U=sum(X)
    W=[inv(prod(z[i] for i in M)%mod) for M in rows]
    def tab(M):
        poly=[1]
        for i in M:
            poly=[u-z[i]*v for u,v in zip([0]+poly,poly+[0])]
        s=poly[0]
        T={0:(-poly[1],0)}
        S={0:(0,0)}
        for a in roots:
            # Interpolation numerator s*(rho^p-X^p), second value X.
            T[a]=(0,p*s*pow(a,p-1,mod)*inv(p)%mod)
            S[a]=((a-pow(a,k,mod)*inv(p))%mod, -poly[k-1]*pow(a,k-1,mod)*inv(p)%mod)
        return T,S
    TA,SA=tab(A)
    TB,SB=tab(B)
    labels=[(i,j,sg) for i in range(k) for j,sg in [(i,1),((i+1)%k,-1)]]
    raw=0
    inverse={0:0,**{a:inv(a) for a in roots}}
    for rank in permutations([0]+roots):
        h=rank.index(0)
        s1=sum(x*inverse[u] for x,u in zip(X,rank))%mod
        w=0
        for i,j,sg in labels:
            a,b=rank[i],rank[j]
            t,t1=TA[a]; v,v1=SB[b]
            f,f1=SA[a]; g,g1=TB[b]
            w+=sg*((t*v-f*g)*s1+t*v1+t1*v-f*g1-f1*g)
        raw=(raw+W[h]*w)%mod
    raw=raw*p*(-1)**k*inv(factorial(p))%mod
    c=sum(sg*W[i] for i,j,sg in labels if i==j)
    J=sum(sg*(p*sum(W)-k*W[i]) for i,j,sg in labels if i==j)
    T=sum(sg*W[i]*(k*X[i]-U) for i,j,sg in labels if i==j)
    E=c*sum(z[i] for i in B)+T-p*sum(sg*W[i]*X[j] for i,j,sg in labels)
    F=c*sum(z[i] for i in A)+T-p*sum(sg*W[j]*X[i] for i,j,sg in labels)
    def term(M,C):
        return prod(z[i] for i in M)*(J-sum(inv(z[i]) for i in M)*C)%mod
    tgt=(term(A,E)-term(B,F))%mod
    require(raw==tgt,k,'node',raw,tgt)
    return int(raw!=0)

def pairs(k,rng):
    z=[Q(rng.randrange(1,19),rng.randrange(1,15)) for _ in range(k+2)]
    R=Q(rng.randrange(-9,10))
    for r in [1,2]:
        H=z[:k-r]
        A=H+z[k-r:k]; B=H+z[k:k+r]
        P=prod(A)/prod(H); U=prod(B)/prod(H)
        Y=sum(1/v for v in H)
        V=sum(H)+R
        def val(a,b):return prod(a)*(k*(k-2)-sum(1/v for v in a)*(sum(b)+R))
        left=(val(A,B)-val(B,A))/prod(H)
        if r==1:
            right=(P-U)*((k-1)**2-Y*V)
        else:
            right=(P-U)*(k*(k-2)-Y*V)+sum(A[-2:])*(U*Y-V)+sum(B[-2:])*(V-P*Y)
        require(left==right,'pair',k,r)

if __name__=='__main__':
    rng=Random(4854)
    for k in range(3,17):
        cases=sum(cubic(k,rng) for _ in range(12))
        for _ in range(15):pairs(k,rng)
        print('k',k,'cubic 12 incl. skew nonzero',cases,'pair 30 OK')
    for k in range(3,9):
        n=4 if k<=7 else 2
        nz=sum(node(k,rng) for _ in range(n))
        print('k',k,'node',n,'nonzero',nz,'OK')
