"""Check only the three averages and table in Section 4, not the graph proof.

Run with Python 3.10+ and assertions enabled. All arithmetic is exact.
For a primitive k-th root w the random nodes are distinct powers of w.
The monomials checked have total exponent zero, so fix u=1 by rotation.
Enumerate only v and zero, one or two other distinct nodes. The other slots
are irrelevant to each expectation. Equality is tested by taking the
remainder modulo the k-th cyclotomic polynomial. The universal proof for
all k is in the manuscript and does not depend on these finite tests.
"""
from itertools import permutations
from functools import lru_cache
from fractions import Fraction

def rem(a,b):
    a=a[:]; out=[0]*max(0,len(a)-len(b)+1)
    assert b[-1]==1
    for i in reversed(range(len(out))):
        c=a[i+len(b)-1]
        out[i]=c
        for j,t in enumerate(b): a[i+j]-=t*c
    return out, a[:len(b)-1]

@lru_cache(None)
def phi(k):
    f=[-1]+[0]*(k-1)+[1]
    for i in range(1,k):
        if k%i==0:
            f,r=rem(f,phi(i))
            assert not any(r)
    return f

def check(k,indices,terms,value):
    # Rotate u to 1 and average over all remaining ordered distinct nodes.
    # Each summand is given as (coefficient, exponent on v, shift from extra slots).
    count=0
    poly=[0]*k
    for args in permutations(range(1,k),indices):
        count+=1
        for sign,power,shift in terms:
            poly[(power*args[0]+shift(args))%k]+=sign
    target=Fraction(value)*count
    poly=[v*target.denominator for v in poly]
    poly[0]-=target.numerator
    assert not any(rem(poly,phi(k))[1]), (k,indices,value)
def run(k):
    p,q=k-1,k-2
    z=lambda a:0
    for j in [1,2]:
        check(k,1,[(2,0,z),(-1,j,z),(-1,-j,z)],Fraction(2*k,p))
    scale=Fraction(2*k,p*q)
    for power,coeffs in [(1,[(1,0),(1,1),(-1,-1),(-1,2)]),(2,[(1,0),(-2,1),(1,2)])]:
        check(k,1,[(s,j,z) for s,j in coeffs],scale*q/2)
        check(k,2,[(s,j,lambda a:-power*a[1]) for s,j in coeffs],-scale)
    check(k,1,[(s,j,lambda a:-a[0]) for s,j in coeffs],-q*scale)
    check(k,2,[(s,j,lambda a:-a[1]) for s,j in coeffs],scale/2)
    if k>3:check(k,3,[(s,j,lambda a:-a[1]-a[2]) for s,j in coeffs],0)
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for k in range(3,21):
        run(k)
    print("Table verified by polynomial reduction for k=3,...,20.")
