"""Two independent expansions of the shared-label moment on twisted ladders."""
from itertools import product, combinations
from collections import Counter
from b_four import local, contract

def independent():
    # Expand 15 factors (x_j-x_i) individually, without determinant permutations.
    factors=[pair for star in [(0,1,2),(3,4,5),(0,3,6),(1,4,7),(2,5,8)]
             for pair in combinations(star,2)]
    out=Counter()
    for bits in product((0,1),repeat=15):
        ex=[1]+[0]*8
        for pair,bit in zip(factors,bits):
            ex[pair[bit]]+=1
        if min(ex[0],ex[3])>=2 and all(ex[i]==2 for i in (1,2,4,5)):
            out[tuple(ex[6:])]+=(-1)**(15-sum(bits))
    return {k:v for k,v in out.items() if v}

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))

def main():
    T=independent()
    assert T==local(9)
    print("T",T)
    I=list(product(range(3),repeat=2))
    J=[[int((a,b)==(d,c)) for c,d in I] for a,b in I]
    D=[[sum(T.get((i,a,2-c),0)*T.get((2-i,b,2-d),0) for i in range(3))
        for c,d in I] for a,b in I]
    assert mul(J,D)==mul(D,J)
    B=mul(mul(D,D),J)
    assert tr(B)==contract(T,0)==164
    print("tr(D^2 J)",tr(B))
    W=B
    for n in range(1,44):
        if n in [3,5,7,11,41,43]:
            assert (tr(W)-164)%n==0
            print("p, trace, residue",n,tr(W),tr(W)%n)
        W=mul(W,B)
if __name__=="__main__":main()
