"""Dvorak Theorem 5 on line graphs of simple cubic graphs. Standard library only."""
from itertools import permutations
from functools import lru_cache
from graph import E

def matrix(edges):
    n=len(edges)
    vertices=sorted(set().union(*edges))
    stars=[[i for i,e in enumerate(edges) if v in e] for v in vertices]
    assert all(len(s)==3 for s in stars)
    # Each vertex contributes a Vandermonde determinant, up to a global sign.
    @lru_cache(None)
    def coeff(k,rem):
        if k==len(stars): return int(not any(rem))
        star=stars[k]
        total=0
        for p in permutations(range(3)):
            r=list(rem)
            for i,b in zip(star,p):
                r[i]-=b
                if r[i]<0 or (edges[i][1]==vertices[k] and r[i]): break
            else:
                sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
                total+=sign*coeff(k+1,tuple(r))
        return total
    assert all(i<j for i,j in edges)
    return [[coeff(0,tuple(2-(k==i)+(k==j) for k in range(n))) for j in range(n)] for i in range(n)]

def run(name,edges):
    A=matrix(edges)
    n=len(A)
    good=[s for s in range(1,2**n) if all(sum(x for j,x in enumerate(row) if s>>j&1)==0 for row in A)]
    print(name,'nonzero entries',sum(bool(x) for row in A for x in row),'supports',len(good),good[:20])
    if name=='G8':
        assert all(s in good for s in [7,56,73,146,292,1792,2688,3136,3584,4032])
    return A

if __name__=='__main__':
    run('K33',[(i,j) for i in range(3) for j in range(3,6)])
    run('G8',E)
    for v in [0,2]:
        neighbours=sorted(j if i==v else i for i,j in E if v in (i,j))
        run('truncate '+str(v),[e for e in E if v not in e]+list(zip(neighbours,range(8,11)))+[(8,9),(8,10),(9,10)])
