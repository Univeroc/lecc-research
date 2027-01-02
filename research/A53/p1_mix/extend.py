"""When all greedy tests fail, try a list-independent extension of the witness."""
from itertools import combinations
def mono(S,d,adj):
    # Integer polynomial product over unordered adjacent pairs, truncated.
    # Base 4 is sufficient for exponents <=2.
    if sum(d[i]-1 for i in S)<sum(len(adj[i]&S) for i in S)//2:return
    D={0:1}
    for i,j in combinations(sorted(S),2):
        if i not in adj[j]:continue
        D2={}
        for z,v in D.items():
            for k,s in [(i,1),(j,-1)]:
                if ((z>>(2*k))&3)+1<d[k]:
                    w=z+(1<<(2*k))
                    D2[w]=D2.get(w,0)+s*v
        D={z:v for z,v in D2.items() if v}
        if not D:return
    return min(D)
def improve(E,D,pf,U,Y):
    m=len(E)
    adj=[{j for j in range(m) if j!=i and set(E[i])&set(E[j])} for i in range(m)]
    T={i for i in range(m) if pf[i]==8}
    d=[3-x.bit_count() for x in D]
    for e in range(m):
        if e in T or d[e]==0:continue
        # Keep T outside R frozen. Recolor R and add e. Witness size grows by one.
        for k in range(len(T)+1):
            for subset in combinations(sorted(T),k):
                R=set(subset)|{e}
                K=set().union(*(adj[i] for i in R))-R
                b={i:len(adj[i]&(T-R)) for i in R}
                h={i:d[i]-b[i] for i in R}
                if min(h.values())<1:continue
                z=mono(R,h,adj)
                if z is None:continue
                # Only require exterior-edge status on R and that other neighbors
                # not currently exterior stay non-exterior (preserves the bound).
                yield ([-U[i][b[i]+((z>>(2*i))&3)] for i in sorted(R)]+
                       [-Y[i][3] for i in sorted(R-{e})]+
                       [Y[i][3] for i in sorted((K-T)|{e})])
                break
            else:continue
            break
