from itertools import combinations_with_replacement as cr, combinations
def criterion(k,a,b):
    t=len(a)
    n=-1
    for j in range(t):
        n=max(n+1,k-b[t-1-j])
        if n>=a[j]:return False
    return True
def common(k,a,b):
    return any(all(x<a[j] and x>=k-b[len(b)-1-j] for j,x in enumerate(C))
               for C in combinations(range(k),len(a)))
def sdr(lists):
    sets={0}
    for L in lists:
        sets={S|1<<c for S in sets for c in L if not S>>c&1}
    return sets
for k in range(1,7):
    N=P=0
    for t in range(1,k+1):
        seq=list(cr(range(k+1),t))
        A=[sdr([range(x) for x in a]) for a in seq]
        B=[sdr([range(k-x,k) for x in b]) for b in seq]
        for a,l in zip(seq,A):
            for b,r in zip(seq,B):
                ok=criterion(k,a,b)
                assert ok==bool(l&r)
                if k<=4:assert ok==common(k,a,b)
                N+=1
                P+=ok
    print(k,N,P)
