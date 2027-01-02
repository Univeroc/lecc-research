from pure import *
from itertools import combinations
def minor(E,M,S):
    n=max(max(e) for e in E)+1
    stars=[tuple(i for i,e in enumerate(E) if v in e and i not in M) for v in range(n)]
    @lru_cache(None)
    def dp(k,r):
        if k==n:return int(not any(r))
        t=stars[k]; ans=0
        for a in permutations(range(len(t))):
            if all((r[i]==x if E[i][1]==k else r[i]>=x) for i,x in zip(t,a)):
                R=bytearray(r)
                for i,x in zip(t,a): R[i]-=x
                ans+=(-1)**sum(a[i]>a[j] for i,j in combinations(range(len(t)),2))*dp(k+1,bytes(R))
        return ans
    cap=bytearray(0 if i in M else 2-int(i in S) for i in range(len(E)))
    slack=sum(cap)-sum(len(t)*(len(t)-1)//2 for t in stars)
    for d in comb([i for i,x in enumerate(cap) if x],slack) if slack>=0 else []:
        R=bytearray(cap)
        for i in d:
            if not R[i]: break
            R[i]-=1
        else:
            if dp(0,bytes(R)):return False
    return True
def allzero(s):
    S=[i for i in range(21) if s>>i&1]
    for size in range(len(S)+1):
        for M in combinations(S,size):
            if len({v for i in M for v in E[i]})==2*size and not minor(E,M,S):return False
    return True
if __name__=='__main__':
    A=[(0,1),(0,1),(1,2),(2,3),(2,4),(3,4),(0,5),(3,5),(4,5)]
    print('A coefficient',engine(A,6)())
    H=run('G14',14,E)
    assert all(allzero(s) for s in H)
    print("CRT confirmed",len(H))
    print("partners",[s for s in H if s&8193])
