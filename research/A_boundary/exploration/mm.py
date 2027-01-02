from itertools import combinations,product,permutations
from collections import Counter
def profiles():
    for t in range(4):
        for a,b,c in product(range(4-t),repeat=3):
            if t+a+max(b,c)>3 or t+b+c>3:continue
            nums=[t,a,b,c,3-t-a-b,3-t-a-c,3-t-b-c]
            n=0;C=[[],[],[]]
            for x,S in zip(nums,[(0,1,2),(0,1),(0,2),(1,2),(0,),(1,),(2,)]):
                for i in S:C[i]+=range(n,n+x)
                n+=x
            yield tuple(map(tuple,C))
def scan(cut):
    n=max(map(max,cut))+1
    k=max(n,7)
    T=list(product(*cut))
    Q=sum(1<<i for i,t in enumerate(T) if len(set(t))==3)
    m=[[sum(1<<i for i,t in enumerate(T) if t[j]!=v) for v in range(k)] for j in range(3)]
    A=[m[0][j]&m[1][j] for j in range(k)]
    B=[m[1][j]&m[2][j] for j in range(k)]
    C=[m[2][j]&m[0][j] for j in range(k)]
    M=sum(1<<i for i,t in enumerate(T) if t[1]!=t[2])
    L=list(combinations(range(k),3))
    def test(obj):
        low=(1000,None)
        hist=Counter()
        for x in L:
            for y in L:
                if obj=='D' and x!=y:continue
                if obj=='T':
                    F=[0]*k
                    for a in x:
                        for b in y:
                            if a!=b:
                                v=A[a]&B[b]
                                for c in range(k):
                                    if a!=c!=b:F[c]|=v
                    F=[v&w for v,w in zip(F,C)]
                else:
                    F=[(0x7ffffff if a not in x else (0x7ffffff&~(m[0][x[0]]&m[0][x[1]]&m[0][x[2]]))^0x7ffffff | (0x7ffffff^m[0][a])) & B[a] & M for a in range(k)]
                for i,j,l in L:
                    r=F[i]|F[j]|F[l]
                    h,rq=r.bit_count(),(r&Q).bit_count()
                    g=2*(h+4*rq)-27-4*Q.bit_count()
                    hist[r]=1
                    if g<low[0]:low=(g,(x,y,(i,j,l),h,rq))
        return low,mins(hist)
    return Q.bit_count(),test("T"),test("D")

def mins(S):
    bag=[]
    for m in sorted(set(S),key=int.bit_count):
        if all(u&m!=u for u in bag):bag.append(m)
    return bag
if __name__=='__main__':
 import json
 tab=[]
 for cut in profiles():
    q,tri,d=scan(cut)
    tab.append((cut,tri[1]))
 print(sum(len(x[1]) for x in tab),[len(x[1]) for x in tab])
 json.dump(tab,open('init.json','w'))
