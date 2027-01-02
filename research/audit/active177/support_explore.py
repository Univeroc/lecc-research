from random import Random
from itertools import combinations
def near(n,edges,miss):
    inc=[[] for _ in range(n)]
    for i,(v,w) in enumerate(edges):
        inc[v].append((i,w));inc[w].append((i,v))
    def walk(s,order):
        if not s:yield order;return
        v=(s&-s).bit_length()-1
        for i,w in inc[v]:
            if s>>w&1:yield from walk(s ^ (1<<v) ^ (1<<w),order+(i,))
    return walk(((1<<n)-1)^(1<<miss),())
def paths(n,edges,matching):
    inc=[[] for _ in range(n)]
    for i,(x,y) in enumerate(edges):
        if i not in matching:inc[x].append(y);inc[y].append(x)
    pairs=[];cycles=[]
    used=set()
    for v in sorted(range(n),key=lambda v:len(inc[v])):
        if v in used:continue
        curr=v;cnt=0
        while True:
            used.add(curr);cnt+=1
            w=next((x for x in inc[curr] if x not in used),None)
            if w is None:break
            curr=w
        if len(inc[v])==2:cycles.append(cnt)
        else:pairs.append((v,curr))
    return pairs,cycles
def choose(mask,pairs):
    if not pairs:yield mask;return
    for v in pairs[0]:yield from choose(mask|(1<<v),pairs[1:])
def pairing(ends,good):
    if not ends:return ()
    x=ends[0]
    for y in ends[1:]:
        xs=tuple(e for e in ends if e!=x and e!=y)
        ng={q^(1<<x) for q in good if (q>>x)&1 and not (q>>y)&1 and (q^(1<<x)^(1<<y)) in good}
        if len(ng)<1<<(len(xs)//2):continue
        p=pairing(xs,ng)
        if p is not None:return ((x,y),)+p
def test(n,edges,miss,m):
    base,cyc=paths(n,edges,m)
    if any(x%2 for x in cyc):return
    ends=tuple(sorted(v for p in base for v in p))
    if not 4<=len(ends)<=10:return
    good=set()
    for x in ends:
        for N in near(n,edges,x):
            pairs,_=paths(n,edges,N)
            good.update(choose(1<<x,[p for p in pairs if miss not in p]))
    bad=set(choose(0,base))-good
    if not bad:return
    p=pairing(ends,good)
    return len(good),len(bad),len(ends),base,p
if __name__=='__main__':
    r=Random(23)
    for n in (9,11,13,15,17,19,21,23):
        count=0
        for it in range(1500):
            k=r.randrange(2,max(3,(n-4)//2))
            v=r.sample(range(n),2*k)
            edges=[(i,(i+1)%n) for i in range(n)]+[(v[2*i],v[2*i+1]) for i in range(k)]
            if any((x-y)%n in (1,n-1) for x,y in edges[n:]):continue
            for miss in set(range(n))-set(v):
                for m in near(n,edges,miss):
                    sol=test(n,edges,miss,m)
                    if sol:
                        if count==0 or sol[-1] is None:print(n,edges[n:],miss,m,sol,flush=True)
                        count+=1
                        if sol[-1] is None:raise SystemExit
        print(n,count,flush=True)
