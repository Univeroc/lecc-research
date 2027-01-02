"""Three simultaneous transition matchings. Pure Python 3.11+, assertions on.
Input: holes as a list of labels. A hole s is the integer -(s+1) in edges.
Each matching is indexed by the omitted row k.
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from random import Random
I=range(3)

def complete(labels,pairs):
    edges=[]; next_v=0
    def fresh():
        nonlocal next_v
        t=next_v; next_v+=1
        return t
    def add(a,b,i):edges.append((a,b,i))
    trans={}
    for k in I:
        for s,t in pairs[k]:
            assert s!=t and (s,k) not in trans and (t,k) not in trans
            trans[s,k]=t; trans[t,k]=s
    assert set(trans)=={(s,k) for s,c in enumerate(labels) for k in I if c!=k}
    remain=set(range(len(labels)))
    firsts=[]
    while remain:
        s=start=min(remain); k=(labels[s]+1)%3
        polygon=[]
        while s in remain:
            remain.remove(s)
            polygon.append((k,-s-1))
            k=3-k-labels[s]
            s=trans[s,k]
        assert (s,k)==(start,polygon[0][0])
        firsts.append(next_v)
        while len(polygon)>3:
            i=next((j for j in range(len(polygon))
                    if polygon[j-1][0]!=polygon[(j+1)%len(polygon)][0]),None)
            if i is None:break
            polygon=polygon[i:]+polygon[:i]
            a,u=polygon[-1]; b,v=polygon[0]; c=polygon[1][0]
            t=fresh()
            add(t,u,3-a-b);add(t,v,3-b-c)
            polygon=polygon[1:-1]+[(a,t)]
        if len(polygon)==3:
            t=fresh()
            for j,(k,v) in enumerate(polygon):
                add(t,v,3-k-polygon[(j+1)%3][0])
        else:
            dual=[fresh() for _ in polygon]
            center=3-polygon[0][0]-polygon[1][0]
            for j,(k,v) in enumerate(polygon):
                add(dual[j],v,center)
                add(dual[j-1],dual[j],3-center-k)
    # Connect two networks using Q3 minus opposite vertices.
    rep=firsts[0]
    for x in firsts[1:]:
        cube={i:fresh() for i in range(1,7)}
        def remap(v,i):
            if v==rep:return cube[1<<i]
            if v==x:return cube[7^(1<<i)]
            return v
        edges=[(remap(u,i),remap(v,i),i) for u,v,i in edges]
        for i in I:
            for t in cube:
                w=t^(1<<i)
                if w>t and w in cube:add(cube[t],cube[w],i)
        rep=cube[1]
    return edges

def verify(labels,pairs,edges):
    N=defaultdict(dict)
    for u,v,i in edges:
        assert u!=v and i not in N[u] and i not in N[v]
        N[u][i]=v; N[v][i]=u
    for v in N:
        assert set(N[v])==(set(I) if v>=0 else {labels[-v-1]})
    assert {v for v in N if v<0}=={-s-1 for s in range(len(labels))}
    assert len(N)<=4*len(labels)
    seen=set(); todo=[-1]
    while todo:
        v=todo.pop()
        if v in seen:continue
        seen.add(v);todo.extend(N[v].values())
    assert seen==set(N)
    for k in I:
        for s,t in pairs[k]:
            x=-s-1;i=labels[s]
            x=N[x][i]
            while x>=0:
                i=3-k-i
                x=N[x][i]
            assert x==-t-1

def match(a):
    if not a:yield ();return
    for i in range(1,len(a)):
        for rest in match(a[1:i]+a[i+1:]):yield ((a[0],a[i]),)+rest

def main():
    counts=Counter(); rng=Random(230467)
    for d in range(2,9):
        for a in range(d+1):
            for b in range(a,d-a+1):
                c=d-a-b
                if c<b or a%2!=b%2 or b%2!=c%2:continue
                labels=[0]*a+[1]*b+[2]*c
                for pairs in product(*(match([s for s,v in enumerate(labels) if v!=k]) for k in I)):
                    verify(labels,pairs,complete(labels,pairs));counts[d]+=1
    print('Exhaustive up to relabelling hole counts:',dict(counts),sum(counts.values()))
    for _ in range(1000):
        counts=[rng.randrange(1,14)*2 for k in I]
        odd=rng.randrange(2)
        labels=sum(([k]*(counts[k]+odd) for k in I),[])
        rng.shuffle(labels)
        pairs=[]
        for k in I:
            L=[s for s,c in enumerate(labels) if c!=k]
            rng.shuffle(L)
            pairs.append(list(zip(L[::2],L[1::2])))
        verify(labels,pairs,complete(labels,pairs))
    print('Random tests 1000 passed')
if __name__=='__main__':main()
