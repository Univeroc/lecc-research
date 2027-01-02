"""Check whether a third row symmetric at the missing matching suffices.

Python 3.11. Full proper ordinary labels are enumerated on the remaining edges.
"""
from collections import Counter

n = 16
E = [(0,5),(1,6),(2,7),(3,8),(0,9),(4,9),(0,10),(1,10),(5,10),(1,11),(2,11),(7,11),(2,12),(4,12),(6,12),(3,13),(4,13),(9,13),(6,14),(7,14),(8,14),(3,15),(5,15),(8,15)]
D = {0,9,12,17,19,21}
H = set(range(len(E)))-D
ALL={0,1,2}
V=range(n)
ports={v for i in D for v in E[i]}
at=[[i for i,e in enumerate(E) if v in e] for v in V]

def enumerate_rows(allowed):
    ns = {i: (set(at[v]+at[w]) & allowed)-{i} for i,(v,w) in enumerate(E) if i in allowed}
    row=[-1]*len(E)
    def rec(rest):
        if not rest:
            yield tuple(row)
            return
        avail={i: ALL-{row[j] for j in ns[i]} for i in rest}
        k=min(rest,key=lambda i: len(avail[i]))
        for a in avail[k]:
            row[k]=a
            yield from rec(rest-{k})
        row[k]=-1
    yield from rec(allowed)

def check(r):
    missing={}
    for v in ports:
        missing[v],=ALL-{r[i] for i in at[v] if i in H}
    paired=True
    starts=set()
    for e in D:
        v,w=E[e]
        if (missing[v]==2)!=(missing[w]==2):
            paired=False
        if missing[v]==0:starts.add(w)
        if missing[w]==0:starts.add(v)
    if any(missing[v]==0 for v in starts):
        return paired,False
    left={i for i in H if r[i]!=0}
    while left:
        queue=list(E[left.pop()])
        visited=set()
        while queue:
            v=queue.pop()
            if v in visited: continue
            visited.add(v)
            for i in at[v]:
                if i in left:
                    left.remove(i)
                    queue.extend(E[i])
        if len(visited&starts)>1: return paired,False
    return paired,True

def run():
    assert len(ports)==2*len(D)
    assert all(len(g)==3 for g in at)
    full=next(enumerate_rows(set(range(len(E)))))
    print("full ordinary witness",full)
    count=Counter()
    actual=None
    third=set()
    for r in enumerate_rows(H):
        paired,clear=check(r)
        if paired: third.add(tuple(i for i in H if r[i]==2))
        count[paired,clear]+=1
        if clear and actual is None: actual=r
    print("all remaining row assignments",sum(count.values()))
    print("symmetric third rows",len(third),dict(sorted(count.items())))
    print("one admissible choice",actual)
    assert actual and count[True,False] and not count[True,True]

if __name__=="__main__":
    run()
