"""Protected preference changes. Run with python -B from the project root.
For a cubic graph the witness D is a perfect matching meeting all odd
monochromatic cycles of the modified preferences. Vertices are integers.
"""
from itertools import product, combinations
from random import Random
from verify_threshold_cuts import incidence, pieces, verify, random_graph


def arrange(G, original, marked, D):
    E=set(range(len(G)))
    F=original^marked
    S=incidence(G)
    assert all(len(row)==3 and len(D & set(row))==1 for row in S.values())
    if not all(0<len(F.intersection(row))<3 for row in S.values()):
        return None
    minor={}
    for v,row in S.items():
        H=F if len(F.intersection(row))==1 else E-F
        minor[v]=next(iter(H.intersection(row)))
    rings=[]
    paths=[]
    ends={}
    blocked=set()
    odd=set()
    for H in (F,E-F):
        for V,C,ring in pieces(G,H):
            if ring:
                if marked.intersection(C):
                    return None
                if len(C)%2:
                    if not D.intersection(C):
                        return None
                    rings.append(C)
                    odd.update(V)
            else:
                k=len(paths)
                paths.append(C)
                for x in V:
                    if minor[x] in C:
                        assert x not in ends
                        ends[x]=k
                if marked.intersection(C):
                    if len(marked.intersection(C))!=1:
                        return None
                    blocked.add(k)
    U={v for v in odd if minor[v] in D}
    requests=[]
    for C in rings:
        for e in D.intersection(C):
            requests.append(("pair",*G[e]))
    for u in U:
        w=sum(G[minor[u]])-u
        if len(paths[ends[u]])==1:
            if ends[u] in blocked:
                return None
        else:
            requests.append(("long",u,w))
    cand=[(ends[u],ends[w]) for tag,u,w in requests]
    adj=[[] for _ in paths]
    for j,(p,q) in enumerate(cand):
        adj[p].append((j,q))
        adj[q].append((j,p))
    assert all(len(row)<=2 for row in adj)
    used=set()
    possible=True
    for i in range(len(paths)):
        if i in used:
            continue
        V=[i]
        used.add(i)
        for k in V:
            for j,q in adj[k]:
                if q not in used:
                    V.append(q)
                    used.add(q)
        b=len(blocked.intersection(V))
        if len(V)-b < sum(len(adj[k]) for k in V)//2:
            possible=False
    # Independently construct the assignment using augmenting paths.
    owner={}
    def aug(j,seen):
        for p in cand[j]:
            if p in seen or p in blocked:
                continue
            seen.add(p)
            if p not in owner or aug(owner[p],seen):
                owner[p]=j
                return True
        return False
    ok=all(aug(j,set()) for j in range(len(requests)))
    assert possible==ok
    if not ok:
        return None
    sel={j:p for p,j in owner.items()}
    O=set()
    prepare=set()
    for j,(tag,u,w) in enumerate(requests):
        if tag=="pair":
            O.add(u if sel[j]==ends[u] else w)
        elif sel[j]==ends[w]:
            prepare.add(u)
    cuts=set()
    for C in rings:
        e=next(i for i in C if set(G[i])<=U|O and set(G[i])&O)
        cuts.add(e)
    Z={v for e in cuts for v in G[e]}
    back=set()
    for u in Z&U:
        if u in prepare or (len(paths[ends[u]])==1 and sum(G[minor[u]])-u in Z):
            back.add(minor[u])
    X=F^cuts^back
    verify(G,original,X)
    return X,len(cuts),len(back),len(blocked)


def single(G,F):
    E=set(range(len(G)))
    S=incidence(G)
    m=len(G)//3
    same=[v for v,row in S.items() if len(F.intersection(row)) in (0,3)]
    if len(same)!=1:
        return None
    v=same[0]
    H=F if S[v][0] in F else E-F
    moves=[e for e in S[v] if len(H.intersection(S[sum(G[e])-v]))==2]
    if not moves:
        return None
    for e in moves:
        if any(ring and v in V and len(C)%2 for V,C,ring in pieces(G,H-{e})):
            continue
        i=e//m
        out=arrange(G,F,{e},set(range(i*m,i*m+m)))
        assert out is not None
        return out
    raise AssertionError("no safe choice")


if __name__=="__main__":
    examples=[
        [(0,1)]*3,
        [(0,1),(2,3),(0,1),(2,3),(0,2),(1,3)],
        [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)],
        [(2,4),(0,3),(1,5),(2,5),(0,1),(3,4),(0,5),(2,3),(1,4)],
        [(0,3),(1,4),(2,5),(0,4),(1,5),(2,3),(0,5),(1,3),(2,4)],
    ]
    for G in examples:
        m=len(G)//3
        E=set(range(len(G)))
        cases=good=withcycles=0
        for bits in product([0,1],repeat=len(G)):
            F={i for i in E if bits[i]}
            got=single(G,F)
            cases+=int(got is not None)
            if not all(0<len(F.intersection(row))<3 for row in incidence(G).values()):
                continue
            for d in range(3):
                D=set(range(d*m,d*m+m))
                for n in (1,2):
                    for mask in combinations(E,n):
                        M=set(mask)
                        out=arrange(G,F^M,M,D)
                        good+=int(out is not None)
                        withcycles+=int(out is not None and out[1]>0)
        print(len(G),cases,good,withcycles,flush=True)
    rng=Random(45201)
    total=tight=0
    for n in (6,8,10,12,14,16,18):
        for j in range(2500):
            G=random_graph(rng,n)
            F={i for i in range(len(G)) if rng.randrange(2)}
            got=single(G,F)
            if got is not None:
                total+=1
                tight+=int(got[1]!=0)
    print("random 17500",total,tight,flush=True)
