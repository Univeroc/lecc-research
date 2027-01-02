"""Transport all root choices, counting each non-tree failure once."""
def transport(L,links):
    k=len(L[0])
    assert all(len(a)==k for a in L)
    adj=[[] for a in L]
    for i,(u,v,S) in enumerate(links):
        assert len(S)>=k
        if len(S)==k and u!=v:
            adj[u].append((v,i))
            adj[v].append((u,i))
    P={}
    result={}
    for root in range(len(L)):
        if root in P:continue
        P[root]=sorted(L[root])
        q=[root]
        ids=set()
        for u in q:
            for v,i in adj[u]:
                ids.add(i)
                if v in P:continue
                S=links[i][2]
                C=L[u]&L[v]&S
                A,B=L[u]-C,L[v]-C
                m=dict(zip(sorted(A,key=lambda a:a not in S),sorted(B,key=lambda b:b in S)))
                P[v]=[m.get(a,a) for a in P[u]]
                assert set(P[v])==L[v]
                assert all(len({a,b}&S)<=1 for a,b in zip(P[u],P[v]))
                q.append(v)
        bad=set()
        for i in ids:
            u,v,S=links[i]
            bad.update(j for j in range(k) if len({P[u][j],P[v][j]}&S)>1)
        if len(bad)==k:return None
        j=min(set(range(k))-bad)
        result.update({u:P[u][j] for u in q})
    assert all(len(S-{result[u],result[v]})>=k-1 for u,v,S in links)
    return result

if __name__=='__main__':
    from itertools import combinations,product
    for k in (3,4):
        sets=list(map(set,combinations(range(k+2),k)))
        for A,B,S in product(sets,repeat=3):
            assert transport([A,B],[(0,1,S)])
        print(k,len(sets)**3)
    L=[{0,1,2},{1,2,3},{2,3,4},{0,3,4},{0,1,4}]
    links=[(u,v,{0,1,2}) for u,v in combinations(range(5),2)]
    print(transport(L,links))

    L=[{i,i+1,i+2} for i in range(5)]
    E=[(i,i+1,L[i]) for i in range(4)]+[(0,2,{0,2,4}),(2,4,{2,4,6})]
    assert all(any(a!=b for a in L[u]&S for b in L[v]&S) for u,v,S in E)
    print(transport(L,E))
