from itertools import combinations
import networkx as nx
E=['01','23','12','03','02','13']
L=['a23','b23','ab2','345','246','257']
H=[0,2,1]
adj=[(i,j) for i,j in combinations(range(6),2) if set(E[i])&set(E[j])]
def solve(release):
    menu=['a3','b3','ab','34' if release else '33','22','22']
    G=nx.DiGraph()
    G.add_nodes_from(range(12))
    for i,j in adj:
        for x in range(2):
            for y in range(2):
                if menu[i][x]==menu[j][y]:
                    G.add_edge(2*i+x,2*j+1-y)
                    G.add_edge(2*j+y,2*i+1-x)
    C=nx.condensation(G)
    rank={p:i for i,p in enumerate(nx.topological_sort(C))}
    r=[rank[C.graph['mapping'][x]] for x in range(12)]
    if any(r[i]==r[i+1] for i in range(0,12,2)):return None
    return ''.join(m[int(r[2*i+1]>r[2*i])] for i,m in enumerate(menu))
def valid(s,t):
    return all(y in z for y,z in zip(s,t)) and all(s[i]!=s[j] for i,j in adj)
assert valid('aab322',['a23','a23',*L[2:]])
assert solve(False) is None
s=solve(True)
assert valid(s,L)
print('released:',s)
for m in [2,3,7]:
    edges=[];lists=[];old=[];new=[]
    for i in range(2*m):
        def col(c):return (c,None if c in 'ab' else i//2 if c=='3' else i)
        for j,(u,v) in enumerate(E):
            edges.append({(i,u),((i+(j==3))%(2*m),v)})
            lists.append(set(map(col,L[j])))
            old.append(col('aab322'[j]))
            new.append(col('a3b422'[j]))
    for h in (old,new):
        assert all(h[i]!=h[j] for i,j in combinations(range(len(h)),2) if edges[i]&edges[j])
    assert all(c in l for c,l in zip(new,lists))
    assert all(c in l or (i%6==1 and c==('a',None)) for i,(c,l) in enumerate(zip(old,lists)))
    for i in range(1,2*m,2):
        for j in range(6*i,6*i+3):
            blocked={old[t] for t in range(len(old)) if t%6>=3 and edges[t]&edges[j]}
            assert not (lists[j]-blocked-{('a',None),('b',None)})
    print(m,'groups checked')
