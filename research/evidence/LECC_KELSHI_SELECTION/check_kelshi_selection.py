"""Python 3.11, NetworkX 3.6.1, no -O. Simple cubic inputs, edge IDs are indices."""
from itertools import combinations,product
from collections import defaultdict,Counter
import networkx as nx

def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset,combinations(s,k))

def matched(g):
    sol=nx.max_weight_matching(g,maxcardinality=True)
    return sol if 2*len(sol)==len(g) else None

def fifth(pairs):
    # Each edge ij specifies the two positions carrying the minority colours.
    P=nx.Graph()
    P.add_nodes_from(range(5))
    P.add_edges_from([tuple(e) for e in pairs])
    live={i for i in P if P.degree(i)}
    assert pairs and min(P.degree(i) for i in live)>=2
    iso=set(P)-live
    comp=nx.complement(P.subgraph(live))
    classes=list(nx.connected_components(comp))
    if all(not P.subgraph(r).number_of_edges() for r in classes):
        branches=[classes]
    else:
        cover=next(v for k in [2,3] for v in combinations(sorted(live),k)
                   if all(set(v)&s for s in pairs))
        branches=[[{c},set(P[c])] for c in cover]
    for parts in branches:
        g=nx.Graph()
        g.add_nodes_from(range(7))
        for j,C in enumerate(parts):
            x,y=7+2*j,8+2*j
            g.add_edges_from([(x,y),(5,y),(6,y)])
            g.add_edges_from((x,v) for v in C)
        # Exactly two unused terminals must feed different classes.
        for i,j in combinations(range(5),2):
            if iso<={i,j}:
                g.add_edge(i,j)
        yield g

def gadgets(n,tab):
    # Position i is deleted from the gadget iff its outside edge is selected.
    full=frozenset(range(n))
    assert tab
    if n==5:
        yield from fifth({full-s for s in tab if len(s)==3})
        return
    g=nx.Graph()
    g.add_nodes_from(range(n))
    if n==0:
        pass
    elif n==2:
        g.add_edge(0,1)
    elif n==3:
        g.add_edges_from(product([3,4],range(n)))
    elif n==4 and full in tab:
        g.add_edges_from([tuple(full-s) for s in tab if len(s)==2])
    elif n==4:
        pairs=[s for s in tab if len(s)==2]
        if len(pairs)==6:
            g.add_edges_from(product([4,5],range(n)))
        else:
            assert len(pairs)==4
            ab=next(set(t) for t in combinations(range(4),2) if set(t) not in pairs)
            g.add_edges_from((4,i) for i in ab)
            g.add_edges_from((5,i) for i in full-ab)
        # With no chosen outside edge some pair must also match inside.
        g.add_edges_from(combinations(range(4),2))
    elif n>5:
        # Exact fallback: one graph for each allowed bit pattern.
        for s in tab:
            h=g.copy()
            h.add_edges_from((i,n+i) for i in full-s)
            yield h
        return
    else:
        raise ValueError("A single port is impossible with an ordinary witness")
    yield g

def table(E,inside,ports):
    # Each port represents an incidence, even if both ends of an outside
    # edge belong to this same block. Local colours are 0,1,2 with 0 special.
    inner=list(sorted(inside))
    items=[E[j] for j in inner]+[(v,) for j,v in ports]
    used=defaultdict(set)
    tab={}
    def go(left,taken):
        if not left:
            s=frozenset(i for i in range(len(ports)) if len(inner)+i in taken)
            tab.setdefault(s,[inner[k] for k in taken if k<len(inner)])
            return
        def opts(k):
            return {0,1,2}.difference(*(used[v] for v in items[k]))
        k=min(left,key=lambda i:len(opts(i)))
        for c in sorted(opts(k)):
            for v in items[k]:
                used[v].add(c)
            go(left-{k},taken|{k} if c==0 else taken)
            for v in items[k]:
                used[v].remove(c)
    go(set(range(len(items))),set())
    return tab

def load_graph(E,L):
    g=nx.Graph()
    adj=defaultdict(list)
    assert len(E)==len(L)
    for i,(u,v) in enumerate(E):
        assert u!=v and not g.has_edge(u,v) and len(set(L[i]))==3
        g.add_edge(u,v,k=i)
        adj[u].append(i);adj[v].append(i)
    assert all(g.degree(v)==3 for v in g)
    return g,adj

class ReadPaths:
    """Implicit table for a single pair of ordinary rows per block."""
    def __init__(self,base,paths):
        self.base=base
        self.paths=paths
    def __getitem__(self,s):
        ans=set(self.base)
        for i,j,oldi,oldj,inside in self.paths:
            assert ((i in s)!=oldi)==((j in s)!=oldj)
            if (i in s)!=oldi:
                ans.symmetric_difference_update(inside)
        return ans

def seeded(E,L,a,inside,ports,R,omit=None):
    # Compute three choices using only the supplied ordinary colouring.
    # Minimize local impossibility first and then frozen vertices.
    best=None
    for skip in (range(3) if omit is None else [omit]):
        arow,brow=sorted(set(range(3))-{skip})
        t=nx.Graph()
        for j in inside:
            if R[j]!=skip:
                t.add_edge(*E[j],edge=j)
        g=nx.Graph()
        n=len(ports)
        g.add_nodes_from(range(n))
        ctr=n
        for i,(j,v) in enumerate(ports):
            if R[j]==skip:
                g.add_edge(i,ctr);ctr+=1
            else:
                t.add_edge(('port',i),v,edge=None)
        paths=[]
        impossible=forced=0
        for comp in nx.connected_components(t):
            leaf=[x[1] for x in comp if isinstance(x,tuple)]
            if not leaf:
                continue
            i,j=leaf
            oldi,oldj=(R[ports[k][0]]==arow for k in (i,j))
            ids={e for u,v,e in t.subgraph(comp).edges(data='edge') if e is not None}
            paths.append((i,j,oldi,oldj,ids))
            missing=sum(a not in L[ports[k][0]] for k in (i,j))
            forced+=int(missing>0)
            if oldi==oldj:
                g.add_edge(i,j)
            else:
                g.add_edges_from([(i,ctr),(j,ctr)]);ctr+=1
                impossible+=int(missing==2)
        key=(impossible,forced,-len(paths),skip)
        if best is None or key<best[0]:
            best=(key,ReadPaths({j for j in inside if R[j]==arow},paths),[g])
    return best[1:]

def prepare(E,L,a,R=None,omit=None):
    G,adj=load_graph(E,L)
    if R is not None:
        assert all(isinstance(v,(int,str)) for v in G)
        assert all({R[j] for j in adj[v]}=={0,1,2} for v in G)
    blocks=[]
    assigned=set()
    for triple in sorted({tuple(sorted(s)) for s in L if a in s}):
        sub=nx.Graph()
        for j,f in enumerate(E):
            if tuple(sorted(L[j]))==triple:
                sub.add_edge(*f,k=j)
        for edges in nx.biconnected_component_edges(sub):
            block=nx.Graph(edges)
            if nx.is_bipartite(block):
                continue
            inside={sub[u][v]['k'] for u,v in edges}
            assert assigned.isdisjoint(block)
            assigned.update(block)
            ports=sorted((j,v) for v in block for j in adj[v] if j not in inside)
            if R is None:
                tab=table(E,inside,ports)
                choices=list(gadgets(len(ports),tab))
            else:
                tab,choices=seeded(E,L,a,inside,ports,R,omit)
            blocks.append((inside,ports,tab,choices))
    return G,adj,blocks,assigned

def allowed_omissions(E,L,a,U,G,adj,assigned):
    assert U.isdisjoint(assigned)
    for u,v in combinations(U,2):
        assert not G.has_edge(u,v) and set(G[u]).isdisjoint(G[v])
    for u in U:
        assert len(set().union(*(set(L[j])-{a} for j in adj[u])))>=3
        for v in G[u]:
            i=G[u][v]['k']
            assert sum(a in L[j] for j in adj[v] if j!=i)<=1

def select(E,L,a,U=frozenset(),R=None,omit=None):
    # Exact for the specified coverage if R is None. Otherwise use a safe subtable.
    G,adj,blocks,assigned=prepare(E,L,a,R,omit)
    allowed_omissions(E,L,a,U,G,adj,assigned)
    base=nx.Graph()
    base.add_nodes_from(('v',v) for v in G if v not in assigned)
    pool=[('p',i) for i in range(len(U)+len(U)%2)]
    base.add_nodes_from(pool)
    base.add_edges_from(combinations(pool,2))
    base.add_edges_from(product([('v',v) for v in U],pool))
    ends={}
    removed=set()
    for k,(inside,ports,_,_) in enumerate(blocks):
        removed.update(inside)
        for t,(j,v) in enumerate(ports):
            ends[j,v]=('b',k,t)
    for j,f in enumerate(E):
        if j in removed or a not in L[j]:
            continue
        # Subdivide twice to keep the external edge distinct from gadget edges.
        x,y=(ends.get((j,v),('v',v)) for v in f)
        base.add_edges_from([(x,('l',j)),(('l',j),('r',j)),(('r',j),y)])
    for choice in product(*(r[3] for r in blocks)):
        g=base.copy()
        for k,b in enumerate(choice):
            g.add_nodes_from(('b',k,i) for i in b)
            g.add_edges_from((('b',k,x),('b',k,y)) for x,y in b.edges)
        sol=matched(g)
        if sol is None:
            continue
        mates={u:v for p in sol for u,v in (p,p[::-1])}
        F={j for j in range(len(E)) if ('l',j) in mates and mates['l',j]!=('r',j)}
        for inside,ports,tab,_ in blocks:
            F.update(tab[frozenset(i for i,(j,v) in enumerate(ports) if j in F)])
        Z={v for v in U if mates['v',v][0]=='p'}
        return F,Z,complete(E,L,a,F,Z)
    return None

def complete(E,L,a,F,Z):
    G,adj=load_graph(E,L)
    z={j:a for j in F}
    for v in G:
        assert sum(j in F for j in adj[v])==int(v not in Z)
    # First colour the three arms at each released vertex.
    rows=[set(s)-{a} for s in L]
    for v in Z:
        p=next(s for s in product(*(sorted(rows[j]) for j in adj[v])) if len(set(s))==3)
        z.update(zip(adj[v],p))
    reserve={j for j,f in enumerate(E) if a not in L[j] and j not in z}
    left=set(range(len(E)))-reserve-z.keys()
    def around(j):
        return {k for v in E[j] for k in adj[v] if k!=j}
    # The remaining conflict graph consists of paths and good cycles.
    while left:
        root=min(left)
        comp=nx.node_connected_component(G.edge_subgraph([E[j] for j in left]),E[root][0])
        ids={j for v in comp for j in adj[v] if j in left}
        links={j:around(j)&ids for j in ids}
        assert all(len(s)<=2 for s in links.values())
        tips=[j for j in ids if len(links[j])<=1]
        avoid=None
        if tips:
            first=min(tips)
        else:
            diff=[(j,k) for j in ids for k in links[j] if rows[j]!=rows[k]]
            if diff:
                first,avoid=diff[0]
            else:
                assert len(ids)%2==0
                first=root
        j=first
        while True:
            opts=rows[j]-{z[k] for k in around(j) if k in z}
            if j==first and avoid is not None:
                opts=opts-rows[avoid]
            z[j]=min(opts)
            left.remove(j)
            nxt=links[j]&left
            if not nxt:
                break
            j=min(nxt-{avoid} if j==first and avoid is not None else nxt)
    for j in reserve:
        z[j]=min(rows[j]-{z[k] for k in around(j) if k in z})
    assert all(z[i] in l for i,l in enumerate(L))
    assert all(len({z[j] for j in adj[v]})==3 for v in G)
    return [z[i] for i in range(len(E))]

def test_gadgets():
    def read(g,n):
        return {s for s in subsets(range(n)) if matched(g.subgraph(set(g)-s)) is not None}
    splits=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
    tot=Counter()
    for r in range(1,4):
        for p in combinations(splits,r):
            for full in [False,True]:
                if r==1 and not full:
                    continue
                t={frozenset()}|{frozenset(pair) for s in p for pair in s}
                if full:
                    t.add(frozenset(range(4)))
                assert read(next(gadgets(4,t)),4)==t
                tot[4]+=1
    for n in [2,3]:
        t={frozenset(),frozenset(range(2))} if n==2 else {frozenset([i]) for i in range(3)}
        assert read(next(gadgets(n,t)),n)==t
    print("four ports",dict(tot))
    cnt=Counter()
    # quotient by relabelling to avoid repeated isomorphic matching calls
    import itertools
    seen=set()
    total=0
    for p in subsets(list(combinations(range(5),2))):
        d=Counter(x for pair in p for x in pair)
        if not p or min(d.values())<2:
            continue
        total+=1
        if p in seen:
            continue
        for perm in itertools.permutations(range(5)):
            seen.add(frozenset(tuple(sorted([perm[i],perm[j]])) for i,j in p))
        t={frozenset([i]) for i in d}|{frozenset(range(5))-set(e) for e in p}
        q=list(gadgets(5,t))
        assert 1<=len(q)<=3
        assert set.union(*(read(g,5) for g in q))==t
        cnt[len(q)]+=1
    print('five ports: labelled',total,'isomorphism types by number of branches',dict(cnt))

def family(n):
    assert n>=6 and n%6==0
    E,L,R=[],[],[]
    def add(u,v,l,r):
        E.append((u,v));L.append(l);R.append(r)
    tables=['124','134','234']
    for i in range(n):
        for j in range(5):
            add(5*i+j,5*i+(j+1)%5,tables[i%3],[0,1,0,1,2][j])
    for i in range(n):
        nxt=(i+1)%n
        other=next(l for l in tables if l not in (tables[i%3],tables[nxt%3]))
        for j in ([0,1,4] if i%2==0 else [2,3]):
            miss=(i==0 and j in (0,4)) or i==1
            add(5*i+j,5*nxt+j,'123' if miss else other,[1,2,2,2,0][j])
    return E,L,R

def regret(E,L,F):
    g=nx.Graph()
    for j,(u,v) in enumerate(E):
        if j not in F:
            g.add_edge(u,v,k=j)
    assert all(g.degree(v)==2 for v in g)
    return sum(len(c)%2==1 and len({L[g[u][v]['k']] for u,v in g.subgraph(c).edges})==1
               and all('4' in L[g[u][v]['k']] for u,v in g.subgraph(c).edges)
               for c in nx.connected_components(g))

def test_family(n):
    E,L,R=family(n)
    G,adj,blocks,_=prepare(E,L,'4')
    assert all({R[j] for j in adj[v]}=={0,1,2} for v in G)
    assert all(not set.intersection(*(set(l) for j,l in enumerate(L) if R[j]==r)) for r in range(3))
    assert len(blocks)==n and all(len(b[3])==3 for b in blocks)
    naive={j for j in range(5*n,len(E)) if '4' in L[j]}
    for i in range(n):
        left=[v for v in range(5*i,5*i+5) if naive.isdisjoint(adj[v])]
        if left:
            path=G.subgraph(left)
            m=matched(path)
            assert m is not None
            naive.update(G[u][v]['k'] for u,v in m)
    assert all(len(naive&set(adj[v]))==1 for v in G)
    assert regret(E,L,naive)==n-3
    # Direct construction; choose the spoke at position 1 in each triple.
    low={j for j,(v,w) in enumerate(E) if j>=5*n and v%5==1}
    low.update(5*i+j for i in range(n) for j in (2,4))
    complete(E,L,'4',low,set())
    assert regret(E,L,low)==0
    seed=[select(E,L,'4',R=R,omit=j) for j in (None,0,1,2)]
    assert [bool(x) for x in seed]==[False,False,True,False]
    assert regret(E,L,seed[2][0])==0
    F,Z,z=select(E,L,'4')
    assert not Z and regret(E,L,F)==0
    print('family n',n,'naive',regret(E,L,naive),'direct and gadget selection',0)
    if n==6:
        print('selected 4 indices',sorted(F))
        print('edge colours',''.join(z))

def test_old():
    E=[tuple(t) for t in "01 12 23 34 45 56 67 70 AB BC CD DE EF FG GH HI IJ JA 04 1A 2B 3C 5H 6F 7E DI GJ".split()]
    L="124 124 124 134 134 134 124 124 234 234 234 124 124 234 123 234 123 234 123 124 124 124 124 134 124 124 124".split()
    F,Z,z=select(E,L,'4')
    assert not Z and regret(E,L,F)==0
    print('old 18, covered by 4:',sorted(''.join(E[i]) for i in F),'answer',''.join(z))
    assert select(E,L,'3') is None

def test_release():
    # Two disjoint closed neighbourhoods on the cube at vertices 0 and 7.
    E=[(v,v^(1<<k)) for v in range(8) for k in range(3) if v<(v^(1<<k))]
    L=['124' if f in [(1,3),(2,6),(4,5),(0,2)] else
       '134' if f==(3,7) else '123' for f in E]
    G,adj=load_graph(E,L)
    assert all(any('4' in L[j] for j in adj[v]) for v in G)
    assert select(E,L,'4') is None
    F,Z,z=select(E,L,'4',{0,7})
    assert Z=={0,7}
    print('partial, released',sorted(Z),'answer',''.join(z))

def test_rigid():
    # All rows here are residual domains, after excluding 4.
    S={(x,z) for x,y,z in product('12','13','23') if x!=y and y!=z}
    assert S=={('1','2'),('2','2'),('2','3')}
    assert not any(x!=y and y!=z and z!=w and w!=v and v!=u and u!=t
                   for x,y,z,w,v,u,t in product('1','12','12','13','23','23','3'))
    # One port pins colour 1 at the common endpoint of last and first edges.
    assert any(x!=y and '1' not in (x,y) for x,y in product('12','123'))
    assert not any('1' not in (x,w) and x!=w and x!=y and y!=z and z!=w
                   for x,y,z,w in product('12','12','13','123'))
    print("three cells and local avoidance: both blocked as claimed")

def compare_small():
    import random
    rand=random.Random(713)
    covered=Counter()
    def enumerate_matchings(vertices,adj,E):
        if not vertices:
            yield set()
            return
        for j in adj[min(vertices)]:
            if set(E[j])<=vertices:
                for rest in enumerate_matchings(vertices-set(E[j]),adj,E):
                    yield rest|{j}
    for g in [nx.complete_graph(4),nx.circular_ladder_graph(3),nx.circular_ladder_graph(5)]:
        E=list(g.edges())
        _,adj=load_graph(E,['124']*len(E))
        ms=list(enumerate_matchings(set(g),adj,E))
        for _ in range(60):
            L=[rand.choice(['124']*5+['134','234','123','123']) for j in E]
            yes=any(all('4' in L[j] for j in F) and regret(E,L,F)==0 for F in ms)
            z=select(E,L,'4')
            assert bool(z)==yes
            covered[yes]+=1
    print('direct matching comparison',dict(covered))

if __name__=='__main__':
    compare_small()
    test_rigid()
    test_gadgets()
    test_old()
    test_release()
    for n in (6,12,18):
        test_family(n)
    print("OK")
