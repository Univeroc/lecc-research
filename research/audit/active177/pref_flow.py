"""Flow completion and recursive Boolean splits. Python 3.11 and NetworkX 3.6."""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
import networkx as nx

def conflicts(E,L):
    S=defaultdict(list)
    for e,(u,v) in enumerate(E):
        assert u!=v; S[u].append(e);S[v].append(e)
    return {(e,f) for incident in S.values() for e,f in combinations(incident,2) if L[e]&L[f]}

def complete(F,L,P):
    """P is a set of forced arcs, one direction per prescribed pair."""
    F={tuple(sorted(x)) for x in F}
    pairs={tuple(sorted(a)) for a in P}
    assert pairs<=F and len(pairs)==len(P)
    free=F-pairs
    cap=Counter({e:len(l)-1 for e,l in enumerate(L)})
    for e,f in P: cap[e]-=1
    if any(v<0 for v in cap.values()): return None
    G=nx.DiGraph();s,t='in','out';G.add_nodes_from([s,t])
    for e,b in cap.items(): G.add_edge(e,t,capacity=b)
    for pair in free:
        G.add_edge(s,pair,capacity=1)
        for e in pair: G.add_edge(pair,e,capacity=1)
    val,h=nx.maximum_flow(G,s,t)
    if val!=len(free): return None
    D=nx.DiGraph();D.add_nodes_from(range(len(L))); D.add_edges_from(P)
    for e,f in free: D.add_edge(e,f) if h[e,f][e] else D.add_edge(f,e)
    assert all(D.out_degree(e)<len(l) for e,l in enumerate(L))
    return D

def branch_solve(D,L,priority):
    """A valid split tree with one singleton peeled at each stage.
    General two-child steps are in split(), no closure of local links."""
    assert set(priority)==set.union(*L)
    ans={}; now=set(D)
    for c in priority:
        if not now:break
        A={e:L[e]&{c} for e in now}; B={e:L[e]-{c} for e in now}
        X=split(D.subgraph(now),A,B)
        if X is None:return None
        for e in X: ans[e]=c
        now-=X
        for e in now:L[e]=B[e]
    assert not now
    return ans

def split(D,A,B):
    """D is the restriction of the initial conflict digraph to a current class.
    A,B are restricted lists, indexed by the real edge."""
    used=Counter(); h=Counter(); T=nx.DiGraph(); T.add_nodes_from(D)
    for e,f in D.edges:
        l=bool(A[e]&A[f]); r=bool(B[e]&B[f])
        if l or r: used[e]+=1
        if l and r: T.add_edge(e,f)
        elif l: h[e]+=1
    assert all(used[e]<len(A[e])+len(B[e]) for e in D)
    x={}
    for C in nx.strongly_connected_components(T): # Verify reverse topological ordering below
        U=T.subgraph(C).to_undirected()
        if not nx.is_bipartite(U):return None
        side=nx.bipartite.color(U); x.update(side)
        for _ in range(len(C)+1):
            y={e:int(h[e]+sum(x[f] for f in T[e])<len(A[e])) for e in C}
            if all(x[e]==y[e] for e in C):break
            assert all((x[e]^side[e])<=(y[e]^side[e]) for e in C)
            x.update(y)
        else: raise AssertionError('nonconvergence')
    X={e for e in D if x[e]}
    for e in D:
        R=A if e in X else B
        assert len(R[e])>sum(x[f]==x[e] and bool(R[e]&R[f]) for f in D[e])
    return X

def example(m):
    """Construct a cubic graph where no original admissible strict comparison
    tree can work but the Boolean split theorem with cyclic stars succeeds."""
    assert m>=12 and m%6==0
    E=[]; L=[]; row=[]; P=set()
    def add(u,v,T,r):
        E.append((u,v)); L.append(set(T));row.append(r%3); return len(E)-1
    def tri(e,f,g): P.update([(e,f),(f,g),(e,g)])
    def cycle(e,f,g): P.update([(e,f),(f,g),(g,e)])
    def a(i): return i%m
    def b(i): return m+(i%m)//2
    def T(i):return {a(i-1),a(i),b(i)}
    U=[];V=[];C=[];S=[];W=[]
    for i in range(m):
        g=i-i%3
        U.append(add(('x',i),('y',i),T(i),i))
        V.append(add(('x',i),('z',i),T(i),i-1))
        C.append(add(('y',i),('z',i),T(i),i+1))
        S.append(add(('z',i),('y',(i+1)%m),T(i) if b(i)==b(i+1) else {a(i),b(i),b(i+1)},i))
        wl={a(i)}|{a(g+3+j) for j in range(3) if j!=i%3}
        W.append(add(('x',i),('d',g),wl,i+1))
    for i in range(m):
        cycle(U[i],V[i],W[i])
        tri(S[i-1],U[i],C[i])
        tri(C[i],V[i],S[i])
        if i%3==0:cycle(*W[i:i+3])
    F=conflicts(E,L); H=nx.Graph((e,f) for e,f in F if len(L[e]&L[f])>=2)
    assert len(F)==2*len(E) and min(dict(H.degree).values())>=3
    assert all(row[e]!=row[f] for e,f in F)
    assert all(any(c in L[f] for f in [other for pair in F if e in pair for other in pair if other!=e])
               for e,T0 in enumerate(L) for c in T0)
    for c in set.union(*L):
        G=nx.Graph(E[e] for e in range(len(E)) if c in L[e])
        assert any(sum(nx.triangles(G.subgraph(A)).values())>=6 for A in nx.connected_components(G))
    D=complete(F,L,P)
    assert D is not None and not nx.is_directed_acyclic_graph(D.edge_subgraph([(e,f) for e,f in D.edges if H.has_edge(e,f)]))
    ans=branch_solve(D,L.copy(),sorted(set.union(*L)))
    assert ans and all(ans[e] in L[e] for e in ans) and all(ans[e]!=ans[f] for e,f in F)
    print('family',m,'vertices',len(set().union(*map(set,E))),'edges',len(E),'colours',len(set(ans.values())))

def tiny():
    # Every orientation on a triangle with nonempty lists from a three-name palette.
    poss=[set(c) for r in (1,2,3) for c in combinations(range(3),r)]
    F=list(combinations(range(3),2))
    count=solved=miss=0
    for signs in product([0,1],repeat=3):
        D=nx.DiGraph([(e,f) if s else (f,e) for (e,f),s in zip(F,signs)])
        for L in product(poss,repeat=3):
            if any(sum(bool(L[e]&L[f]) for f in D[e])>=len(L[e]) for e in D):continue
            count+=1; ans=branch_solve(D,list(L),sorted(set.union(*L)))
            if ans is None:miss+=1;continue
            solved+=1;assert len(set(ans.values()))==3 and all(ans[e] in L[e] for e in D)
    print('exhaustive triangle',count,solved,miss)

def flow_test():
    # Every partial orientation of K4. Compare feasible extensions against brute force.
    F=list(combinations(range(4),2)); cnt=0
    for L in [[{0,1},{0,1},{0,1,2},{0,1,2}],[{0,1,2}]*4]:
        for s in product([-1,0,1],repeat=len(F)):
            P={(e,f) if b>0 else (f,e) for (e,f),b in zip(F,s) if b!=0}
            free=[a for a,b in zip(F,s) if not b]
            c=Counter(e for e,f in P)
            ok=any(all(c[e]+w.count(e)<len(L[e]) for e in range(4)) for w in product(*free))
            assert (complete(F,L,P) is not None)==ok
            cnt+=1
    print('flow completion',cnt)

def high_k():
    rng=Random(548)
    for k in (3,4,5,6,7,8,9,12,15,17):
        n=k+1 if k%2 else k+2
        E=[(i,j) for i,j in combinations(range(n),2) if k%2 or (i^1)!=j]
        S=defaultdict(list)
        for e,(u,v) in enumerate(E):S[u].append(e);S[v].append(e)
        B=set()
        for es in S.values():
            assert len(es)==k
            rng.shuffle(es)
            B.update(tuple(sorted(x)) for x in zip(es[::2],es[1::2]))
        L=[{0} for _ in E]
        for i,(e,f) in enumerate(sorted(B)):
            L[e].add(i+1);L[f].add(i+1)
        idx=len(B)+1
        for l in L:
            while len(l)<k:l.add(idx);idx+=1
        F=conflicts(E,L); P={(e,f) if rng.getrandbits(1) else (f,e) for e,f in B}
        D=complete(F,L,P);assert D is not None
        # Isolating colour 0 uses every doubly overlapping pair, which form a graph of maximum degree two.
        for e,f in sorted(B):
            if (e,f) not in P: break
        # Use a single global order to test the sufficient criterion in all cases.
        D=complete(F,L,B)
        ans=branch_solve(D,L.copy(),sorted(set.union(*L)))
        assert ans and all(ans[e] in L[e] for e in D) and all(ans[e]!=ans[f] for e,f in F)
        print('k',k,'vertices',n,'edges',len(E),'strong pairs',len(B))
if __name__=='__main__':
    for m in [12,18,24,36]:example(m)
    tiny();flow_test();high_k()
