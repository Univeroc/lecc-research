"""Exact insertion costs and a sufficient release construction on simple cubic graphs.
Python 3.11 + NetworkX 3.6.1. Run with assertions enabled. Edges indexed from 0.
"""
from itertools import product, combinations
from collections import Counter, defaultdict
import networkx as nx
import random

def graph(E, ids):
    H=nx.Graph()
    for i in sorted(ids):
        x,y=E[i]
        assert x!=y and not H.has_edge(x,y)
        H.add_edge(x,y,i=i)
    return H

def neighbours(E, ids):
    inc=defaultdict(set)
    for i in ids:
        for x in E[i]:
            inc[x].add(i)
    return {i:(inc[x]|inc[y])-{i} for i,(x,y) in enumerate(E) if i in ids}

def check(E,L,C):
    used=defaultdict(set)
    for j,c in C.items():
        assert c in L[j]
        for v in E[j]:
            assert c not in used[v]
            used[v].add(c)

def shrink(D,A,C):
    return {i:D[i]-{C[j] for j in A[i] if j in C} for i in D}

def tree(H,D):
    r=min(H)
    p=dict(nx.bfs_predecessors(H,r))
    opt={}
    for v in reversed([r]+list(p)):
        kids=[u for u in H[v] if p.get(u)==v]
        edges=[H[v][u]['i'] for u in kids]
        choices=[None] if v==r else sorted(D[H[v][p[v]]['i']])
        opt[v]={}
        for t in choices:
            for colors in product(*(opt[u] for u in kids)):
                if t not in colors and len(set(colors))==len(colors):
                    opt[v][t]=dict(zip(kids,colors))
                    break
    if None not in opt[r]:
        return None
    C={}
    for v in [r]+list(p):
        t=None if v==r else C[H[v][p[v]]['i']]
        for u,c in opt[v][t].items():
            C[H[v][u]['i']]=c
    return C

def cycle(ids,D):
    for c in sorted(D[ids[0]]):
        opts=[{c:None}]
        for j in ids[1:]:
            opts.append({y:next(x for x in opts[-1] if x!=y)
                         for y in sorted(D[j]) if any(x!=y for x in opts[-1])})
        for t in opts[-1]:
            if t!=c:
                C={}
                for k in reversed(range(len(ids))):
                    C[ids[k]]=t
                    t=opts[k][t]
                return C
    return None

def finish(E,ids,D,blank=True):
    # For a connected set of edges with lists at least their line degrees.
    H=graph(E,ids)
    A=neighbours(E,ids)
    assert all(len(D[i])>=len(A[i]) for i in ids)
    def outside(reserve):
        order=sorted(reserve)
        seen=set(order)
        for j in order:
            for k in sorted(A[j]-seen):
                order.append(k)
                seen.add(k)
        assert seen==set(ids)
        C={}
        for j in reversed(order[len(reserve):]):
            C[j]=min(D[j]-{C[k] for k in A[j] if k in C})
        return C
    if nx.is_tree(H):
        C=tree(H,D)
    else:
        # A chordless cycle, allowing an arm to the outside.
        z=nx.cycle_basis(H)[0]
        while True:
            cut=next(((i,j) for i,j in combinations(range(len(z)),2)
                      if 1<j-i<len(z)-1 and H.has_edge(z[i],z[j])),None)
            if cut is None:
                break
            i,j=cut
            z=z[i:j+1]
        B=[H[x][y]['i'] for x,y in zip(z,z[1:]+z[:1])]
        arm=next((H[x][y]['i'] for x in z for y in H[x] if y not in z),None)
        if arm is None:
            C=cycle(B,D)
        else:
            C=outside(B+[arm])
            for c in sorted(D[arm]-{C[t] for t in A[arm] if t in C}):
                part=cycle(B,shrink({i:D[i] for i in B},A,{**C,arm:c}))
                if part is not None:
                    C.update(part)
                    C[arm]=c
                    break
            assert len(C)==len(ids)
    if C is None and blank:
        return outside([min(ids)])
    return C

def prepare(E,L,pins,ban=frozenset()):
    check(E,L,pins)
    A=neighbours(E,set(range(len(E))))
    D=shrink({i:set(L[i])-set(ban) for i in A if i not in pins},A,pins)
    A=neighbours(E,set(D))
    B={i for i in D if len(D[i])<len(A[i])}
    H=graph(E,D.keys()-B)
    parts=[sorted(H[u][v]['i'] for u,v in H.subgraph(X).edges)
           for X in nx.connected_components(H)]
    return A,D,B,parts

def score(E,L,pins,ban=frozenset(),zero_only=False):
    A,D,B,parts=prepare(E,L,pins,ban)
    best=None
    ids=sorted(B)
    for vals in product(*(sorted(D[i])+([] if zero_only else [None]) for i in ids)):
        C={i:t for i,t in zip(ids,vals) if t is not None}
        if any(C[i]==C[j] for i in C for j in A[i]&C.keys()):
            continue
        rest=shrink(D,A,C)
        for part in parts:
            sol=finish(E,part,rest,not zero_only)
            if sol is None:
                break
            C.update(sol)
        else:
            C.update(pins)
            check(E,L,C)
            if best is None or len(C)>len(best):
                best=C
            if len(C)==len(E):
                return 0,C
    if zero_only:
        return None,None
    assert best is not None
    return len(E)-len(best),best

def pins4(F):
    return {i:'4' for i in F}

def separation(E,L,F,a='4',sparse=True):
    P={i:a for i in F}
    A,D,B,parts=prepare(E,L,P,{a})
    covered={v for i in F for v in E[i]}
    Z=set(sum((list(e) for e in E),[]))-covered
    expected={i for i,(x,y) in enumerate(E) if
              (x in Z and y in Z) or ((x in Z or y in Z) and a in L[i])}
    assert expected==B and all(len(D[j])==3 for j in B if set(E[j])<=Z)
    assert not sparse or all(sum(v in E[j] for j in B)<=1 for v in Z)
    return Z,A,D,B,parts


def obstruction(E,D,A,part,B):
    # Return each possible family S_v in the report. The graph has maximum degree 3.
    H=graph(E,part)
    if not nx.is_tree(H) and not all(H.degree(v)==2 for v in H):
        return []
    if any(len(D[i])!=len(A[i]) for i in part):
        return []
    if not nx.is_tree(H):
        if len(H)%2==0:
            return []
        common=set.intersection(*(D[i] for i in part))
        candidates=[]
        for colors in combinations(sorted(common),2):
            T=set(colors)
            S={}
            for v in H:
                extra=[D[H[v][u]['i']]-T for u in H[v]]
                b=sum(v in E[j] for j in B)
                S[v]=extra[0] if b else set()
                if len(S[v])!=b:
                    break
            else:
                if all(not S[x]&S[y] and S[x]|S[y]|T==D[i] for x,y,i in H.edges(data="i")):
                    candidates.append(S)
        return candidates
    sizes={v:H.degree(v)-1+sum(v in E[j] for j in B) for v in H}
    r=E[part[0]][0]
    patterns=[]
    for subset in combinations(sorted(D[part[0]]),sizes[r]):
        S={r:set(subset)}
        for x,y in nx.bfs_edges(H,r):
            S[y]=D[H[x][y]['i']]-S[x]
        if (all(len(S[x])==sizes[x] for x in H)
            and all(not S[x]&S[y] and S[x]|S[y]==D[Eid]
                    for x,y,Eid in H.edges(data='i'))):
            patterns.append(S)
    return patterns

def blocks(E,B,D,A,parts):
    return [(p,obstruction(E,D,A,p,B)) for p in parts]

def by_pattern(E,L,P,ban=frozenset(),zero_only=False):
    A,D,B,parts=prepare(E,L,P,ban)
    tests=blocks(E,B,D,A,parts)
    ids=sorted(B)
    best=len(E)+1
    for vals in product(*(sorted(D[i])+([] if zero_only else [None]) for i in ids)):
        C=dict(zip(ids,vals))
        if any(C[i] is not None and C[i]==C[j] for i in C for j in A[i]&B):
            continue
        cost=vals.count(None)+sum(any(all(C[j] in S[v] for j in B for v in E[j] if v in S)
                                       for S in pats) for _,pats in tests)
        best=min(best,cost)
        if not best:
            break
    return best if best<=len(E) else None

def release(E,L,F,a='4'):
    Z,A,D,B,parts=separation(E,L,F,a)
    W=defaultdict(list)
    for j in sorted(B):
        for v in E[j]:
            W[v].append(j)
    resources={}
    for j in sorted(B):
        for v in E[j]:
            if v not in Z and len(W[v])==2:
                resources[j]=('pair',v)
        if j not in resources:
            resources[j]=('single',j)
    trees={}
    choices={}
    H=nx.Graph()
    required=set()
    source={}
    for i,part in enumerate(parts):
        K=graph(E,part)
        if nx.is_tree(K):
            leaves=[W[v][0] for v in K if K.degree(v)==1]
            assert len(leaves)>=2 and len(set(leaves))==len(leaves)
            trees[i]=(leaves,part)
            for j in leaves:
                assert j not in source
                source[j]=i
    for i,p in enumerate(parts):
        if i in trees:
            continue
        pat=obstruction(E,D,A,p,B)
        if not pat:
            continue
        S,=pat
        node=('odd',i)
        H.add_node(node)
        required.add(node)
        for v in S:
            if v not in Z:
                continue
            j,=W[v]
            assert j in resources
            for c in sorted(D[j]-S[v]):
                r=resources[j]
                slots=[r] if j not in source else [('tree',source[j],k)
                         for k in range(len(trees[source[j]][0])-1)]
                for slot in slots:
                    H.add_edge(node,slot)
                    choices[node,slot]=j,c
    C={}
    if required:
        M=nx.bipartite.maximum_matching(H,top_nodes=required)
        if not required<=M.keys():
            return None
        for node in required:
            j,c=choices[node,M[node]]
            assert j not in C
            C[j]=c
    pending={}
    for i,(leaves,part) in trees.items():
        j=next(j for j in leaves if j not in C)
        pending[j]=(i,part)
    for j in sorted(B-set(C)-set(pending)):
        C[j]=min(D[j]-{C[k] for k in A[j] if k in C})
    for j,(i,part) in pending.items():
        K=graph(E,part)
        pats=[S for S in obstruction(E,D,A,part,B)
              if all(S[x]&D[W[x][0]] for x in K if K.degree(x)==1)]
        v,=[x for x in E[j] if x in K and K.degree(x)==1]
        for c in sorted(D[j]):
            C[j]=c
            if not any(all(C[W[x][0]] in S[x] for x in K if K.degree(x)==1)
                       for S in pats):
                break
        else:
            raise AssertionError('No escape at the last leaf')
    rest=shrink(D,A,C)
    for p in parts:
        sol=finish(E,p,rest,False)
        assert sol is not None
        C.update(sol)
    C.update({i:a for i in F})
    check(E,L,C)
    assert len(C)==len(E) and {j for j,c in C.items() if c==a}==set(F)
    return C


def decide(E,L,F,a='4',fixed=None):
    # Exact polynomial zero-test for the sparse case. F must be maximal in G_a.
    Z,A,D,B,parts=separation(E,L,F,a,fixed is None)
    fixed={} if fixed is None else fixed
    W=defaultdict(list)
    for j in sorted(B):
        for x in E[j]:
            W[x].append(j)
    # Merge pairs with identical two-element domains using opposite readings.
    var={j:j for j in B}
    read={j:{x:x for x in D[j]} for j in B}
    clauses=[]
    for v in W:
        if v in Z:
            if len(W[v])>1:
                assert all(j in fixed for j in W[v])
            continue
        if len(W[v])!=2:
            continue
        j,k=W[v]
        assert v not in Z and len(D[j])==len(D[k])==2
        same=D[j]&D[k]
        if len(same)==2:
            var[k]=j
            x,y=sorted(same)
            read[k]={x:y,y:x}
        elif same:
            clauses.append({j:D[j]-same,k:D[k]-same})
    dom={j:set(D[j]) for j in var.values()}
    for j,c in fixed.items():
        dom[var[j]]&={t for t,y in read[j].items() if y==c}
        if not dom[var[j]]:
            return None
    forest={}
    def clause(S):
        result=defaultdict(set)
        for v in S:
            for j in W[v]:
                result[var[j]].update(c for c,y in read[j].items() if y not in S[v])
        return dict(result)
    for i,(p,pats) in enumerate(blocks(E,B,D,A,parts)):
        pats=[S for S in pats if all(any(read[j][c] in S[v] for c in dom[var[j]])
                                    for v in S for j in W[v])]
        if len(pats)==1:
            clauses.append(clause(pats[0]))
        elif pats:
            K=graph(E,p)
            assert nx.is_tree(K) and len(pats)==2
            leaves=[W[v][0] for v in K if K.degree(v)==1]
            assert len(set(leaves))==len(leaves)>=2
            assert all(var[j]==j and len(dom[j])==2 for j in leaves)
            forest[i]=(leaves,[clause(S) for S in pats])
    def reduce_row(row):
        kept={}
        for j,good in row.items():
            if dom[j]<=good:
                return None
            if dom[j]&good:
                kept[j]=dom[j]&good
        return kept
    while True:
        for i,(leaves,rows) in list(forest.items()):
            active=[r for r in rows if reduce_row(r) is not None]
            if len(active)<2:
                clauses.extend(active)
                del forest[i]
            else:
                assert all(len(dom[j])==2 for j in leaves)
        clauses=[z for r in clauses if (z:=reduce_row(r)) is not None]
        if any(not r for r in clauses):
            return None
        unit=next((r for r in clauses if len(r)==1),None)
        if unit is None:
            break
        j,=unit
        dom[j]&=unit[j]
    slots={j:[('v',j)] for j in dom}
    for i,(leaves,_) in forest.items():
        for j in leaves:
            slots[j]=[('t',i,k) for k in range(len(leaves)-1)]
    H=nx.Graph()
    choices={}
    required=set(range(len(clauses)))
    H.add_nodes_from(required)
    for i,row in enumerate(clauses):
        for j,good in row.items():
            for slot in slots[j]:
                H.add_edge(i,slot)
                choices[i,slot]=j,min(good)
    values={}
    if required:
        M=nx.bipartite.maximum_matching(H,top_nodes=required)
        assert required<=M.keys()
        for i in sorted(required):
            j,c=choices[i,M[i]]
            assert j not in values
            values[j]=c
    for i,(leaves,rows) in forest.items():
        j=next(k for k in leaves if k not in values)
        for k in leaves:
            values.setdefault(k,min(dom[k]))
        for c in sorted(dom[j]):
            values[j]=c
            if all(any(values[k] in r.get(k,set()) for k in leaves) for r in rows):
                break
        else:
            raise AssertionError('leaf cannot be repaired')
    C={j:read[j][values.get(var[j],min(dom[var[j]]))] for j in B}
    rest=shrink(D,A,C)
    for p in parts:
        sol=finish(E,p,rest,False)
        assert sol is not None
        C.update(sol)
    C.update({i:a for i in F})
    check(E,L,C)
    assert len(C)==len(E) and {j for j,c in C.items() if c==a}==set(F)
    return C

def extended(E,L,F,a='4'):
    Z,A,D,B,parts=separation(E,L,F,a,False)
    raw={v:{j for j in B if v in E[j]} for v in Z}
    ids=sorted({j for v in Z if len(raw[v])>1 for j in raw[v]})
    for vals in product(*(sorted(D[j]) for j in ids)):
        C=dict(zip(ids,vals))
        if any(C[i]==C[j] for i in C for j in A[i]&C.keys()):
            continue
        sol=decide(E,L,F,a,C)
        if sol is not None:
            return sol
    return None

def family(m):
    # Each pair of consecutive modules has the same designated missing colour.
    n=8*m
    Q=set('1234')
    E,L,R,F=[],[],[],set()
    def add(x,y,S,r,take=False):
        if take:
            assert '4' in S
            F.add(len(E))
        E.append((x,y))
        L.append(set(S))
        R.append(r)
    # ordinary rows in the two cycles
    inner='01012'
    t='12220'
    p,q,cross='00001','21112','22210'
    for i in range(n):
        a='1234'[(i//2)%4]
        T={'1':'124','2':'234','3':'134','4':'124'}[a]
        h=15*i
        for j in range(5):
            k=(j+1)%5
            add(h+j,h+k,T,inner[j],j==0)
            add(h+j,h+5+j,T,t[j],j>=2)
            add(h+5+j,h+10+j,Q-{a},p[j],j<2 and a!='4')
            add(h+10+j,h+5+k,Q-{a},q[k])
            if (i%2==0)==(j<3):
                add(h+10+j,15*((i+1)%n)+10+j,
                    Q-{a} if j==2 else '134',
                    cross[j],(j<2 and a=='4') or
                    (j==2 and a!='4') or j>=3)
    return E,L,R,F


def brute(E,L,P,ban):
    # Independent all-edge search, no line graph, no decomposition.
    used=defaultdict(set)
    for i,c in P.items():
        for x in E[i]:
            assert c in L[i] and c not in used[x]
            used[x].add(c)
    todo=set(range(len(E)))-P.keys()
    def step(budget):
        if not todo:
            return True
        def avail(i):
            x,y=E[i]
            return L[i]-used[x]-used[y]-ban
        i=min(todo,key=lambda j:len(avail(j)))
        todo.remove(i)
        for c in sorted(avail(i)):
            for x in E[i]:
                used[x].add(c)
            if step(budget):
                return True
            for x in E[i]:
                used[x].remove(c)
        if budget and step(budget-1):
            return True
        todo.add(i)
        return False
    return next(j for j in range(len(todo)+1) if step(j))

def small():
    rng=random.Random(127)
    Gs=[nx.complete_graph(4),nx.circular_ladder_graph(3),nx.complete_bipartite_graph(3,3),
        nx.cubical_graph(),nx.circular_ladder_graph(5)]
    cnt=Counter()
    for h in range(360):
        E=list(Gs[h%5].edges)
        Q=set('1234' if h%4 else '12345')
        L=[set(rng.sample(sorted(Q),3)) for e in E]
        P={}
        for j in rng.sample(range(len(E)),len(E)):
            if rng.random()<.6:
                continue
            left=L[j]-{c for i,c in P.items() if set(E[i])&set(E[j])}
            if left:
                P[j]=rng.choice(sorted(left))
        if not P:
            P={0:min(L[0])}
        for ban in [set(),{'4'}]:
            gap=brute(E,L,P,ban)
            assert gap==score(E,L,P,ban)[0],(E,L,P,ban,gap)
            assert gap==by_pattern(E,L,P,ban),(E,L,P,ban,gap)
            cnt[gap]+=1
    print('random pinned / both conventions',sorted(cnt.items()))

def stress():
    # Fixed eligible matching in K4 covering two vertices. Extra colors only on B.
    E=[(0,1),(2,3),(0,2),(0,3),(1,2),(1,3)]
    vals=[set('1234')-{v} for v in '1234']
    stats=Counter()
    for parts in product(vals,repeat=5):
        L=[set('124')]+list(parts)
        P={0:'4'}
        gap=brute(E,L,P,set())
        assert gap==score(E,L,P)[0]==by_pattern(E,L,P)
        stats[gap]+=1
    print('all K4 with 01 fixed and L01=124',sorted(stats.items()))
    # Two triangles linked by a path with three matched edges as in STAR_EXTENSION.
    E=[tuple(map(int,s)) for s in '01 02 12 03 45 46 56 47 37 15 27 63'.split()]
    L=[set(s) for s in '123 123 124 134 123 123 124 234 124 124 124 124'.split()]
    F={9,10,11}
    P=pins4(F)
    assert release(E,L,F) is None
    assert brute(E,L,P,set())==score(E,L,P)[0]==by_pattern(E,L,P)==1
    assert brute(E,L,{},set())==0
    print('returning triangles pinned=1, free=0')
    tot=Counter()
    for S in product(vals,repeat=3):
        for B1,B2 in product(vals[:3],repeat=2):
            J=L.copy()
            J[2],J[6],J[8]=S
            J[3],J[7]=B1,B2
            k=brute(E,J,P,set())
            assert k==score(E,J,P)[0]==by_pattern(E,J,P)
            out=release(E,J,F)
            if out is not None:
                assert k==0
            assert (decide(E,J,F) is not None)==(k==0)
            tot[k,out is not None]+=1
    print('triangle variants (gap, Hall success)',sorted(tot.items()))


def select(E,L,a):
    G=graph(E,range(len(E)))
    S=graph(E,[j for j in range(len(E)) if a in L[j]])
    S.add_nodes_from(G)
    I={v for v in G if S.degree(v)==0}
    if any(len(I&set(G[v]))>1 for v in I):
        return None
    U={v for v in G if S.degree(v)==1 and not set(G[v])&I}
    # Sufficient version: allow all of U if independent, else use an independent subset.
    V=set()
    for v in sorted(U):
        if not V&set(G[v]):
            V.add(v)
    W=set(G)-I-V
    for x,y in S.edges:
        S[x][y]['weight']=int(x in W)+int(y in W)
    M=nx.max_weight_matching(S,maxcardinality=True)
    if not W<={x for e in M for x in e}:
        return None
    F={S[u][v]['i'] for u,v in M}
    C=decide(E,L,F,a)
    return None if C is None else (F,C)

def experiments():
    for m in (1,2,3):
        E,L,R,F=family(m)
        G=graph(E,range(len(E)))
        check(E,[set('012')]*len(E),dict(enumerate(R)))
        assert nx.is_connected(G) and all(G.degree(v)==3 for v in G)
        stats=[]
        for a in '1234':
            S=graph(E,[i for i in range(len(E)) if a in L[i]])
            M=nx.max_weight_matching(S,maxcardinality=True)
            stats.append(len(M))
            for i in range(8*m):
                if '1234'[(i//2)%4]==a:
                    h=i*15
                    assert all(set(S[h+j+5])=={h+j} for j in range(5))
                    assert all(G[h+j][h+5+j]['i'] not in F or a!='4' or j>=2 for j in range(5))
            assert len(M)<60*m
        assert stats[-1]==59*m and len(F)==57*m
        C=decide(E,L,F)
        assert C is not None and release(E,L,F) is not None
        bad={G[15*i+j][15*i+5+j]['i'] for i in range(8*m) for j in range(5)}
        bad.update(k for k,(x,y) in enumerate(E) if x%15>=10 and y%15>=10 and '4' in L[k])
        assert len(bad)==stats[-1]
        # explicit upper bound witness for this max matching: take all spokes,
        # except outside the 4 modules where the target F already covers perfectly.
        maxF={k for k in F if (min(E[k])//15//2)%4!=3 or min(E[k])%15>=10}
        maxF.update(k for k in bad if (min(E[k])//15//2)%4==3)
        assert len(maxF)==59*m
        Z,A,D,B,parts=separation(E,L,maxF)
        assert len(B)==m
        for s in range(2*m+1):
            mix=set(maxF)
            for i in [i for i in range(8*m) if i%8>=6][:s]:
                h=15*i
                mix.remove(G[h][h+5]['i'])
                mix.remove(G[h+1][h+6]['i'])
                mix.add(G[h][h+1]['i'])
            assert len(mix)==59*m-s
            P=pins4(mix)
            for i in range(8*m):
                if i%8<6:
                    continue
                h=15*i
                def put(x,y,c):
                    j=G[x][y]['i']
                    assert j not in P
                    P[j]=c
                if G[h][h+1]['i'] in mix:
                    put(h,h+5,'1')
                    put(h+1,h+6,'2')
                for j in range(1,5):
                    put(h+j,h+(j+1)%5,'12'[(j-1)%2])
                for j in range(5):
                    put(h+5+j,h+10+j,'2131232123'[2*j])
                    put(h+10+j,h+5+(j+1)%5,'2131232123'[2*j+1])
                if i%2==0:
                    put(h+12,h+27,'1')
            check(E,L,P)
            assert score(E,L,P)[0]==2*m-s
            if m==1 or s==0:
                assert score(E,L,pins4(mix))[0]==2*m-s
            if s==2*m:
                assert mix==F
        print('gaps with witnesses',list(range(2*m,-1,-1)))
        print('family',len(G),'matching numbers',stats,'gap at maxF',2*m,
              'successful size',len(F),'exits',len(G)-2*len(F))
    # Old cube example with every colour absent somewhere.
    E=[(i,4+j) for i in range(4) for j in range(4) if i!=j]
    L=[set('1234')-{str(x+1)} for x,y in E]
    print('row cube sparse choices',sum(select(E,L,a) is not None for a in '1234'))
    for a in '1234':
        K=graph(E,[j for j in range(len(E)) if a in L[j]])
        F={K[u][v]['i'] for u,v in nx.max_weight_matching(K,maxcardinality=True)}
        assert extended(E,L,F,a) is not None
    print('row cube successful with branching',4)
    # Random simple examples where the sparse hypothesis holds by construction.
    rng=random.Random(79)
    stats=Counter()
    for _ in range(400):
        n=rng.choice([6,8,10,12,14])
        G=nx.random_regular_graph(3,n,seed=rng.randrange(1000000))
        E=list(G.edges)
        if not nx.is_connected(G):
            continue
        F={E.index((u,v)) if (u,v) in E else E.index((v,u))
           for u,v in nx.max_weight_matching(G,maxcardinality=True)}
        for i in rng.sample(sorted(F),rng.randint(1,min(4,len(F)))):
            F.remove(i)
        Z=set(G)-{v for i in F for v in E[i]}
        if any(len(Z&set(G[v]))>1 for v in Z):
            continue
        Q='12356' if n%4 else '123'
        L=[set(rng.sample(Q,2))|{'4'} if (i in F or (x not in Z and y not in Z))
           else set(rng.sample(Q,3)) for i,(x,y) in enumerate(E)]
        # Q uses no 4 for randomly released edges.
        C=decide(E,L,F)
        val=brute(E,L,pins4(F),set())
        assert (val==0)==(C is not None)
        stats[val]+=1
    print('random paired exits',sorted(stats.items()))
    cnt=Counter()
    for _ in range(390):
        n=rng.choice([4,6,8,10,12])
        E=list(nx.random_regular_graph(3,n,seed=rng.randrange(1000000)).edges)
        L=[set(rng.sample('1234' if n%4 else '12345',3)) for e in E]
        F=set()
        used=set()
        for j in rng.sample(range(len(E)),len(E)):
            if '4' in L[j] and not used&set(E[j]):
                F.add(j)
                used.update(E[j])
        out=extended(E,L,F)
        g=brute(E,L,pins4(F),set())
        assert (out is not None)==(g==0)
        cnt[g]+=1
    print('maximal matching tests',sorted(cnt.items()))

if __name__=='__main__':
    stress()
    small()
    experiments()
    print('OK')
