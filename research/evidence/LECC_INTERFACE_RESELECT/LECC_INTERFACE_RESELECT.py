"""LECC_INTERFACE_RESELECT.md, self-check. Python 3.11, NetworkX 3.6.1.
Checks edge identities, max flow and all actual lifts. No external data."""
from collections import Counter, defaultdict
from itertools import product, permutations
import networkx as nx

if not __debug__:
    raise RuntimeError("Run without -O")
R = (1, 2, 3)
F = frozenset(R)
A, U, V = (frozenset(t) for t in ((1, 3, 4), (1, 2, 4), (2, 3, 4)))
VERT = [V, F, F, F, A]
RING = [A, U, A, U, A]
PHASE = [
    ([1,2,1,2,3], [2,3,3,3,1]),
    ([3,2,3,2,1], [2,1,1,1,3]),
    ([3,1,3,1,4], [2,2,2,2,3])
]


def add(G,e,u,v,T,row):
    assert u!=v and e not in G and len(T)==3 and row in R
    G[e]=(u,v,T,row)


def incidence(G):
    g=defaultdict(list)
    for e,(u,v,_,_) in G.items():
        g[u].append(e)
        g[v].append(e)
    return g


def check(G,z=None):
    if z is not None:
        assert G.keys()==z.keys() and all(z[e] in G[e][2] for e in G)
    else:
        z={e:v[-1] for e,v in G.items()}
    adj=incidence(G)
    assert all(len({z[e] for e in es})==len(es)<=3 for es in adj.values())


def stats(G):
    check(G)
    a=incidence(G)
    g=nx.Graph((x[0],x[1]) for x in G.values())
    assert len(G)==g.number_of_edges()
    return (len(a),len(G),sum(len({G[e][2] for e in es})-1 for es in a.values()),
            nx.number_connected_components(g),dict(Counter(map(len,a.values()))))


def design(m,fano):
    assert m>=3 and m%2==1
    if fano:
        assert m==7
        lines=sorted({tuple(sorted((a-1,b-1,(a^b)-1)))
                      for a in range(1,8) for b in range(1,a)})
    else:
        lines=[(j,(j+1)%m,(j+2)%m) for j in range(m)]
    assert len(lines)==m and all(len(set(l))==3 for l in lines)
    inc=nx.Graph()
    lhs=[("l",j) for j in range(m)]
    for v,points in zip(lhs,lines):
        for j in points:
            inc.add_edge(v,j)
    assert all(d==3 for _,d in inc.degree)
    triples=[[] for j in range(m)]
    for i in (1,2,3):
        mat=nx.bipartite.hopcroft_karp_matching(inc,top_nodes=lhs)
        assert len(mat)==2*m
        for v in lhs:
            j=mat[v]
            triples[v[1]].append((j,i))
            inc.remove_edge(v,j)
    assert not inc.number_of_edges()
    return lines,triples


def build(m,fano=False,centres=True,delta=None):
    if delta is None:
        lines,triples=design(m,fano)
    else:
        assert not fano and delta in (0,1) and m%2 and m>=3
        triples=[[(j,1),((j+delta)%m,2),(j,3)] for j in range(m)]
        lines=None
    G,H,phi,words={}, {}, {}, {}
    B=set()
    duals=defaultdict(list)
    def vertex(h,j,k,i):
        return ("u",h,j,k,i%5)
    for h,j in product(range(2),range(m)):
        h1,j1=divmod((h*m+j+1)%(2*m),m)
        for i in range(5):
            for k in range(2):
                e=("ring",h,j,k,i)
                add(H,e,vertex(h,j,k,i),vertex(h,j,k,i+1),RING[i],[2,3,1,2,3][i])
                G[e]=H[e]
                B.add(e)
            add(H,("d",h,j,i),vertex(h,j,0,i),vertex(h1,j1,1,i) if i==0 else vertex(h,j,1,i),VERT[i],[1,1,2,3,1][i])
    def place(q,slots):
        straight=[("d",)+x for x in slots]
        ds=[H[e][3] for e in straight]
        arm=next(c for c in permutations(R,len(ds)) if all(x!=y for x,y in zip(c,ds)))
        n=len(slots)
        path=[]
        for t,slot in enumerate(slots):
            u,v,T,row=H[straight[t]]
            a,b=("a",)+slot,("b",)+slot
            l,r=("l",)+slot,("r",)+slot
            f,y,g=("f",)+slot,("m",)+slot,("g",)+slot
            add(G,l,u,a,T,row)
            add(G,r,b,v,T,row)
            add(G,f,("z",q,t),a,T,arm[t])
            add(G,g,b,("z",q,(t+1)%n),T,arm[t])
            add(G,y,a,b,T,6-arm[t]-row)
            path.extend([f,y,g])
            duals[q].append((("z",q,t),6-arm[t-1]-arm[t]))
        words[q]=straight,path
    for h,l in product(range(2),range(m)):
        place(("Q",h,l),[(h,j,i) for j,i in triples[l]])
    for j,i in product(range(m),(0,4)):
        place(("E",j,i),[(h,j,i) for h in range(2)])
    if centres:
        for l in range(m):
            for t,(u,d) in enumerate(duals["Q",0,l]):
                v,r=duals["Q",1,l][t]
                assert d==r
                e=("c",l,t)
                add(G,e,u,v,U,r)
                phi[e]=4
        for j,i in product(range(m),(0,4)):
            (u,d),(v,r)=duals["E",j,i]
            assert d==r
            e=("p",j,i)
            add(G,e,u,v,F,d)
            phi[e]=1 if i==0 else 2
    check(G)
    check(H)
    ins=incidence(G)
    for e,x in phi.items():
        assert x in G[e][2]
        for v in G[e][:2]:
            assert all(x not in G[f][2] for f in ins[v] if f!=e)
    assert stats(G)==(50*m, (75 if centres else 70)*m, (42 if centres else 32)*m,1,
                      {3:50*m} if centres else {2:10*m,3:40*m})
    assert stats(H)==(20*m,30*m,32*m,1,{3:20*m})
    assert all(H[e][2]==V for e in H if e[0]=="d" and e[-1]==0)
    ground=nx.Graph((H[e][0],H[e][1]) for e in B)
    assert all(len(c)==5 for c in nx.connected_components(ground))
    assert all(d==2 for _,d in ground.degree())
    return G,H,B,phi,words,lines


def paint(H,states):
    z={}
    for e in H:
        name,h,j,*tail=e
        z[e]=PHASE[states[h,j]][int(name=="d")][tail[-1]]
    check(H,z)
    return z


def blocked(H,B,z,words):
    endpoints=defaultdict(set)
    for e in B:
        for v in H[e][:2]:
            endpoints[v].add(z[e])
    owners={}
    locked={}
    for q,(ids,path) in words.items():
        if len(path)%2==0:
            continue
        required={H[e][2]-{z[e]} for e in ids}
        if len(required)!=1:
            continue
        P=next(iter(required))
        ports=[v for e in ids for v in H[e][:2]]
        if all(endpoints[v]==P for v in ports):
            locked[q]=P
            for v in ports:
                assert v not in owners
                owners[v]=q
    g=nx.Graph()
    g.add_nodes_from(locked)
    for e in B:
        a,b,T,_=H[e]
        u,v=owners.get(a),owners.get(b)
        if u!=v and u in locked and v in locked and T-(locked[u]|locked[v]):
            g.add_edge(u,v)
    return g


def allocate(words):
    flow=nx.DiGraph()
    L=[]
    for q,(ids,path) in words.items():
        if len(path)%2==0:
            continue
        L.append(q)
        flow.add_edge("source",q,capacity=2)
        for _,h,j,i in ids:
            assert len({t[i] for b,t in PHASE})==3
            flow.add_edge(q,(h,j),capacity=1)
            flow.add_edge((h,j),"target",capacity=2)
    amount,result=nx.maximum_flow(flow,"source","target",flow_func=nx.algorithms.flow.edmonds_karp)
    assert amount==2*len(L)
    G=nx.MultiGraph()
    G.add_nodes_from(j for j in flow if flow.has_edge(j,'target'))
    for q in L:
        a,b=sorted(j for j,k in result[q].items() if k)
        assert a!=b
        G.add_edge(a,b,key=q)
    assert max(dict(G.degree()).values())==2
    states={}
    for j in sorted(G):
        illegal={states[k] for k in G[j] if k in states}
        states[j]=min(set(range(3))-illegal)
    return states


def lift(G,H,B,z,phi,words,repair=False):
    adj=incidence(H)
    y={e:z[e] for e in B}
    y.update(phi)
    for q,(ids,path) in words.items():
        for e in ids:
            y[("l",)+e[1:]]=y[("r",)+e[1:]]=z[e]
        lists=[G[e][2]-{z[ids[j//3]]} for j,e in enumerate(path)]
        def extend(j,w):
            if j==len(path):
                return w if w[-1]!=w[0] else None
            for v in sorted(lists[j]):
                if not w or w[-1]!=v:
                    hit=extend(j+1,w+[v])
                    if hit is not None:
                        return hit
            return None
        colours=extend(0,[])
        if colours is None and repair:
            P=lists[0]
            assert len(P)==2 and all(t==P for t in lists) and len(path)%2
            j,k,x=next((j,k,x) for j,d in enumerate(ids)
                       for k,v in enumerate(H[d][:2])
                       for x in sorted(P-{z[f] for f in adj[v] if f in B}))
            d=ids[j]
            y[(("l","r")[k],)+d[1:]]=x
            p,step=3*j+2*k,1-2*k
            other,=P-{x}
            y[path[p]]=z[d]
            for a in range(1,len(path)):
                y[path[(p+a*step)%len(path)]]=other if a%2 else x
            continue
        assert colours is not None
        y.update(zip(path,colours))
    check(G,y)
    assert all(y[e]==z[e] for e in B)
    return y


def run(m,fano,centres):
    G,H,B,phi,words,lines=build(m,fano,centres)
    for phase in range(3):
        paint(H,{(h,j):phase for h in range(2) for j in range(m)})
    assert {t[0] for b,t in PHASE} == {2}
    start=paint(H,{(h,j):0 for h in range(2) for j in range(m)})
    paired=blocked(H,B,start,words)
    assert len(paired)==2*m
    assert all(u[1]==v[1] for u,v in paired.edges)
    mx=nx.max_weight_matching(paired,maxcardinality=True)
    assert len(mx)<m
    cert=allocate(words)
    z=paint(H,cert)
    assert not blocked(H,B,z,words)
    lift(G,H,B,z,phi,words)
    distance=sum(start[e]!=z[e] for e in B)
    assert distance>=m+1
    if fano:
        # A whole side. The other copy is identical, with no common endpoint.
        losses=Counter()
        for bits in product(range(2),repeat=m):
            colours=paint(H,{(h,j):bits[j] for h in range(2) for j in range(m)})
            unresolved=blocked(H,B,colours,words)
            assert len(unresolved)==2*sum(len({bits[i] for i in line})==1 for line in lines)
            losses[len(unresolved)//2]+=1
        assert min(losses)>0
        print("Fano binary locked circles per side",dict(sorted(losses.items())))
    else:
        # Use a path of m-1 opposite requirements, then test every triple.
        P=nx.Graph()
        P.add_edges_from((j,j+1) for j in range(m-1))
        assert nx.is_forest(P)
        bits=nx.bipartite.color(P)
        assert all(len({bits[j] for j in group})>1 for group in lines)
        binary=paint(H,{(h,j):bits[j] for h in range(2) for j in range(m)})
        lift(G,H,B,binary,phi,words)
    print("m",m,"Fano",fano,"centres",centres,"(V,E,J*,cc,degrees)",stats(G),stats(H),
          "locked",len(paired),"max pairs",len(mx),"changed by flow",distance,
          "remaining",len(blocked(H,B,z,words)))


def fixed_straights(m,delta,centres):
    G,H,B,phi,words,_=build(m,centres=centres,delta=delta)
    Q={q:ids for q,(ids,path) in words.items() if len(path)%2}
    ends={q:{v for e in ids for v in H[e][:2]} for q,ids in Q.items()}
    at={v:H[e][2] for ids in Q.values() for e in ids for v in H[e][:2]}
    assert len(at)==sum(map(len,ends.values()))
    adj=incidence(H)
    c=4
    safe={e for e in B if c in H[e][2] and all(c not in at.get(v,()) for v in H[e][:2])}
    options={}
    for q,S in ends.items():
        options[q]=sorted(e for e in safe if S.intersection(H[e][:2]))
        N={w for e in options[q] for v,w in permutations(H[e][:2]) if v in S}
        assert N
        if N.isdisjoint(S):
            # Edges disjoint from N have zero weight and can be dropped.
            J=nx.Graph()
            for a,b,T,_ in H.values():
                if c in T and a not in S and b not in S and (a in N or b in N):
                    J.add_edge(a,b,weight=int(a in N)+int(b in N))
            match=nx.max_weight_matching(J)
            score=sum(J[a][b]["weight"] for a,b in match)
            assert score<len(N)
    phases=[{(h,j):p for h in range(2) for j in range(m)} for p in range(3)]
    phases.append({(h,j):(h+j)%3 for h in range(2) for j in range(m)})
    distances=[]
    for state in phases:
        z=paint(H,state)
        given=z.copy()
        todo=blocked(H,B,z,words)
        if not delta:
            assert len(todo)==2*m and not todo.number_of_edges()
        while todo:
            q=min(todo)
            e=next(e for e in options[q] if all(z[f]!=c for v in H[e][:2] for f in adj[v]))
            z[e]=c
            check(H,z)
            now=blocked(H,B,z,words)
            assert set(now)<set(todo) and q not in now
            todo=now
        assert all(z[e]==given[e] for e in H if e not in B)
        lift(G,H,B,z,phi,words,repair=True)
        distances.append(sum(z[e]!=given[e] for e in B))
    z=paint(H,phases[0])
    paired=blocked(H,B,z,words)
    assert len(paired)==2*m and all(q[1]==r[1] for q,r in paired.edges)
    assert len(nx.max_weight_matching(paired,maxcardinality=True))==(m-1 if delta else 0)
    for h in (0,1):
        for j in range(0,m,2 if delta else 1):
            e=("ring",h,j,0,1)
            assert e in safe and z[e]!=4
            z[e]=4
    check(H,z)
    assert not blocked(H,B,z,words)
    actual=lift(G,H,B,z,phi,words,repair=True)
    start=paint(H,phases[0])
    cost=sum(actual[e]!=start[e] for e in B)
    assert cost==(m+1 if delta else 2*m)
    print("fixed straight",m,delta,centres,"greedy distances",distances,"exact all-zero cost",cost)


def forced_straight_changes(m):
    assert m%6==3
    G,H,B,phi,words,_=build(m,centres=False)
    targets={q:ids for q,(ids,path) in words.items() if q[0]=="Q" and q[-1]%3==0}
    slots={(h,j):i for ids in targets.values() for _,h,j,i in ids}
    assert len(slots)==2*m and len(targets)==2*m//3
    def replace_list(A0,e,T):
        x,y,_,r=A0[e]
        A0[e]=(x,y,T,r)
    for e in B:
        replace_list(G,e,F)
        replace_list(H,e,F)
    for ids,_ in words.values():
        for d in ids:
            _,h,j,i=d
            T=A if i==0 else U if i==4 else V if (i==3 and slots[h,j]==2) else F
            replace_list(H,d,T)
            for k in ("l","m","r","f","g"):
                replace_list(G,(k,h,j,i),T)
    assert set(L for x,y,L,r in H.values())=={F,A,U,V}
    check(G)
    check(H)
    alt={1:("31232","12311"),2:("23123","11231"),3:("32132","11321")}
    z={}
    for e in H:
        kind,h,j,*tail=e
        z[e]=int(alt[slots[h,j]][int(kind=="d")][tail[-1]])
    check(H,z)
    ins=incidence(H)
    assert set(targets)<=set(blocked(H,B,z,words))
    for ids in targets.values():
        for d in ids:
            assert z[d]==2 and H[d][2]==F
            for v in H[d][:2]:
                assert len(ins[v])==3 and all(e in B and H[e][2]==F for e in ins[v] if e!=d)
    ordinary={e:r for e,(x,y,T,r) in H.items()}
    check(H,ordinary)
    lift(G,H,B,ordinary,phi,words)
    print("frozen-straight obstruction",m,"forced changes >=",len(targets),"ordinary lift OK")


if __name__=="__main__":
    print("NetworkX",nx.__version__)
    for m in (3,5,17,51):
        run(m,False,True)
    run(7,True,True)
    run(7,True,False)
    for k,centres in ((5,False),(51,True)):
        for delta in (0,1):
            fixed_straights(k,delta,centres)
    for k in (3,21,51):
        forced_straight_changes(k)
    print("PASS")
