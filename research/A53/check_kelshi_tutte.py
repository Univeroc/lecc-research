"""Python 3.11, NetworkX 3.6.1. Fixed labelled example, run without -O."""
from itertools import combinations,product
from collections import Counter
import networkx as nx
H="01 12 23 34 45 56 67 70".split()
W="AB BC CD DE EF FG GH HI IJ JA".split()
ports="1A 2B 3C 5H 6F 7E".split()
M=['04']+ports+['DI','GJ']
E=H+W+M
L=dict(zip(E,"124 124 124 134 134 134 124 124 234 234 234 124 124 234 123 234 123 234 123 124 124 124 124 134 124 124 124".split()))
G=nx.Graph(list(map(tuple,E)))
def solve(ids,pins,holes=0):
    used={x:set()for x in G}
    def rec(todo,cost,cur):
        if not todo:
            if not cost: yield cur.copy()
            return
        def options(f):
            return ({pins[f]} if f in pins else set(L[f]))-used[f[0]]-used[f[1]]
        j=min(todo,key=lambda f:(f not in pins,len(options(f)),f))
        u,v=j
        for col in sorted(options(j)):
            used[u].add(col);used[v].add(col)
            cur[j]=col
            yield from rec(todo-{j},cost,cur)
            used[u].remove(col);used[v].remove(col)
        if cost and j not in pins:
            cur[j]='-'
            yield from rec(todo-{j},cost-1,cur)
    yield from rec(set(ids),holes,{})

def ordinary():
    assert len(E)==27==G.number_of_edges() and len(L)==27
    assert len(G)==18 and set(dict(G.degree).values())=={3}
    labels={f:k%2+1 for ring in (H,W) for k,f in enumerate(ring)}
    labels.update(dict.fromkeys(M,0))
    assert all({labels[e] for e in E if v in e}=={0,1,2} for v in G)
    assert [e for e in M if '4' not in L[e]]==['04']
    assert all('4' in L[e] for e in H)
    assert not nx.is_bipartite(G.subgraph("01234567"))
    assert nx.girth(G)==4
    for x,y in combinations(list(G.edges),2):
        R=G.copy()
        R.remove_edges_from([x,y])
        assert nx.is_connected(R)
        for e in list(nx.bridges(R)):
            R.remove_edge(*e)
            assert min(map(len,nx.connected_components(R)))==1
            R.add_edge(*e)

def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset,combinations(s,k))

def capacity():
    # In this instance J is an induced subgraph of the inner 8-cycle.
    T={'0','4'}
    B=set('123567')
    Q=nx.Graph(list(map(tuple,H)))
    pairs=set()
    for active in subsets(sorted(B)):
        if len(active) not in (0,2):
            continue
        R=Q.subgraph(T|active)
        mat=nx.max_weight_matching(R,maxcardinality=True)
        if len(mat)*2==len(R):
            pairs.add(''.join(sorted(active)))
    assert pairs=={'13','15','37','57'}
    stats=Counter()
    for D in subsets(sorted(B)):
        J=Q.subgraph(set(Q)-D)
        A=sorted(B-D)
        Jp=J.copy()
        ds=list(range(len(A)))
        Jp.add_nodes_from(ds)
        Jp.add_edges_from(combinations(ds,2))
        Jp.add_edges_from(product(A,ds))
        ok=2*len(nx.max_weight_matching(Jp,maxcardinality=True))==len(Jp)
        assert ok==any(D.isdisjoint(p) for p in pairs)
        cuts=[]
        for S in subsets(sorted(J)):
            bad=[c for c in nx.connected_components(J.subgraph(set(J)-S))
                 if len(c)%2 and c<=T]
            if len(bad)>len(S):
                Z=set().union(S,D,*bad)
                b=nx.cut_size(G,Z)
                assert 3<=b<=3*len(D)-1
                cuts.append((Z,b))
        assert ok==(not cuts)
        if set(D)=={'1','7'}:
            assert (set("017"),5) in cuts
        stats[ok]+=1
    print('capacity pairs:',sorted(pairs),'all 64 exclusions:',dict(stats))
    return sorted(pairs)

def verify():
    ordinary()
    pairs=capacity()
    common={'2B','6F','DI','GJ'}
    target={'13':({'12':4,'21':4},{'11':18},0,600),
            '15':({'11':2,'12':3,'21':5,'22':8},{'11':6,'12':5},27,None),
            '37':({'11':2,'12':1,'21':3,'22':2},{},0,126),
            '57':({'11':3,'12':3,'21':6,'22':3},{},0,201)}
    for key in pairs:
        active=[p for p in ports if p[0] in key]
        assert ''.join(p[0] for p in active)==key
        matching=[f for f in H if set(f)<=set('04'+key)]
        assert len(matching)==2
        fixed=dict.fromkeys(set(matching+ports+['DI','GJ'])-set(active),'4')
        assert common<=fixed.keys()
        assert all(c in L[f] for f,c in fixed.items())
        def table(edges):
            return Counter(''.join(z[f] for f in active)
                 for z in solve(edges+ports,fixed) if all(z[f]!='4' for f in active))
        I=table(H+['04'])
        O=table(W+['DI','GJ'])
        want_i,want_o,n,missing=target[key]
        assert I==want_i and O==want_o
        full=list(solve(E,fixed))
        assert len(full)==n==sum(I[x]*O[x] for x in I)
        if missing is not None:
            assert sum(1 for _ in solve(E,fixed,1))==missing
        print(key,'inside',dict(sorted(I.items())),'outside',dict(sorted(O.items())),
              'R',int(n==0),'full',n,'one blank if blocked',missing)
        if n:
            s='421343122321232313114414444'
            assert dict(zip(E,s)) in full
            print('witness',s[:8],s[8:18],s[18:])
    assert not any(solve(E,dict.fromkeys(M[1:],'4')))
    print('NetworkX',nx.__version__,'OK')

if __name__=='__main__':
    verify()
