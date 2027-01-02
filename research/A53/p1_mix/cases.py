"""Rooted cubic shores by matching decompositions. Terminals 0,1,2."""
import sys, itertools, random
def match(a):
    if not a:
        yield ()
        return
    for i in range(1,len(a)):
        for rest in match(a[1:i]+a[i+1:]):
            yield ((a[0],a[i]),)+rest
def part(t,lo=2):
    if not t: yield ()
    for u in range(lo,t+1,2):
        for p in part(t-u,u):yield (u,)+p
def connected(n,E):
    touch={0}
    while True:
        last=len(touch)
        for i,j in E:
            if i in touch or j in touch: touch.update((i,j))
        if len(touch)==last:return last==n
def gen(n):
    # N0 U N1 is an even-length path from 0 to 1, with even cycles.
    # Use label 2 for each possible internal position, up to cycle symmetry.
    for t in range(2,n,2):
        for cycles in part(n-1-t):
            base=[0]+list(range(2,t+1))+[1]
            path=list(zip(base,base[1:]))
            c=t+1
            positions=base[1:-1]
            block=[]
            for k in cycles:
                if k not in block:positions.append(c)
                block.append(k)
                path.extend((c+i,c+(i+1)%k) for i in range(k))
                c+=k
            for z in positions:
                tab=list(range(n))
                tab[2],tab[z]=tab[z],tab[2]
                a=[tuple(sorted((tab[u],tab[v]))) for u,v in path]
                for m in match(tuple(i for i in range(n) if i!=2)):
                    e=tuple(sorted(a+list(m)))
                    if (0,2) not in e and connected(n,e):yield e
def uniq(n):
    # Exact graph isomorphism via subdivision, grouping by an invariant.
    import networkx as nx
    from networkx.algorithms.isomorphism import categorical_node_match
    same=categorical_node_match('tag',0)
    groups={}
    for e in sorted(set(gen(n)),key=lambda a:(-len(set(a)),a)):
        a=nx.Graph()
        for k in range(n):
            a.add_node(k,tag=(1 if k==1 else 2 if k<3 else 3))
        for k,(u,v) in enumerate(e,n):
            a.add_node(k,tag=4)
            a.add_edge(u,k)
            a.add_edge(v,k)
        color=[a.nodes[v]['tag'] for v in a]
        for _ in range(n):
            color=[hash((color[v],tuple(sorted(color[w] for w in a[v])))) for v in a]
        g=groups.setdefault(tuple(sorted(color)),[])
        if any(nx.is_isomorphic(a,b,node_match=same) for b in g): continue
        g.append(a)
        yield e
def rand(n,k,seed):
    rng=random.Random(seed)
    seen=set()
    while len(seen)<k:
        E=[]
        for i in range(3):
            v=[u for u in range(n) if u!=i]
            rng.shuffle(v)
            E.extend(tuple(sorted(x)) for x in zip(v[::2],v[1::2]))
        E=tuple(sorted(E))
        if (0,2) not in E and connected(n,E) and E not in seen:
            seen.add(E)
            yield E
if __name__=='__main__':
    n=int(sys.argv[1])
    C=uniq(n) if len(sys.argv)==2 else rand(n,*map(int,sys.argv[2:]))
    for e in C:print(n,*itertools.chain.from_iterable(e),flush=True)
