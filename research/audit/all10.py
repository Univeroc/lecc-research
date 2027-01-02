"""All connected cubic simple Class-1 graphs via two alternating factors."""
from pure import *
from itertools import combinations
import networkx as nx
def shapes(n,lo=4):
    if n==0:yield ()
    for i in range(lo,n+1,2):
        for tail in shapes(n-i,i): yield (i,)+tail
def generate(n):
    reps=[]
    count=0
    for sizes in shapes(n):
        F=set();a=0
        for size in sizes:
            F.update((i,i+1) for i in range(a,a+size-1))
            F.add((a,a+size-1));a+=size
        def match(U):
            if not U:yield ();return
            u=min(U)
            for v in U-{u}:
                if (u,v) not in F:
                    for tail in match(U-{u,v}):yield ((u,v),)+tail
        for M in match(set(range(n))):
            G=nx.Graph(sorted(F)+list(M))
            if not nx.is_connected(G):continue
            count+=1
            if not any(nx.is_isomorphic(G,H) for H in reps):reps.append(G)
    print(n,'labelled completions',count,'classes',len(reps))
    return reps
if __name__=='__main__':
    seeds=[(s,n,nx.Graph(e)) for s,n,e in seed()]
    for n in (4,6,8,10):
        C=Counter()
        for G in generate(n):
            e=sorted(tuple(sorted(x)) for x in G.edges())
            c=engine(e,n)
            if c():C['AT']+=1
            elif nx.is_bipartite(G):C['bipartite']+=1
            else:
                s=next(s for s,k,H in seeds if k==n and nx.is_isomorphic(G,H))
                C[s]+=1
                H=pure(e,c,first(e,c))
                assert covers(H,len(e))==0
        print(C)
