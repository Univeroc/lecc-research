"""Independent positive-certificate checks. Standard library only, no SAT."""
from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
from json import loads

def verify(n,P,d):
    edges=d['edges']; branch=d['branch']; sign=d['signs']; col=d['color']
    assert d['group0']==[0,P]
    assert len(edges)==len(branch)==len(col)==3*n//2
    inc=defaultdict(list); groups=[{0,P},set(range(4))-{0,P}]
    assert len({frozenset(e[:2]) for e in edges})==len(edges)
    L={}
    for e,(u,v,omit,row) in enumerate(edges):
        assert u!=v and branch[e] in (0,1)
        inc[u].append(e); inc[v].append(e)
        L[e]=groups[branch[e]]-{omit}
        assert col[e] in L[e]
    assert len(inc)==n
    full=Counter(); cnt=Counter(); nei=defaultdict(list)
    for v,es in inc.items():
        es.sort(key=lambda e:edges[e][3])
        assert [edges[e][3] for e in es]==[0,1,2]
        assert len({col[e] for e in es})==3 and len({branch[e] for e in es})==2
        assert sign[v] in ([0]*3,[1]*3)
        if not sign[v][0]: es.reverse()
        for e,f in zip(es,es[1:]+es[:1]):
            full[e]+=1
            if branch[e]==branch[f]:
                cnt[e]+=1; nei[e].append(f); nei[f].append(e)
    assert all(full[e]==2 and cnt[e]<len(L[e]) for e in L)
    unseen=set(L); paths=rings=swaps=0
    while unseen:
        todo=[unseen.pop()]; comp=set(todo)
        while todo:
            e=todo.pop()
            for f in nei[e]:
                if f in unseen: unseen.remove(f); comp.add(f); todo.append(f)
        q=sum(len(L[e])==1 for e in comp); swaps+=q
        if all(len(nei[e])==2 for e in comp):
            assert q==0 and len(comp)%2==0; rings+=1
        else:
            assert q<=1; paths+=1
    assert paths==n//2
    print((n,P),'paths, even rings, singleton edges:',paths,rings,swaps)
if __name__=='__main__':
    result=loads(Path(__file__).with_name('pref_goel_witness.json').read_text())
    assert len(result)==6
    for n in (42,92):
        for p in (1,2,3): verify(n,p,result[str((n,p))])
