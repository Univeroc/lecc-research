"""Verify twisted lifts of the 92-vertex example, independent of the SAT solver."""
import json
from pathlib import Path
import networkx as nx
from pref_check import verify

def lift(d,t):
    # Join t copies cyclically at the first edge in each of the three rings.
    seen=set(); twists=set()
    for e,(u,v,c,r) in enumerate(d['edges']):
        if u.startswith('R') and v.startswith('R') and u[:2]==v[:2] and c not in seen:
            seen.add(c); twists.add(e)
    assert seen=={1,2,3}
    data=dict(edges=[],group0=d['group0'],branch=d['branch']*t,signs={},color=d['color']*t)
    for s in range(t):
        data['signs'].update({f'{s}:{v}':a for v,a in d['signs'].items()})
        for e,(u,v,c,r) in enumerate(d['edges']):
            data['edges'].append([f'{s}:{u}',f'{(s+(e in twists))%t}:{v}',c,r])
    return data

def span(data,t):
    G=nx.Graph()
    for e,(u,v,c,r) in enumerate(data['edges']):
        G.add_edge(u,v,e=e,omit=c)
    assert nx.is_connected(G)
    pivots={}
    for c in range(4):
        H=nx.Graph((u,v) for u,v,w in G.edges(data=True) if w['omit']!=c)
        assert nx.is_connected(H) and sum(nx.triangles(H).values())>0
        for basis in nx.cycle_basis(H):
            x=sum(1<<G[u][v]['e'] for u,v in zip(basis,basis[1:]+basis[:1]))
            while x:
                k=x.bit_length()
                if k not in pivots: pivots[k]=x; break
                x^=pivots[k]
    assert len(pivots)==len(G.edges)-len(G.nodes)+1==46*t+1
    print('support cycle span',t,len(pivots))

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('pref_goel_witness.json').read_text())
    for t in (1,2,3,5,10):
        for p in (1,2,3):
            d=lift(data[str((92,p))],t)
            verify(92*t,p,d)
            if p==1: span(d,t)
