from pathlib import Path
from collections import Counter
import networkx as nx, igraph as ig
import re
for n,target in zip(range(4,17,2),[1,2,5,19,85,509,4060]):
    D=set()
    for line in Path(f'cubic{n}.g6').read_bytes().splitlines():
        G=nx.from_graph6_bytes(line)
        assert len(G)==n and nx.is_connected(G) and all(d==3 for v,d in G.degree())
        g=ig.Graph(n,list(G.edges()))
        D.add(tuple(sorted(g.permute_vertices(g.canonical_permutation()).get_edgelist())))
    print(n,len(D));assert len(D)==target
for log,total in [('global',69),('full12',29)]:
    L=[s for s in Path(log+'.log').read_text().splitlines() if s.startswith('[n')]
    assert len(L)==total
    missing={s.split(']')[0][1:]:int(s.split('after_one_round=')[1]) for s in L if not s.endswith('after_one_round=0')}
    print(log,missing)
    if log=='global':assert not missing
    else:
        assert missing=={'n12_56':6,'n12_59':2}
        for name,k in missing.items():
            masks=[int(x) for x in re.findall('survivor '+name+' ([0-9]+)',Path('survivors.log').read_text())]
            assert len(masks)==k and all(x%2==0 for x in masks)

