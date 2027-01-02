from itertools import combinations
import networkx as nx

def factor(E, f):
    H=nx.Graph()
    for i,(u,v) in enumerate(E):
        H.add_edge((u,i),(v,i))
    for v,k in enumerate(f):
        ports=[(v,i) for i,e in enumerate(E) if v in e]
        if len(ports)<k:return None
        for j in range(len(ports)-k):
            for p in ports:H.add_edge(p,(v,-1-j))
    M=nx.max_weight_matching(H,maxcardinality=True)
    if len(M)*2!=len(H):return None
    F={i for ((u,i),(v,j)) in M if u!=v}
    assert all(sum(v in E[i] for i in F)==k for v,k in enumerate(f))
    return F

for n in range(5,14,2):
    pairs=[{i,(i+1)%n} for i in range(n)]
    for A,B in combinations(pairs,2):
        if A&B:continue
        assert any(all({u,v} not in pairs for v in B) for u in A)
    assert all(any(i in A for i in range(0,n,2)) for A in pairs)
# Two disjoint five-rings, with three exits apiece forced by degree-one leaves.
E=[]; f=[]
for v in range(2):
    f.extend([3,1,1,1])
    E.extend([(4*v,4*v+j) for j in [1,2,3]])
assert len(factor(E,f))==6 and factor(E,[1]*8) is None
print('odd lengths 5..13 checked; two three-exit factors verified')
# Seven tickets per member, one ticket per distinct candidate, unused tickets go to spare.
def allocate(blocks,D):
    U=sorted(set.union(*blocks))
    if len(U)<D*len(blocks):return None
    offset=len(blocks)+1
    E=[(i,offset+j) for j,x in enumerate(U)
       for i,B in enumerate(blocks+[set(U)]) if x in B]
    f=[D]*len(blocks)+[len(U)-D*len(blocks)]+[1]*len(U)
    F=factor(E,f)
    return None if F is None else [(i,U[j-offset]) for k,(i,j) in enumerate(E) if k in F and i<len(blocks)]
# Three cyclically overlapping sets with no private candidate.
blocks=[{x for x in range(21) if x%3!=i} for i in range(3)]
allocation=allocate(blocks,7)
assert len(allocation)==21 and len(set(x for i,x in allocation))==21
assert allocate([b-{20} for b in blocks],7) is None
print('21 shared tickets assigned; one-ticket deficit rejected')

for count in (15,14):
    trial=[{x for x in range(count) if x%3!=i}|set(range(21,27)) for i in range(3)]
    assert (allocate(trial,7) is not None)==(count==15)
print('six dummy tickets: deficit 6 accepted, deficit 7 rejected')
