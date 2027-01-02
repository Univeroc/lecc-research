from itertools import combinations, permutations, product
from collections import Counter
def count(lists,adj):
    return sum(all(w[i]!=w[j] for i,j in adj) for w in product(*lists))
for n in range(2,7):
    allsets=[s for i in range(n+1) for s in combinations(range(n),i)]
    L=[[{j for j,s in enumerate(allsets) if i in s and len(s)%2==r} for i in range(n)] for r in [0,1]]
    for s in allsets[1:]:
        assert len(set.intersection(*(L[1][i] for i in s)))-len(set.intersection(*(L[0][i] for i in s)))==((-1)**(n-1) if len(s)==n else 0)
    if n<=4:
        from math import factorial
        for adj,b in [(list(combinations(range(n),2)),factorial(n-1)),([(i,i+1) for i in range(n-1)],1)]:
            assert count(L[1],adj)-count(L[0],adj)==b
    print("trade",n,"ok")
edges='ab bc cd ad au av uv cx cy xy bl dm'.split()
A=[(i,j) for i,j in combinations(range(len(edges)),2) if set(edges[i])&set(edges[j])]
W=Counter()
def visit(w):
    p=len(w)
    if p==len(edges):
        W[tuple(w.count(i) for i in range(4))]+=1
        return
    for x in set(range(4))-{w[i] for i,j in A if j==p}: visit(w+[x])
visit([])
S=sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))*W[tuple(3-i+p[i] for i in range(4))] for p in permutations(range(4)))
print(sum(W.values()),S)
assert S==-64
