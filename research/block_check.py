"""Exact local cancellation in a K2,3 block with three external edges.
Variables 0..2 at u, 3..5 at v, 6..8 external. Python stdlib only.
"""
from itertools import permutations
from collections import defaultdict,Counter
p={(0,)*9:1}
for star in [(0,1,2),(3,4,5),(0,3,6),(1,4,7),(2,5,8)]:
    q=defaultdict(int)
    for t,c in p.items():
        for a in permutations(range(3)):
            b=list(t)
            for i,j in zip(star,a):
                b[i]+=j
            q[tuple(b)]+=c*(-1)**sum(a[i]>a[j] for i in range(3) for j in range(i+1,3))
    p={t:c for t,c in q.items() if c}
def swap(t):
    return t[3:6]+t[:3]+t[6:]
assert p and all(p.get(swap(t))==-c for t,c in p.items())
assert not any(t[:3]==t[3:6] for t in p)
print('Nonzero terms:',len(p))
print('Minimum internal L1 distance to all twos:',min(sum(abs(i-2) for i in t[:6]) for t in p))
print('Invariant internal exponents with nonzero coefficient:',sum(t[:3]==t[3:6] for t in p))
