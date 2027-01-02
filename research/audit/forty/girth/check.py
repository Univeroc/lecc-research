"""Check deterministic per-line lookups after compressing mask weights.
For each possible initial T_c centre word, compare every T_d leaf-star word.
Local tests here are necessary conditions, not global LECC checks.
"""
from itertools import product
for k in range(3,13):
    total = 0
    best = 2*k+1
    for word in product((0,1), repeat=k):
        loss = int(sum(word)!=1)
        for i in range(k):
            bad = []
            for m in range(k):
                # m counts selected T_d leaves at u_i
                bad.append(int(word[i]+m>1 or (sum(word)-word[i]==0 and m==0)))
            loss = max(loss,min(bad))
        best=min(best,loss)
        total+=1
    assert best==1
    print(k,total,best)
# For k=3-5 directly test residual colour choices on a negative middle edge.
for k in range(3,6):
    a,c,d=0,1,2
    P=set(range(k+1))
    def ends(b):
        return {x for x in P-{a} if len((P-{a,b})-{x})>=k-1}
    assert ends(c)=={c} and ends(d)=={d}
    print('negative',k,ends(c),ends(d))
