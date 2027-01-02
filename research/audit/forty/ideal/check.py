from itertools import product, permutations
B=(0,1)
D=(0,1,2)
def nae(a,b,c):
    return any(all(x!=y for x,y in zip((a,b,c),t)) for t in permutations(D))
def clause(x):
    if len(x)==3:
        a,b,c=x
        return any(nae(a,b,u) and nae(1-u,c,0) for u in B)
    return any(clause(x[:2]+(u,)) and clause((1-u,)+x[2:]) for u in B)
for x in product(B,repeat=3):
    assert nae(*x)==(len(set(x))==2)
    assert (len(set((x[0],1+x[1],(2+x[2])%3)))==3)==(len(set(x))==1)
for n in range(3,10):
    for x in product(B, repeat=n):
        assert clause(x)==any(x)
print('8 NAE, 8 COPY, 1016 clause assignments passed')
def dec(t):
    return (2*t[0]+t[1])%3
for beta,gamma in product(B,D):
    def ok(t):
        return sum(t[:3])%2==beta or sum(dec(t[i:i+2]) for i in (3,5,7))%3==gamma
    rows=list(product(B,repeat=9))
    bad=[t for t in rows if not ok(t)]
    for x in rows:
        assert all(any(a!=b for a,b in zip(x,t)) for t in bad)==ok(x)
    print('rhs',beta,gamma,'prohibited',len(bad))
