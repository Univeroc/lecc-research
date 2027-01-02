from itertools import combinations,product
F=list(map(set,combinations(range(6),3)))
def safe(x,y,L):return len({x,y}&L)<=1
def cost(A,B,L):
    return sum(not all(safe(x,y,L) for y in B) for x in A)
for A,B,L in product(F,repeat=3):
    assert all(any(safe(x,y,L) for y in B) for x in A)
    if cost(A,B,L)==3 and cost(B,A,L)==3:assert A==B==L
print(len(F)**3)
A,B={0,1,2},{3,4,5}
M=[{0,1,i} for i in (3,4,5,2)]
for y in B:
    assert all(safe(2,y,L) for L in M)
    # reserved edges 01,23 in each square; remaining edges 12,30
    w=[2,0,2,0,y,min(B-{y}),y,min(B-{y})]
    w.extend(min(L-{2,y,0,min(B-{y})}) for L in M)
    for i in range(4):
        for j in (0,4):
            assert len({w[j+i],w[j+(i-1)%4],w[8+i]})==3
