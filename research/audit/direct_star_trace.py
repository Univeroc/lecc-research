from itertools import product
def sign(a,b,c):
    return (a-b)*(b-c)*(c-a)//2
# state carries previous offset1, penultimate offset2, previous offset2
P=list(product(range(3),repeat=3))
T=[[0]*27 for _ in P]
for i,(b,c,d) in enumerate(P):
    for a,e,f in P:
        T[i][P.index((e,d,f))]+=sign(a,e,f)*sign(a,b,c)
B=[[int(i==j) for j in P] for i in P]
tr=[0]
coef=[1]
for n in range(1,28):
    B=[[sum(x*y for x,y in zip(row,col)) for col in zip(*T)] for row in B]
    tr.append(sum(B[i][i] for i in range(27)))
    val=-sum(coef[n-j]*tr[j] for j in range(1,n+1))
    assert val%n==0
    coef.append(val//n)
print(tr,coef)
for i,j in product(range(3),repeat=2):
    def g(b,c,d):return sign(b,c,i)*int(d==j)
    for r,(b,c,d) in enumerate(P):
        assert sum(t*g(*w) for t,w in zip(T[r],P))==g(b,c,d)-int(i==j)*sign(b,c,d)
assert all(tr[n]==8+(-2)**n for n in range(1,28))
print('basis identity verified')
