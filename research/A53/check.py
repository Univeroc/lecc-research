from base import *
def pair(Z):
    return not any(set(x).isdisjoint(y) and (x[0]!=x[1] or y[0]!=y[1]) for x,y in combinations(Z,2))
def shape(Z):
    U={a for t in Z for a in t}
    loops={a for a,b in Z if a==b}
    return (not loops and len(U)<=3) or (len(loops)==1 and len(U)<=2) or (len(loops)==2 and len(Z)==2)
for k,B in enumerate(Bs):
    X=set(product(A,B));M=matrices(k)
    W=[];exact=0
    for m in range(512):
        R={p for i,p in enumerate(product(A,B)) if m>>i&1}
        Z=X-R
        assert shape(Z)==any(t<=R for t in M),(k,Z)
        exact+=int(shape(Z))
        if pair(Z) and sum(a==b for a,b in Z)<=2 and (sum(a==b for a,b in Z)<2 or len(Z)<=3):W.append(R)
    print(k,len(M),exact,len(W),min(len(R&S) for R in W for S in W))


    hit=[R for i in range(512) if all((R:={p for j,p in enumerate(product(A,B)) if i>>j&1})&t for t in M)]
    assert len(hit)==512-exact
    assert all(not shape(R) for R in hit)
    assert min(len(R&S) for R in M for S in M)==[5,3,3,1][k]
    for i in range(512):
        R={p for j,p in enumerate(product(A,B)) if i>>j&1}
        Z=X-R
        if pair(Z) and sum(a==b for a,b in Z)<=2:assert all(R&t for t in M)
    print("compatible",len(hit),"minimal",Counter(map(len,obs(k))))
