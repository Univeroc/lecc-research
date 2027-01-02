from itertools import product,combinations
def compress(D,S):
    T={x:set() for x in D[-1]}
    C=D[-1]
    for i in reversed(range(len(S))):
        s=S[i]
        allend=C.union(*T.values())
        free=(C-s).union(*(T[x] for x in T if x not in s))
        T={x:allend if x not in s else free|T.get(x,set()) for x in D[i]}
        C=C&D[i]
    return T,C
def check(D,S):
    T,C=compress(D,S)
    R={x:set() for x in D[0]}
    for w in product(*D):
        if all(x==y or x not in s or y not in s for x,y,s in zip(w,w[1:],S)):
            R[w[0]].add(w[-1])
    assert all(R[x]==T[x]|({x}&C) for x in T)
    rows=sorted(T.values(),key=len)
    assert all(a<=b for a,b in zip(rows,rows[1:]))
    G={x for x in R if x in R[x]}
    F=set(R)-G
    # failed rows are nested so their union avoids at least the largest row's key
    if F:assert not F<=set().union(*(R[x] for x in F))
if __name__=='__main__':
    F=[set(t) for i in range(4) for t in combinations(range(3),i)]
    for B,C,s,t,u in product(F,repeat=5):
        check([F[-1],B,C,F[-1]],[s,t,u])
    print(8**5)
