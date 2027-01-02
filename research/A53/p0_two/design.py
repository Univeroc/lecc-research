from itertools import combinations,product
P="xyz"; R=(1,2,3)
def make():
    E={}; L={}; M={}
    def edge(a,b,i,drop=None):
        e=tuple(sorted((a,b)))
        assert a!=b and e not in E
        E[e]=i
        L[e]=P if drop is None else (P.replace(drop,"")+"a")
        return e
    def v(k,s,t):
        return 5*(6*(k-1)+3*s+(t-1))
    def port(k,s,t,i):
        return v(k,s,t)+(0 if i==k else 4 if i==min(set(R)-{k}) else 1)
    for k in R:
        f,b=sorted(set(R)-{k})
        for s,t in product(range(2),R):
            A=v(k,s,t)
            B,D,E1,F=range(A+1,A+5)
            c=P[0 if t==k else 1+s]
            q=P.replace(c,"")[s if t==k else int(t==b)]
            M[A]=(k,c,q)
            edge(A,B,f)
            edge(A,E1,b)
            edge(B,D,k,q)
            edge(D,E1,f,c)
            edge(D,F,b,c)
            edge(E1,F,k)
            if t==k:
                if not s:edge(A,v(k,1,t),k)
            elif k<k^t:
                edge(port(k,s,t,t),port(k^t,s,t,t),t)
        for s in range(2):
            for t,h in combinations(R,2):
                i=t^h
                edge(port(k,s,t,i),port(k,s,h,i),i)
    r=tuple(port(k,0,1,1) for k in (2,3))
    assert E[r]==1
    L.pop(r)
    return E,L,M,r
if __name__=="__main__":
    E,L,M,r=make()
    print(r,len(E),len(L),M)
    for a in range(90):
        assert sorted(E[e] for e in E if a in e)==[1,2,3]
    print([(e,M[e[0]],M[e[1]]) for e in E if all(u%5==0 for u in e)])
