from real import *
def data(cut):
 X=set(product(*cut));q={t for t in X if len(set(t))==3}
 return X,q
def tt(cut):
 X,Q=data(cut);test={frozenset(Q)}
 for x in X:
    test.add(frozenset(t for t in X if any(i==j for i,j in zip(t,x))))
    test.add(frozenset(t for t in X if any(t[i]!=x[i] and t[j]!=x[j] and t[i]!=t[j] for i,j in combinations(range(3),2))))
 return test
def canonical(cut,slots=3):
    n=max(max(x) for x in cut)
    # Any noncut color must cooccur with all others; hence at most 7 colors after merging
    def next_list(L,N):
        if len(L)==slots:
            for c in range(n+1,N+1):
                if len(set().union(*(set(l) for l in L if c in l)))!=N:return
            yield L;return
        for j in range(min(3,7-N)+1):
          for l in combinations(range(1,N+1),3-j):
            yield from next_list(L+(l+tuple(range(N+1,N+1+j)),),N+j)
        if N>7:
          for l in combinations(range(1,N+1),3):yield from next_list(L+(l,),N)
    yield from next_list((),n)
def run(cut,obj=T):
 X,Q=data(cut);tests=tt(cut)
 d={};n=0;allR={};low=1000
 for L in canonical(cut):
    n+=1
    R=frozenset(exact_R(obj,L,cut))
    low=min(low,2*(len(R)+3*len(R&Q))-27-3*len(Q))
    if Q<=R:continue
    if any(z<=R for z in tests):continue
    allR.setdefault(R,L)
 core={R:l for R,l in allR.items() if not any(A<R for A in allR)}
 for R,L in core.items():
    F=X-R
    p=sorted(len({t[i] for t in F}) for i in range(3))
    d.setdefault((len(R),len(Q&R),tuple(p)),L)
 print(obj[1],cut, len(Q),n,len(allR),len(core),low,sorted(d))
 return core
if __name__=='__main__':
 for s in ('123 123 123','123 123 124','123 124 134','123 124 125','123 123 145','123 124 145'):
    for obj in (T,D):run(f(s),obj)
