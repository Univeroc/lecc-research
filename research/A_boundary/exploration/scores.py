from testH import *
import pickle
d=pickle.load(open('united','rb'))
def weight(C,t):
 return 1+(len(set.intersection(*map(set,C),set(t))) if len(set(t))==3 else 0)
def score2(r,c):
 w=[weight(c,t) for t in product(*c)]
 return sum(v if r>>i&1 else -v for i,v in enumerate(w))
def sets(C):
 T=list(product(*C))
 yield qmask(C)
 for x in T:
    yield sum(1<<i for i,t in enumerate(T) if any(a==b for a,b in zip(t,x)))
    yield sum(1<<i for i,t in enumerate(T) if any(t[j]!=x[j] and t[k]!=x[k] and t[j]!=t[k] for j,k in combinations(range(3),2)))
if __name__=='__main__':
 print('min',min((score2(m,C),C,m) for C in d for m in d[C]))
 print('min',min((score2(m,C),C,m) for C in d for m in sets(C)))
 print('miss',[(C,len([m for m in sets(C) if not any(m&r==r for r in d[C])])) for C in d if any(not any(m&r==r for r in d[C]) for m in sets(C))][:6])
 print(sorted({(len(set.intersection(*map(set,C))),qmask(C).bit_count(),min(m.bit_count() for m in d[C]),min(score2(m,C) for m in d[C])) for C in d}))
