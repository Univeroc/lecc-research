from testH import *
import pickle
d=pickle.load(open('united','rb'))
def check(W):
 fail=set()
 for c,rs in d.items():
    z=[W(c,t) if len(set(t))==3 else 1 for t in product(*c)]
    tot=sum(z);ls=[(i,w) for i,w in enumerate(z) if w>1]
    slack=min(2*(m.bit_count()+sum(w-1 for i,w in ls if m>>i&1))-tot for m in rs)
    if slack<=0:fail.add((len(set.intersection(*map(set,c))),qmask(c).bit_count(),slack))
 print(fail)
for n in [6,7,8]:
 check(lambda c,t:1+max(0,sum(sum(x in s for s in c) for x in t)-n))
check(lambda c,t:1+sum(set(t)<=set(L) for L in c))
check(lambda c,t:1+sum(set.intersection(*map(set,c))<=set(t) for _ in range(len(set.intersection(*map(set,c))))))
check(lambda c,t:1+len(set.intersection(*map(set,c),set(t))))
check(lambda c,t:1+max(0,len(set.intersection(*map(set,c),set(t)))-2+sum(set(t)<=set(L) for L in c)))
