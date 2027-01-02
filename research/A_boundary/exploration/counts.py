from iter import *
import pickle
from collections import Counter
data=pickle.load(open('store4','rb'))
for C in [((0,1,2),)*3,((0,1,2),(0,1,2),(0,1,3)),((0,1,2),(0,1,3),(0,1,4))]:
 print(C)
 h=Counter()
 for m in data[C]:
    u,v,w=[sum(1 for i,t in enumerate(product(*C)) if len(set(t))==j and m>>i&1) for j in (3,2,1)]
    h[u,v,w]+=1
 print(sorted(h)[:26])
print([c for c in data if min(t.bit_count() for t in data[c])<14])
