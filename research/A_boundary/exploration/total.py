from iter import *
import pickle
d=pickle.load(open('store4','rb'))
for C in d:
 d[C]=mins(d[C]+tab[C])
stats(d)
for n in range(5):
 new=iterate(d)
 stats(new)
 if all(set(new[C])==set(d[C]) for C in d):
    print('closed')
    break
 d=new
with open('united','wb') as f:pickle.dump(d,f)
