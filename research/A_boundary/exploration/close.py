from iter import *
import pickle
data={C:[qmask(C)] for C in tab}
for n in range(1,10):
    d=iterate(data)
    print(n,flush=True);stats(d)
    with open('store%d'%n,'wb') as f:pickle.dump(d,f)
    if all(set(data[C])==set(d[C]) for C in data):
        print('closed',flush=True)
        break
    data=d
