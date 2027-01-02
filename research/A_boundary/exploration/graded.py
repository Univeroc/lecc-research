from scores import *;from iter import iterate
s={C:[qmask(C)] for C in tab}
for orderN in [3,5,7,9,11]:
    s1=iterate(s)
    if orderN==3:s1={C:mins(s1[C]+tab[C]) for C in s}
    print(orderN,sum(map(len,s1.values())),sum(len(set(d[c]) - set(s1[c])) for c in d),sum(len(set(s1[c])-set(d[c])) for c in d),sum(len(set(s1[c])-set(s[c])) for c in d))
    if all(set(s1[c])==set(s[c]) for c in d):break
    s=s1
