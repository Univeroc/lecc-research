from itertools import product,combinations
from collections import Counter
A=(0,1,2)
Bs=[(3,4,5),(0,3,4),(0,1,3),A]
raw=['', '110/111/010 101/111/001 110/010/111 101/001/111 011/111/011 011/011/111 010/111/111 001/111/111','101/011/001 100/010/111 111/110/100 110/111/010 101/001/111 001/011/111 111/101/101 011/111/011 111/100/111 010/111/111 011/101/111','100/010/001 111/110/100 110/111/010 111/100/101 010/111/011 101/001/111 001/011/111 111/101/110 011/111/110 011/101/111']
def matrices(k):
 B=Bs[k];X=set(product(A,B))
 small=[{t for t,z in zip(product(A,B),s.replace('/','')) if z=='1'} for s in raw[k].split()]
 if k<=1:
    for p,q in combinations(X,2):
        R=X-{p,q}
        if (p[0]==q[0] or p[1]==q[1]) and not any(m<=R for m in small):small.append(R)
 return small
def obs(k):
 M=matrices(k);X=set(product(A,Bs[k]));out=[]
 for j in range(10):
    for z in combinations(X,j):
        Z=set(z)
        if not any(t<=Z for t in out) and all(m&Z for m in M):out.append(Z)
 return out
if __name__=='__main__':
 for k in range(4):
    Z=obs(k)
    print(k,len(matrices(k)),Counter(map(len,Z)))
    print(' '.join(','.join(str(x)+str(y) for x,y in sorted(z)) for z in Z))
