from itertools import combinations,product
def finish(T,x,A,B):
    for a,b in product(A-{x},B-{x}):
        rem=T-{x,a,b}
        if rem:return a,b,min(rem)
if __name__=='__main__':
    F=list(map(set,combinations(range(6),3)))
    count=0
    for T,A,B in product(F,repeat=3):
        for x in range(6):
            a,b,y=finish(T,x,A,B)
            assert a in A and b in B and y in T and y not in {x,a,b} and x not in {a,b}
            count+=1
    print(count)
