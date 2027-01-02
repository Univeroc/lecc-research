from itertools import combinations,permutations
for k in range(1,8):
    A=range(k)
    count=0
    for r in range(k+1):
        best=k
        for X in combinations(A,r):
            for Y in permutations(A,r):
                count+=1
                U=set(X)&set(Y)
                edges=[(1<<x)|(1<<y) for x,y in zip(X,Y) if x in U and y in U]
                if len(edges)<max(0,3*r-2*k):raise AssertionError
                if best:
                    for mask in range(1<<k):
                        if mask.bit_count()<best and all(mask&e for e in edges):
                            best=mask.bit_count()
        assert best==max(0,(3*r-2*k+1)//2),(k,r,best)
    print(k,count)
