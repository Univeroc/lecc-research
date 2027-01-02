from itertools import combinations
for k in range(2,11):
    for a in range(1,k+1):
        for b in range(1,k+1):
            for t in range(min(a,b)+1):
                A=set(range(a))
                B=set(range(a-t,a-t+b))
                C={z for x in A for y in B if x!=y for z in (x,y)}
                if C:
                    assert len(C)+len(A&B)==a+b
print('rectangle checks passed')
