# Pure Python independent of CP-SAT. Normalize neighbor labels in first appearance order.
from itertools import permutations,combinations
def check(rows,colors,low):
    n=max(rows)+1
    A=[-1]*(4*n)
    forbidden=[[] for _ in A]
    for perm in permutations(range(4),len(rows)):
        L=[c*n+i for i,c in zip(rows,perm)]
        tests=[(L[i],L[j]) for i,j in combinations(range(len(rows)),2) if colors[i]==colors[j]]
        forbidden[max(max(t) for t in tests)].append(tests)
    freq=[[0]*n for _ in A]
    visits=[0]*(len(A)+1)
    def rec(k,alphabet):
        visits[k]+=1
        if k==len(A):raise ValueError((rows,colors,A))
        r=k%n
        for x in range(alphabet+1):
            if x in A[k-r:k]:continue
            if low!=4 and freq[x][r]+1+max(freq[x][:r]+freq[x][r+1:])>3:continue
            b=max(alphabet,x+1)
            if b+len(A)-k-1<low:continue
            A[k]=x
            for tests in forbidden[k]:
                if not any(A[i]==A[j] for i,j in tests):break
            else:
                freq[x][r]+=1
                rec(k+1,b)
                freq[x][r]-=1
    rec(0,0)
    print(rows,colors,low,sum(visits),visits[-1],flush=True)
check([0,1,2],[0]*3,4)
for R,C in [('0001','0120'),('0011','0101'),('0012','0101'),('0012','0100'),('0123','0011'),('0123','0001'),('0123','0000')]:
    check(list(map(int,R)),C,6 if C=='0000' else 0)

