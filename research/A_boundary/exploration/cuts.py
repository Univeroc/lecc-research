from itertools import combinations,product,permutations
def cuts():
   for t in range(4):
    for a,b,c in product(range(4-t),repeat=3):
      if b<c or t+a+max(b,c)>3 or t+b+c>3:continue
      nums=[t,a,b,c,3-t-a-b,3-t-a-c,3-t-b-c];n=0;C=[[],[],[]]
      for x,S in zip(nums,[(0,1,2),(0,1),(0,2),(1,2),(0,),(1,),(2,)]):
        for i in S:C[i]+=range(n,n+x)
        n+=x
      yield tuple(map(tuple,C))
if __name__=='__main__':print(len(list(cuts())))
