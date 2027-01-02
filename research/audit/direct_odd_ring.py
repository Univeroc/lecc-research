from itertools import combinations,product,permutations
T=list(combinations(range(4),2))
def fits(B,x,y):
 return any(u!=x and v!=y for u,v in permutations(B))
for B,x,y in product(T,range(4),range(4)):
 assert fits(B,x,y)==(not (x==y and x in B))
for n in (2,3):
 count=0
 for seq in product(T,repeat=2*n):
  F,B=seq[:n],seq[n:]
  ok=any(all(fits(B[i],w[i-1],w[i]) for i in range(n)) for w in product(*F))
  assert ok==(n%2==0 or len(set(seq))>1)
  count+=1
 print(n,count)
