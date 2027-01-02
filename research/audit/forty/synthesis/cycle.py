from itertools import permutations,product
S=list(product(range(3),repeat=2))
def R(a):
 return tuple(sum(1<<j for j,(c,d) in enumerate(S) if ((a==0 or x!=y) and {x,y}=={c,d}) or (a==1 and x==y and c==d and x!=c)) for x,y in S)
def mul(A,B):
 D=[0]*512
 for i in range(1,512):D[i]=D[i&(i-1)]|B[(i&-i).bit_length()-1]
 return tuple(D[i] for i in A)
def link(p,q):
 return tuple(1<<S.index((p[x],q[y])) for x,y in S)
def weak(M,N):
 return all(x&y==x for x,y in zip(M,N))
def run():
 PS=list(permutations(range(3)))
 a,c=R(0),R(1)
 links=[link(p,q) for p in PS for q in PS]
 G=set(mul(mul(mul(a,l),c),m) for l in links for m in links)
 print(len(G))
 cur=set(G)
 for i in range(1,7):
  print(i,len(cur),min(sum((x>>j)&1 for j,x in enumerate(M)) for M in cur),flush=True)
  if i==6:return
  tmp=set(mul(a,b) for a in cur for b in G)
  cur=[]
  for t in sorted(tmp,key=lambda x:sum(k.bit_count() for k in x)):
   if not any(weak(m,t) for m in cur):cur.append(t)
if __name__=='__main__':run()
