from itertools import combinations, permutations

def pairing(V):
 if not V:
  yield ();return
 for i in range(1,len(V)):
  for p in pairing(V[1:i]+V[i+1:]):yield ((V[0],V[i]),)+p

def good(P,W):
 # W external missed colors from 0 to 2
 for x,y,z in P:
  if all(a!=b for a,b in zip((x,y,z),W)):return True
 return False

def check(F,P,U):
 n=sum(map(len,F))
 A=[[] for _ in range(n)]
 for C in F:
  for i,x in enumerate(C):A[x].append(C[i-1]);A[C[i-1]].append(x)
 for x,y in P:A[x].append(y);A[y].append(x)
 E=[(i,j) for i in range(n) for j in A[i] if i<j]
 c=[0]*n
 def rec(t):
  if t==len(E):
   yield tuple(7-c[x] for x in U);return
  i,j=E[t]
  for a in [1,2,4]:
   if a&(c[i]|c[j]):continue
   c[i]+=a;c[j]+=a
   yield from rec(t+1)
   c[i]-=a;c[j]-=a
   if t==0:break
 return set(rec(0))
def parts(n,m=2):
 if n==0:yield ();return
 for i in range(m,n+1,2):
  for a in parts(n-i,i):yield (i,)+a
def main():
 words=[(x,y,z) for x,y,z in permutations([1,2,4])]
 maps=[tuple(p[0]*[0]+p[1]*[1]+p[2]*[2]) for p in []]
 U=tuple(range(6))
 out=[(1,1,*b) for b in ()]
 W=set(permutations((1,1,2,2,4,4)))
 W=[w for w in W if w[0]==1 and w.index(2)<w.index(4)]
 from functools import lru_cache
 @lru_cache(None)
 def kills(t):
  return {w for w in W if any(all(a!=mp[b] for a,b in zip(t,w)) for mp in (dict(zip([1,2,4],col)) for col in words))}
 for n in range(6,17,2):
  print('n',n,flush=True)
  for r in parts(n,4):
   F=[tuple(range(sum(r[:h]),sum(r[:h+1]))) for h in range(len(r))]
   for U in combinations(range(n),6):
    if U[0]:break
    for P in pairing(sorted(set(range(n))-set(U))):
     if any(any({x,y}=={C[i-1],z} for C in F for i,z in enumerate(C)) for x,y in P):continue
     S=set(W)
     for w in check(F,P,U):
      S-=kills(w)
      if not S:break
     if S:
      print('example',F,P,U,S,flush=True);return
if __name__=='__main__':main()
