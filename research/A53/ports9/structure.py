W="000000 001010 001212 001221 010001 010212 010221 011011 012012".split()
from itertools import product,combinations,permutations
def norm(s):
 d={};return ''.join(str(d.setdefault(i,len(d))) for i in s)
def reorder(w,p):return norm(w[i] for i in p)
def words(p):return sorted(reorder(w,p) for w in W)

from functools import lru_cache
W=words((0,4,5,3,2,1))
@lru_cache(None)
def pairs(s):
 if not s: return ((),)
 return tuple(((s[0],s[i]),)+r for i in range(1,len(s))for r in pairs(s[1:i]+s[i+1:]))
@lru_cache(None)
def wordsn(n):
 return [''.join(s)for s in product('012',repeat=n)if all((s.count(x)-n)%2==0 for x in '012')and norm(s)==''.join(s)]
@lru_cache(None)
def req(w):
 reqs=[]
 for a,b in combinations('012',2):
  opts=set()
  for m in pairs(tuple(i for i,t in enumerate(w)if t in (a,b))):
   S2=set()
   for z in product([False,True],repeat=len(m)):
    u=list(w)
    for (i,j),flip in zip(m,z):
     if flip:
      for k in (i,j):u[k]=b if w[k]==a else a
    S2.add(norm(u))
   opts.add(frozenset(S2))
  reqs.append(opts)
 return reqs
def prune(ss):
 while True:
  r={w for w in ss if all(any(t<=ss for t in opts)for opts in req(w))}
  if len(r)==len(ss):return r
  ss=r

D=set(wordsn(6))
wire=[{w for w in D if all(w[i]==w[j]for i,j in F)} for F in pairs(tuple(range(6))) if all(i<3<=j for i,j in F)]
def split(X):
 order=X+tuple(k for k in range(6)if k not in X)
 goal=set(norm(w[i]for i in order)for w in W)
 bad=set()
 for x in D:
  for y in product('012',repeat=3):
   y=''.join(y);b=norm(y+x[3:])
   if b in D and norm(x[:3]+y)not in goal:bad.add((x,b))
 total=[]
 ex=[{x:{y for y in D if (x,y)in B}for x in D} for B in (bad,{(y,x)for x,y in bad})]
 for anchor in ['000000','000011','000101','000110']:
  visited=set()
  def go(A,B):
   if (A,B) in visited:return
   visited.add((A,B))
   if any(anchor in t and (t<=A or t<=B) for t in wire):return
   src=None
   for i,(U,V) in enumerate([(A,B),(B,A)]):
    avail=D-set().union(*(ex[1-i][v]for v in V))
    if not U<=avail:return
    for u in sorted(U):
     for opts in req(u):
      if any(t<=U for t in opts):continue
      nxt={U|t for t in opts if t<=avail}
      if not nxt:return
      if src is None or len(nxt)<len(src[1]):src=i,nxt
   if src is None:
    print('hit',len(A),len(B),sorted(A),sorted(B));return A,B
   i,nxt=src
   for P in sorted(nxt,key=lambda t:(len(t),sorted(t))):
    z=go(A,P)if i else go(P,B)
    if z:return z
  S=frozenset([anchor])
  assert go(S,S) is None
  total.append(len(visited))
 print('cut',X,len(bad),total)
 return sum(total)


def basic():
 assert W=="000000 001001 010010 011011 012021 012102 012120 012201 012210".split()
 assert len(D)==31 and set(W)<=D and len(wire)==6
 assert len({tuple(words(p))for p in permutations(range(6))})==60
 for i in range(1,1<<9):
  H={w for j,w in enumerate(W)if i>>j&1}
  assert (prune(H)==H)==(len(H)==9)
 for w in W:
  for opts in req(w):assert sum(t<=set(W)for t in opts)==1
 print("words",len(D),"orbit",60,"subsets",511)
 # A state in the core of a 4/5-port set is always in one
 # of the following exact, realizable subrelations.
 for n in (4,5):
  Z=wordsn(n);pool=set()
  def put(f):
   pool.add(frozenset(w for w in Z if f(w)))
  for p in permutations(range(n)):
   i,j,k,l=p[:4]
   if n==4:
    put(lambda w:w[i]==w[j] and w[k]==w[l])
    put(lambda w:w[i]!=w[j] and w[k]!=w[l])
   else:
    h=p[4]
    put(lambda w:w[i]==w[j]and len({w[k],w[l],w[h]})==3)
    put(lambda w:w[i]!=w[j]and w[k]!=w[l])
    put(lambda w:any(all(len({w[p[t]],b[t-1],b[t]})==3 for t in range(5))
                     for b in product('012',repeat=5)))
  for j in range(1,1<<len(Z)):
   U={w for i,w in enumerate(Z)if j>>i&1}
   if prune(U)==U:assert U==set().union(*(t for t in pool if t<=U))
  print("small",n,len(Z),len(pool))
basic()
print("cases",40,"nodes",sum(split(X)for X in combinations(range(6),3)if X[0]==0))
