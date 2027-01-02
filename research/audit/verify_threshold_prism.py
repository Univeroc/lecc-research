from itertools import product,permutations
G=[(2,4),(0,3),(1,5),(2,5),(0,1),(3,4),(0,5),(2,3),(1,4)]
V=range(6)
E=range(9)
I=[[i for i,e in enumerate(G) if u in e] for u in V]
def all_orders():
 for ranks in product(*[list(permutations(l)) for l in I]):
  if all(ranks[u].index(e)+ranks[v].index(e)==2 for e,(u,v) in enumerate(G)):yield ranks

def good_orders(R,P):
 for X in product((0,1),repeat=9):
  if all((sum(X[i] for v in G[e] for i in R[v][:R[v].index(e)]) < 1+P[e])==bool(X[e]) for e in E):yield X

def strong(X,P):
 if any(sum(X[i] for i in s) in (0,3) for s in I):return
 seen=set()
 for e in E:
  if e in seen:continue
  seen.add(e)
  comp=[e]
  for i in comp:
   for v in G[i]:
    for j in I[v]:
     if X[j]==X[e] and j not in seen:
      seen.add(j)
      comp.append(j)
  verts=set(v for i in comp for v in G[i])
  if len(comp)==len(verts) and len(comp)%2:return
  if sum(X[i]!=P[i] for i in comp)>1:return
 return True
def runs():
 A=list(all_orders())
 bad=[];solutions=[]
 assert len(A)==10
 print('orders',len(A))
 for P in product((0,1),repeat=9):
  X=next((X for X in product((0,1),repeat=9) if strong(X,P)),None)
  assert X is not None
  if not any(next(good_orders(R,P),None) is not None for R in A):
   bad.append(P);solutions.append(X)
 def bits(p):return ''.join(map(str,p))
 print('all fail and a robust solution',[(bits(p),bits(x)) for p,x in zip(bad,solutions)])
 assert set(map(bits,bad))=={'001010100','100001010','011110101','110101011'}
if __name__=='__main__': runs()
