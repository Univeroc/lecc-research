from itertools import product
L=[frozenset(i for i in range(3) if i!=j) for j in range(4)]
F=L[-1]
def rel(p):return frozenset(p)
def compose(a,b):return rel((x,z) for x,y in a for w,z in b if y==w)
def arcs():
 d={(a,a,1,False,rel((i,i) for i in a)):[a] for a in L}
 q=list(d)
 for k in q:
  a,b,t,long,r=k
  for c in L:
   h=a,c,1-t,True,rel((i,j) for i,x in r for j in c if j!=x)
   if h not in d:d[h]=d[k]+[c];q.append(h)
 return d
D=arcs()
def build():
 out={}
 for (a,b,t,long,r),w in D.items():
  for (c,d,s,long2,h),v in D.items():
   if not long:continue
   if F not in (a,c) or F not in (b,d):continue
   for loop in [False,True]:
    if loop and (t!=s or not long2):continue
    g=h if loop else product(c,d)
    z=rel((3-i-k,3-j-l) for k,l in g for i,j in r if i!=k and j!=l)
    out.setdefault(z,(loop,w,v))
 return out
R=build()
def check(R):
 d={r:[r] for r in R};q=list(d)
 for r in q:
  if not any(i==j for i,j in r):return d[r]
  for s in R:
   z=compose(r,s)
   if z not in d:d[z]=d[r]+[s];q.append(z)
 return len(q)
print(len(D),len(R),min(map(len,R)),check(R))
