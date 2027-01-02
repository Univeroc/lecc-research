from pathlib import Path
import json
if not __debug__: raise RuntimeError("Run without -O")
E=[(i,j) for i in (0,1) for j in (2,3,4)]+[(i,i+3) for i in (2,3,4)]+[(6,7),(5,7),(5,6)]
U=4095
def bits(s):
 while s:
  yield s&-s
  s&=s-1
A={1<<i:sum(1<<j for j,f in enumerate(E) if i!=j and set(e)&set(f)) for i,e in enumerate(E)}
M=[m for m in range(U+1) if all(not A[b]&m for b in bits(m))]
# Independent expansion in base 3, exponent digits indexed by edge.
def residual(m):
 p={0:1}
 for b in bits(U^m):
  for a in bits(A[b]&(b-1)&~m):
   q={}
   for x,sign in [(a,1),(b,-1)]:
    unit=3**(x.bit_length()-1)
    for t,v in p.items():
     if t//unit%3<2:
      q[t+unit]=q.get(t+unit,0)+sign*v
   p={t:v for t,v in q.items() if v}
 return {sum(1<<i for i in range(12) if t//3**i%3==2) for t in p}
C={m:residual(m) for m in M if m}
bad={s for s in range(1,U+1) if not any(m&s==m and any(not t&s for t in C[m]) for m in C)}
stars=[sum(1<<i for i,e in enumerate(E) if v in e) for v in range(8)]
assert bad==set(stars+[3584,4032])
print("Exceptional supports",sorted(bad))
for a in range(4):
 for h in range(a+1):
  t=3-2*a+h
  if t<0:continue
  S=[s for s,n in zip(stars+[3584,4032],[a]*2+[3-a]*3+[a-h]*3+[t,h]) for _ in range(n)]
  assert all(sum(bool(b&s) for s in S)==3 for b in bits(U))
  def solve(i,r):
   if i==len(S):return [] if not r else None
   for m in M:
    if m.bit_count()==(2 if S[i]==4032 else 1) and m&r&S[i]==m:
     ans=solve(i+1,r^m)
     if ans is not None:return [m]+ans
  w=solve(0,U)
  assert w is not None
  print((a,h,t),w)
def check(node,r,tokens):
 s,kids=node
 assert s and s&r==s
 left=[n-((s>>i)&1) for i,n in enumerate(tokens)]
 forced=sum(1<<i for i,n in enumerate(left) if n==0)&r
 legal={str(m) for m in M if m&s==m and forced&~m==0 and all(A[b]&m for b in bits(s^m))}
 assert set(kids)==legal
 return 1+sum(check(child,r^int(m),left) for m,child in kids.items())
root=json.loads(Path(__file__).with_name('trap.json').read_text())
print("Verified Lister nodes",check(root,U,[3]*12))
print("Opening",root[0],{m:n[0] for m,n in root[1].items()})
