from graph import *
from functools import cache
@cache
def poly(r):
 if not r:return {0:1}
 b=min(bits(r),key=lambda b:(A[b]&r).bit_count())
 p=poly(r^b)
 for a in bits(A[b]&r):
  q={}
  for t,v in p.items():
   for x,w in ((a,v),(b,-v)):
    if not t&(x<<12):
     z=t+x if not t&x else t-x+(x<<12)
     q[z]=q.get(z,0)+w
  p={t:v for t,v in q.items() if v}
 return p
@cache
def win(r,d,f):
 if any(not ((t>>12)&d or (t|t>>12)&f) for t in poly(r)):return True
 if any(A[b]&f for b in bits(f)):return False
 for b in bits(f):
  if not win(r^b,(d|A[b])&(r^b),(f^b)|(A[b]&d)):return False
  return True
 for b in bits(r):
  if (A[b]&r).bit_count()<3-bool(d&b):return win(r^b,d&~b,0)
 for s in sorted(sub(r),key=lambda x:(x.bit_count(),-sum((A[b]&x).bit_count() for b in bits(x)))):
  if not any(win(r^m,(d|s)&~m,d&s&~m) for m in M[::-1] if m&s==m and all(A[b]&m for b in bits(s^m))):
   moves[r,d]=s
   return False
 return True
def sub(r):
 s=r
 while s:
  yield s
  s=(s-1)&r
moves={}
for s in [7,73,1792,3584,4032]:
 print(s,[(m,win(U^m,s^m,0),moves.get((U^m,s^m))) for m in M if m&s==m and m and all(A[b]&m for b in bits(s^m))],win.cache_info(),flush=True)
def tree(r,d,f):
 assert not win(r,d,f),(r,d,f)
 if f:
  b=f&-f
  if any(A[x]&f for x in bits(f)):
   b=next(x for x in bits(f) if A[x]&f)
   return [b|(A[b]&f),{}]
  s=b|(A[b]&r)
 else:
  for b in bits(r):
   if (A[b]&r).bit_count()<3-bool(d&b):return tree(r^b,d&~b,0)
  s=moves[r,d]
 return [s,{m:tree(r^m,(d|s)&~m,(f|d&s)&~m) for m in M if m&s==m and not (s&f&~m) and all(A[b]&m for b in bits(s^m))}]
win(U,0,0); moves[U,0]=7
import json
json.dump(tree(U,0,0),open("trap.json","w"))
