from itertools import combinations,combinations_with_replacement,product
L=list(combinations(range(6),3))
def forbidden(l):return sum(1<<(3*x+y) for x in range(3) for y in range(3) if x not in l and y+3 not in l)
def dead(seq):return all(sum(i in l for l in seq)==3 for i in range(6)) and all(any((forbidden(l)>>j)&1 for l in seq) for j in range(9))
s=[t for t in combinations_with_replacement(L,6) if dead(t)]
print(len(s),s[:1])
def match(i):
 if not i:yield ();return
 for j in i[1:]:
  for m in match([k for k in i if k not in (i[0],j)]):yield ((i[0],j),)+m
def verify(seq,m,side):
 for yp in range(3):
  for x,z in combinations(range(3),2):
   def permits(l,w):return w+side*3 in l or yp+3-side*3 in l
   if all(any(all(permits(seq[i],w) for i in pair)for w in (x,z))for pair in m):return True
 return False
ms=list(match(list(range(6))))
def both(seq,m,n):
 for a in product(range(3),repeat=3):
  if len(set(a))==3:continue
  aa={i:w for w,p in zip(a,m) for i in p}
  for b in product(range(3,6),repeat=3):
   if len(set(b))==3:continue
   if all(all(aa[i] in seq[i] or w in seq[i] for i in p)for w,p in zip(b,n)):return True
 return False
count=0
for seq in s:
 for m in ms:
  if verify(seq,m,0):continue
  for n in ms:
   if verify(seq,n,1):continue
   count+=1
   if not both(seq,m,n):print("fail",seq,m,n);quit()
print("pass",count)
