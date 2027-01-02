from verify_port_collision import E,ports,sides,solve,product
B={0,1,2}
A={1,2,4}
for h in range(3):
 good=0
 for w in product(range(5),repeat=3):
  x,y,z=w[h],w[(h+1)%3],w[(h+2)%3]
  tri=any(len({a,b,c})==3 for a,b,c in product(A-{x,y},A-{x,z},B-{y,z}))
  D={e:(A if e in sides[h] else B).copy() for e in E}
  for j in range(3):
   for e in sides[j]:D[e].discard(w[j])
  orig=solve(D)
  assert not tri or orig,(h,w)
  good+=tri
 print(h,good)
for h in range(3):
 a,b=sides[h]
 count=0;total=0
 for p,q,c,y,z in product(range(7),range(7),range(3),range(7),range(7)):
  if len({p,q,c})<3 or y in (p,c) or z in (q,c):continue
  D={e:B.copy() for e in E}
  D[a]={p}
  D[b]={q}
  for e in sides[(h+1)%3]:D[e].discard(y)
  for e in sides[(h+2)%3]:D[e].discard(z)
  total+=1
  assert solve(D),(h,p,q,c,y,z)
 assert total==2250
 print(h,total)

