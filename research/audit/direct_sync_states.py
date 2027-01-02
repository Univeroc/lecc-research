from itertools import product
for y,words in [(2,'012/012 023/023 123/123'),(3,'012/012 012/013 012/023 012/123 013/013 023/013 123/013')]:
 for word in words.split():
  A,B=[set(map(int,s)) for s in word.split('/')]
  states=[[],[]]; empty=[]
  for p,q,c in product(range(4),repeat=3):
   pairs=[(i,j) for i in A-{p,c} for j in B-{q,c} if i!=j]
   if not pairs:empty.append((p,q,c));continue
   bs=[{b for b in (0,1) if {p,i}=={2,b} and {q,j}=={y,b}} for i,j in pairs]
   if all(bs):
    for b in set.union(*bs):states[b].append((p,q,c))
  print(y,word,states,len(empty))
  assert all(states)==(y==3 or word=='012/012')
  if all(states):
   assert all(c==1-b for b in (0,1) for p,q,c in states[b])
   W=set(states[0]+states[1]+empty)
   proj=[{t[i] for t in W} for i in range(3)]
   widths=[max(sum(t[:i]+t[i+1:]==w[:i]+w[i+1:] for t in W) for w in W) for i in range(3)]
   assert max(widths)<=2
   if y==3 and word!='012/013':
    i=0 if word.startswith('012/') else 1
    assert widths[i]==1
    assert proj[i]==({0,1,2} if word=='012/012' else {0,1,3} if word=='013/013' else {0,1})
   if y==3 and word=='012/013':assert proj[2]=={0,1}
   print('projections',proj,'widths',widths)
   if word in ('012/023','012/123','023/013','123/013'):
    i=0 if word.startswith('012/') else 1
    assert all(a[i]==b[i] for a in W for b in W if a[2]==b[2])
    assert any(all(t[0]==t[1]==b for t in states[b]) and states[b] for b in (0,1))
