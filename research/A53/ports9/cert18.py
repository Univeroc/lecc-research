from pathlib import Path
import re
from itertools import combinations_with_replacement,product
report_path=Path(__file__).resolve().with_name('P0_PORTS_NINE_RESULT.md')
if not report_path.is_file():report_path=report_path.parent.parent/report_path.name
report=report_path.read_text(encoding='utf8')
rows=re.findall(r'^\| ([01]{2}　[01]{2}　[01]{2}) \| ([24]) \| ([ 0-9]+) \| ([01]{18}) \|$',report,re.M)
assert len(rows)==8
words=['00','01','10','11']
seen=set()
for s,count,path,marks in rows:
 codes=s.split()
 orbit={tuple(sorted(''.join(str(int(c)^f) for c in u[::k])for u in codes))for f,k in product(range(2),[1,-1])}
 assert not seen&orbit and len(orbit)==int(count)
 seen.update(orbit)
 M=[(6,7),(8,9),(10,11),(12,13),(14,15),(16,17)]
 rowsA=[(0,1),(3,2),(4,5)]
 rowsB=[(2,4),(5,0),(1,3)]
 H=[]
 for i in range(3):
  for b,(a,c) in enumerate([rowsA[i],rowsB[i]]):
   if codes[i][b]=='1':a,c=c,a
   H.extend([(i,M[a][b]),(M[a][1-b],M[c][b]),(M[c][1-b],i+3)])
 def edge(x,y):return tuple(sorted((x,y)))
 R=[edge(x,y)for x,y in H]
 P=list(map(int,path.split()))
 assert len(P)==len(set(P)) and len(P)%2==0 and P[0]<6 and P[-1]<6 and P[0]%3!=P[-1]%3
 for i,(x,y) in enumerate(zip(P,P[1:])):
  if i%2:
   assert edge(x,y) in M
   R.append(edge(x,y))
  else:R.remove(edge(x,y))
 assert len(R)==17 and all(marks[x]!=marks[y]for x,y in R)
 print('OK',s.replace('　',' '),len(R))
assert seen==set(combinations_with_replacement(words,3))
print('8 certificates, 20 multisets, all residual edges checked')
