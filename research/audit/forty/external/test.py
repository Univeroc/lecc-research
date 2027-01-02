from itertools import combinations, product
from pathlib import Path
import json,hashlib
C=set(range(1,5))
E=list(combinations(range(4),2)); m=(1,2,3,4,3,4); x=(2,1,4,3,1,2)
assert all(a!=b for a,b in zip(m,x)) and all(len({a for e,a in zip(E,x) if v in e})==3 for v in range(4))
for t in C:assert any(all(t!=n for e,n in zip(E,m) if set(e)<=set(T)) for T in combinations(range(4),3))
assert all(n not in [1,2] for e,n in zip(E,m) if 0 not in e)
for e,n in zip(E,m):
 lhs=int(0 in e)
 rhs=int(n in [1,2])
 assert (lhs<=rhs if e in [(0,1),(2,3)] else lhs>=rhs)
print('K4 verified')
E=[];M=[];R=[]
def add(u,v,m,r):
 E.append((u,v));M.append(m);R.append(r)
for i,A in enumerate(combinations(sorted(C),2)):
 a=min(A);b=min(C-set(A))
 for r,h in enumerate([0,1,3]):
  add(3*i+r,18+(i+h)%6,b,r)
  add(3*i+(r+1)%3,3*i+(r+2)%3,a,r)
 assert not any(all((p[j]+p[(j+1)%3]<=2 if j==s else p[j]+p[(j+1)%3]>=2) for j in range(3)) and all(not(p[j]>0) or j in (s,(s+1)%3) for j in range(3)) for s in [-4,0,1,2] for p in product(range(3),repeat=3))
assert len(set(tuple(sorted(e)) for e in E))==36
at=[[i for i,e in enumerate(E) if v in e] for v in range(24)]
assert all(sorted(R[i] for i in L)==[0,1,2] for L in at)
used=[set() for _ in at];out=[]
def search(i):
 if i==len(E):return True
 u,v=E[i]
 for c in sorted(C-{M[i]}-used[u]-used[v]):
  used[u].add(c);used[v].add(c);out.append(c)
  if search(i+1):return True
  used[u].remove(c);used[v].remove(c);out.pop()
 return False
assert search(0)
assert all(c!=m for c,m in zip(out,M)) and all(len({out[j] for j in L})==3 for L in at)
print('24-vertex witness',out)
for f in Path('raw').glob('*.tree'):
 t=json.loads(f.read_bytes());k=f.stem
 assert not t['truncated'] and not any(i['path'].endswith('.lean') for i in t['tree'])
 assert [(b['name'],b['commit']['sha']) for b in json.loads(f.with_suffix('.branches').read_bytes())]==[('main',t['sha'])]
 for item in t['tree']:
  if item['path'].endswith('.tex'):
   data=(f.parent/(k+'_'+item['path'].replace('/','_'))).read_bytes()
   assert item['sha']==hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
   print(k,item['sha'])
import re
s=Path('REPORT.md').read_text(encoding='utf-8-sig')
assert ''.join(map(str,out))==re.search(r'(?m)^    ((?:[1-4]{6} ){5}[1-4]{6})',s).group(1).replace(' ','')
assert s.count('$')%2==0
for m in re.finditer('github.com/david44hello/([^/]+)/blob/([a-f0-9]+)/paper/([^#)]+)#L([0-9]+)-L([0-9]+)',s):
 repo,sha,file,b,e=m.groups()
 k=repo.split('_')[-1]
 assert sha==json.loads(Path('raw',k+'.tree').read_bytes())['sha']
 assert 1<=int(b)<=int(e)<=len(Path('raw',k+'_paper_'+file).read_bytes().splitlines())
print('Report witness and links checked')

