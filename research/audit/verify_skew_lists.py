from check_signed_pairs import read6,stars,colorings,by_matchings,Counter
E=read6("OQ?HeAGQ@GA_?o?I?A_?F")
S=stars(E)
F=colorings(E,S)
assert len(F)==6 and Counter(F)==Counter(by_matchings(E,S))
L=[{3,4,5} for e in E]
for c,(v,t) in enumerate(zip((0,1,4),(0,3,10))):
 for e in S[v]:
  if e!=t:L[e]={3,4,c}
d=Counter()
M=[[0]*3 for _ in range(3)]
for s,r in F:
 p=tuple(r[i] for i in (0,3,10))
 assert len(set(p))==3
 a=[[sum(r[e]==i and c in L[e] for e in range(24)) for c in range(6)] for i in range(3)]
 assert all(a[i]==[int(i!=x) for x in p]+[8,8,6] for i in range(3))
 for e in range(24):d[e,tuple(a[r[e]])]+=s
 for i,e in enumerate(S[12]):
  for j,f in enumerate(S[12]):M[i][j]+=s*a[r[e]][0]*a[r[f]][1]
assert not any(d.values())
print(M)
print([(i,j,z) for i in range(24) for j in range(i) if (z:=sum(s for s,r in F if r[i]==r[j]))][:2])
