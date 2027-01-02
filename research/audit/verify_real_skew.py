from check_signed_pairs import *

for n in range(6,17,2):
 for line in open('R4/cubic%d.g6'%n):
  E=read6(line)
  S=stars(E)
  F=colorings(E,S)
  if len(F)<6 or sum(s for s,r in F): continue
  good=[i for i in range(len(E)) if all(sum(s for s,r in F if r[i]==r[j])==0 for j in range(len(E)))]
  for T in combinations(good,3):
   if any(len({r[i] for i in T})<3 for s,r in F):continue
   R=[(s,tuple(tuple(r[i] for i in T).index(x) for x in r)) for s,r in F]
   if any(sum(s for s,r in R if r[i]==j) for i in range(len(E)) for j in range(3)):continue
   for U in S:
    d=Counter()
    for s,r in R:d[tuple(r[i] for i in U)]+=s
    if any(d.values()):
     assert Counter(F)==Counter(by_matchings(E,S))
     print(n,line.strip(),E,T,U,len(F),d)
     quit()
 print(n,'none')

