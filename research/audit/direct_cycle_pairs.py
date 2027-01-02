from itertools import combinations,product
T=list(map(set,combinations(range(7),3)))
for A,B,L in product(T,repeat=3):
 def ok(x,y):return bool(L-((A-{x})|(B-{y})))
 safe={x for x in A if all(ok(x,y) for y in B)}
 assert safe=={x for x in A if L-(A-{x})-B or L-(A-{x})==B}
 assert all(any(ok(x,y) for y in B) for x in A)
 if A==B:assert all(ok(x,x) for x in A)
 else:assert safe or any(all(ok(x,y) for x in A) for y in B)
print(len(T)**3)
