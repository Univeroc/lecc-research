from itertools import product,combinations
def transfer(rel):
    R={(0,0),(1,1)}
    for B in rel:R={(a,c) for a,b in R for d,c in B if b==d}
    return any(a==b for a,b in R)
def brute(rel):
    return any(all((x[i-1],x[i]) in B for i,B in enumerate(rel)) for x in product(range(2),repeat=len(rel)))
pairs=list(product(range(2),repeat=2))
F=[set(t) for i in range(5) for t in combinations(pairs,i)]
for n in (2,4):
    for rel in product(F,repeat=n):assert transfer(rel)==brute(rel)
print(16**2+16**4)
