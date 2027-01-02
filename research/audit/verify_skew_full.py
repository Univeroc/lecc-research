from verify_skew_lists import E,L,F
from sympy import symbols,expand
from itertools import combinations
z=symbols("z:6")
x=[sum(z[c] for c in l) for l in L]
y=[sum(z[c]*z[d] for c,d in combinations(l,2)) for l in L]
w=[a*b*c for a,b,c in (tuple(z[j] for j in l) for l in L)]
U=sum(x)
rows=[]
for s,r in F:
 X=[sum(x[e] for e in range(24) if r[e]==i) for i in range(3)]
 h=[expand((X[i]**2+sum(z[c]**2 for e in range(24) if r[e]==i for c in L[e]))/2) for i in range(3)]
 rows.append((s,r,X,h))
bad=[]
for e,f in combinations(range(24),2):
 R=T=v=0
 for s,r,X,h in rows:
  a,b=r[e],r[f]
  H=sum(h)
  I=int(a==b)
  v+=s*I
  T+=s*I*X[a]
  J=I*(U*X[a]-3*(X[a]**2-h[a])-H)
  R+=s*(-H*(X[a]-X[b])-3*(h[a]*X[b]-h[b]*X[a])+(x[e]-x[f])*(2*X[a]*X[b]+J))
 P=expand(2*R+(y[e]-y[f])*(U*v-3*T)+v*(y[e]*x[f]-x[e]*y[f]-3*(w[e]-w[f])))
 if P:bad.append((e,f,P))
print(len(bad),bad[:1])
assert len(bad)==60
assert next(P for e,f,P in bad if (e,f)==(1,8)).coeff(z[0],2).coeff(z[1],1)==4
