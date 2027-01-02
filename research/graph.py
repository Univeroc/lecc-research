E=[(i,j) for i in (0,1) for j in (2,3,4)]+[(i,i+3) for i in (2,3,4)]+[(6,7),(5,7),(5,6)]
U=4095
def bits(s):
 while s:
  yield s&-s
  s&=s-1
A={1<<i:sum(1<<j for j,f in enumerate(E) if i!=j and set(e)&set(f)) for i,e in enumerate(E)}
M=[m for m in range(U+1) if all(not A[b]&m for b in bits(m))]
