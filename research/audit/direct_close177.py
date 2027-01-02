from itertools import product
H=[tuple(map(int,e)) for e in '01 02 03 14 15 24 26 37 38 45 57 68 69 79 89'.split()]
def count(mask):
    E=[]
    for v in range(6):
        if mask>>v&1:
            E.extend((10*v+a,10*v+b) for a,b in H if 1 not in (a,b))
    def end(v,i):return 10*v+([0,4,5][i] if mask>>v&1 else 1)
    E.extend((end(i,j),end(j+3,i)) for i,j in product(range(3),repeat=2))
    def visit(taken,R):
        if not R:return 1
        def choices(e):return 7 & ~(taken.get(e[0],0)|taken.get(e[1],0))
        e=min(R,key=lambda e:choices(e).bit_count())
        a,b=e
        return sum(visit({**taken,a:taken.get(a,0)|c,b:taken.get(b,0)|c},R-{e}) for c in (1,2,4) if choices(e)&c)
    return visit({},set(E))
for mask in range(64):assert count(mask)==12
print('64 placements, each 12 labelled colourings')
