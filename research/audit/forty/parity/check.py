from itertools import product, permutations
for x in product(range(2), repeat=3):
    assert any(all(a!=b for a,b in zip(x,y)) for y in permutations(range(3))) == (len(set(x))>1)
for x in product(range(2), repeat=3):
    assert any(len({x[0],x[1],t})>1 and len({1-t,x[2],0})>1 for t in range(2)) == any(x)
for x in product(range(2), repeat=3):
    assert (len({(i+x[i])%3 for i in range(3)})==3)==(len(set(x))==1)
print('NAE, OR, copy: 8 inputs each OK')
