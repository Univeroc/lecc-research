"""Cubic six-cut verification. Standard library only."""
from itertools import combinations, combinations_with_replacement, permutations
from check_six import M, P, R, bits, badp, failures

def verify_three_pairs():
    # Two complementary triples per row. Either order, arbitrary row order.
    triples = [set(t) for t in combinations(range(6),3) if 0 in t]
    cnt = 0
    for rows in combinations_with_replacement(triples,3):
        assert any(all((i in t) != (j in t) for t,i,j in zip(rows,a,b))
                   for a in permutations(range(3))
                   for b in permutations(range(3,6)))
        cnt += 1
    assert cnt == 220
    print("three complementary pairs",cnt)

def verify_abstract_example():
    C = 15261
    assert C.bit_count()==10
    assert all((r&C).bit_count()==2 for r in R)
    assert badp(0,0,C)==C<<16
    assert not failures(0,0,C)
    print("pairs",P)
    print("supported matchings",[M[i] for i in bits(C)])
    # The two live matchings containing each pair must have opposite weights.
    adj = {i:set() for i in bits(C)}
    for r in R:
        i,j = bits(r&C)
        adj[i].add(j)
        adj[j].add(i)
    cycle = [0,2,11,9,7]
    if not all(j in adj[i] for i,j in zip(cycle,cycle[1:]+cycle[:1])):
        cycle = next(list(c) for c in permutations(sorted(adj),5)
                     if all(j in adj[i] for i,j in zip(c,c[1:]+c[:1])))
    print("adj",adj,"odd cycle",cycle)
    seen = set(cycle)
    for _ in range(10):
        seen |= set.union(*(adj[i] for i in seen))
    assert len(seen)==10

if __name__ == '__main__':
    verify_three_pairs()
    verify_abstract_example()
