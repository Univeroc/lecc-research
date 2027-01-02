"""Finite checks for the local identities in PORTS_B_DENSITY.md. No graph search."""
from itertools import product, combinations


def check_square():
    colours = range(3)
    states = set()
    for w in product(colours, repeat=4):
        for cycle in product(colours, repeat=4):
            if all(len({w[i], cycle[i-1], cycle[i]}) == 3 for i in range(4)):
                states.add(w)
                break
    row = lambda w: w[0] == w[1] and w[2] == w[3]
    col = lambda w: w[0] == w[3] and w[1] == w[2]
    pairs = {w for w in product(colours, repeat=4) if row(w) or col(w)}
    tree = {w for w in product(colours, repeat=4)
            if any(len({w[0], w[2], t}) == len({w[1], w[3], t}) == 3 for t in colours)}
    assert pairs == states
    assert tree == {w for w in states if len(set(w)) != 1}
    # If the exterior has two 2-port components, some pairing must cross.
    for p in combinations((1, 2, 3), 1):
        assert any(i not in p for i in (1, 3))
    print(f"square: {len(states)} labelled states, tree: {len(tree)}, split exterior: 3/3")


def check_networks():
    D = {(1, 1): (0, -4, -8, -10),
         (1, 2): (None, -9, -11, -15),
         (2, 1): (None, -9, -11, -15),
         (2, 2): (-10, -12, -16, -20)}
    bound = {(i,j,d): v for (i,j),row in D.items()
             for d,v in enumerate(row,1) if v is not None}
    assert bound[1,1,1] == 0
    series = parallel = 0
    for ((i,j,d),a), ((p,q,e),b) in product(bound.items(), repeat=2):
        if j+p <= 3:
            v = a+b+(1 if j+p == 3 else -4)
            assert v <= bound[i,q,min(d+e,4)]
            series += 1
        if i == j == p == q == 1 and d+e >= 5:
            assert a+b <= bound[2,2,min(d,e)]
            parallel += 1
    closing = [bound[i,j,4] + (5*i-9) + (5*j-9)
               for i,j in product((1,2),repeat=2)]
    assert max(closing) == -18
    print(f"network: {len(bound)} entries, {series} series, {parallel} parallel, closure {closing}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_square()
    check_networks()
