"""P0 sparse reduction: three tiny boundary checks, with no graph search."""
from ports_gadgets import Pole, rel

def word(s):
    return tuple(map(int, s))

def main():
    p4 = Pole(4)
    cycle = [4, [[0,1],[1,2],[2,3],[3,0]], [0,1,2,3]]
    r = rel(p4, cycle)
    a, g = (1 << p4.index(word(s)) for s in ('0000','0101'))
    assert r & a and not r & g
    for pairs, works in [([[0,1],[2,3]],False),
                         ([[0,2],[1,3]],True),
                         ([[0,3],[1,2]],False)]:
        r = rel(p4, [4, [[0,1],[2,3],*pairs], [0,1,2,3]])
        assert bool(r & g) == works
    p3 = Pole(3)
    assert p3.words == [(0,1,2)] and rel(p3,[1,[],[0,0,0]]) == 1
    p6 = Pole(6)
    theta = [8, [[i,i+3] for i in range(3)] + [[i,6] for i in range(3)]
             + [[i+3,7] for i in range(3)], list(range(6))]
    r = rel(p6, theta)
    got = {k:sum((r>>i)&1 for i,w in enumerate(p6.words) if len(set(w))==k)
           for k in (1,2,3)}
    assert got == {1:0,2:9,3:3}
    print('PASS: 3-port star, 4-cycle and three pairings, theta',got)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
