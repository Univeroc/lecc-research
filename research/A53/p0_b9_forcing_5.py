"""Reference test for alternating cycle/path obstruction. No LECC instances."""
from itertools import product


def witnesses(seq):
    # None denotes the root, which can only transmit 0 to 0.
    n = len(seq)
    for h, S in enumerate(seq):
        if S is None or len(S) != 1:
            continue
        a, = S
        arc = [h]
        for j in range(h + 1, h + n + 1):
            k = j % n
            arc.append(k)
            R = seq[k]
            if R is None:
                if a != 0:
                    break
            elif len(R) == 1:
                if a in R:
                    yield arc
                break
            elif len(R) == 2 and a in R:
                a = next(t for t in R if t != a)
            else:
                break


def direct(seq):
    if seq[0] is None:
        return any((w[0] != 0 or w[-1] != 0) and
                   all(a != b for a,b in zip(w,w[1:]))
                   for w in product(*seq[1:]))
    return any(all(a != b for a,b in zip(w, w[1:]+w[:1]))
               for w in product(*seq))


def balance(seq, arc, colors):
    h, g = arc[0], arc[-1]
    s = lambda i: 1 - 2 * (i % 2)
    for p in colors:
        lhs = sum(s(i) * (p in seq[i] if seq[i] is not None else
                          2 * (p == 0)) for i in arc)
        assert lhs == 0
        if p in (0, 1):
            mult = int(h == g) * s(h) * (p in seq[h])
            root = int(seq[0] is None and 0 in arc)
            m = sum(s(i) * (p not in seq[i]) for i in set(arc)
                    if seq[i] is not None)
            assert m == (mult if h == g else (s(h)+s(g))//2) + root * (1-2*p)


if __name__ == '__main__':
    for q, bound in ((3, 6), (5, 4)):
        colors = range(q)
        choices = [tuple(p for p in colors if (k >> p) & 1)
                   for k in range(1, 1 << q) if k.bit_count() <= 3]
        for root in (False, True):
            cases = failed = arcs = 0
            for n in range(2, bound+1, 2):
                for w in product(choices, repeat=n-root):
                    seq = (None,) + w if root else w
                    bad = list(witnesses(seq))
                    assert bool(bad) != direct(seq), seq
                    for arc in bad:
                        balance(seq, arc, colors)
                    cases += 1
                    failed += bool(bad)
                    arcs += len(bad)
            print(q, 'path' if root else 'cycle', cases, failed, arcs)
