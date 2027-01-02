"""P0, B_X=9. Row projections only, no assumptions on the graph order."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

P = frozenset("xyz")
TARGETS = [(0, "x"), (0, "y"), (1, "y"), (1, "z"), (2, "y"), (2, "z")]

@lru_cache(None)
def rows(k, deficit):
    # All multisets of non-P lists with the prescribed column sums, in sorted order.
    pool = [frozenset(t) for t in combinations("xyzabc"[:3+k], 3) if frozenset(t) != P]
    def visit(left, lo):
        if not any(left):
            yield ()
            return
        for j in range(lo, len(pool)):
            t = pool[j]
            nxt = tuple(n - int(c not in t) for c, n in zip("xyz", left))
            if min(nxt) >= 0:
                for tail in visit(nxt, j):
                    yield (t,) + tail
    return tuple(visit(deficit, 0))

def direct(R):
    # Distinct rows must use disjoint sets of external repair colours.
    for base in permutations("xyz"):
        if base[0] == "z":
            continue
        bad = [(i,L-P) for i,row in enumerate(R) for L in row if base[i] not in L]
        for choice in product(*(E for _,E in bad)):
            used = {(i,q) for (i,_),q in zip(bad, choice)}
            if len(used) == len(set(choice)):
                return True
    return False

def simple_match(R):
    # Over-delete all repair colours AND c at every remaining edge.
    for i,c in TARGETS:
        repairs = [L-P for L in R[i] if c not in L]
        for picked in product(*repairs):
            remove = {c, *picked}
            if all(len(L-remove)>=2 for j,row in enumerate(R) if j!=i for L in row):
                return True
    return False

def canon(R,k):
    return min(tuple(tuple(sorted("".join(sorted(d.get(q,q) for q in L)) for L in R[i])) for i in order)
        for perm in permutations("abc"[:k]) for d in [dict(zip("abc",perm))]
        for order in ((0,1,2),(0,2,1)))

def scan(k):
    ext = "abc"[:k]
    counts = Counter()
    survivors = set()
    for i,j in product(range(3), repeat=2):
        needs = [tuple(int((r,c)!=(0,2)) + int((r,c)==(i,j)) for c in range(3)) for r in range(3)]
        for R in product(*(rows(k, r) for r in needs)):
            Ls = sum(R,())
            if k==3 and any(sum(q in L for L in Ls)!=3 for q in ext):
                continue
            if any(set().union(*(L for L in Ls if q in L)) != P.union(ext) for q in ext):
                continue
            counts['initial'] += 1
            if direct(R):
                continue
            counts['after_direct'] += 1
            if simple_match(R):
                continue
            counts['after_match'] += 1
            survivors.add(canon(R,k))
    print(k, *(counts[t] for t in ('initial','after_direct','after_match')), len(survivors))
    return sorted(survivors)

if __name__ == "__main__":
    print("k initial after_direct after_match orbits")
    for k in (1,2,3):
        for R in scan(k):
            print(" | ".join(" ".join(row) for row in R))
