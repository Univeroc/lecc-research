"""# P0 四色九项的 504 份剩余投影｜独立核对

2026-12-22。只核对 p0_b9_fourfull.out 已列的 CASE。未检查上游投影的完备性。
在线检查　读取完整静态表后才选路径翻转、颜色置换和重染。
核定向检查　只用普通匹配和局部列表着色。
DP 检查　同色冲突和统一基础色名依赖各边共享同一套颜色。

删根以及全部九条异表边。每个剩余顶点的未删边恰取三行中未被删掉的行。
选择两行，只保留属于这两行的未删边。每个顶点的度数为零、一或二。
仅度一者是路径终端。即使同点的两条未删边都在选定行内，也必须保持接通。
未列顶点都是度二，不能产生额外终端。根两端无异表边，删根后都剩第 1、2 行。
选第 1、2 行时它们度二，选含第 0 行的行对时它们度一。二圈可保持原色。
真实路径给终端一个完美配对。允许任意配对，只会扩大需要处理的集合。

每次翻转整条路径时，两端交换其唯一所属行，一切内部顶点的行集合不变。
选择若干互不相交的路径后，给三行整体指定三种不同基础色，所有未删边
都符合自己的表。根两端的用色完全已知，直接检验三个逃逸目标的并集。
其余每个顶点已占的颜色从关联异表边中删除，再按边编号回溯合法着色。
重边有不同编号，两端均相交也只需检验两色不同一次。若每种配对都能成功，
则取真实配对对应的见证，即得实际着色。翻转子集、置换及重染可依赖配对。

按顺序试第 1、2 行，第 0、1 行及第 0、2 行，分别解决 360、120、24 份投影。
三组合计覆盖 504 份。只计成功的行对，枚举配对共 49,968 次。此核对未读
其他路径翻转实现。原输出文件 SHA-256 为
0A0B9845028036DF46BF4417A944E234095065BCACC701F477CF903014448D9A。
运行 python A53/p0_b9_ports_crosscheck.py 即可复核。

## Independent verification for CASE rows of p0_b9_fourfull.out only

Remove the root and all marked edges. Keep ordinary row labels on the rest.
For rows i,j, components of positive degree are alternating paths and cycles.
Even if two stubs occur at a marked vertex, keep both joined when both are
in the chosen pair. Only degree-one vertices of this subgraph are terminals.
The two root endpoints are treated individually. An arbitrary terminal
pairing over-approximates all ordinary paths, including one-edge paths.
Swapping both labels on any subset of paths keeps every unmarked list valid.
Then apply any bijection from row labels to x,y,z and extend on marked edges
from scratch. The order of quantifiers checked here is:
    exists row pair, for every terminal pairing, exists path subset,
    exists permutation, exists marked extension with escape.
No topological or list conclusions about unprinted cases are asserted.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path


X,Y,Z,A = 1,2,4,8
ROW_PAIRS = (6,3,5)
PALETTES = tuple(tuple(sum(c for i,c in enumerate(p) if mask >> i & 1)
                       for mask in range(8)) for p in permutations((X,Y,Z)))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


@lru_cache(None)
def all_pairings(index):
    if not index:
        return ((),)
    first = index & -index
    return tuple((first | second,) + rest for second in bits(index ^ first)
                 for rest in all_pairings(index ^ first ^ second))


def parse(line):
    case, info, n, *sigs = line.split()
    assert case == "CASE" and len(sigs) == int(n)
    meta = [tuple(map(int,entry.split(":"))) for entry in info.strip(",").split(",")]
    assert len(meta) == 9
    rows, lists = zip(*meta)
    assert set(rows) == {0,1,2} and set(lists) <= {11,13,14}
    edge_rows = [1 << i for i in rows] + [1]
    incidence = tuple(map(int,sigs))
    assert all(0 < v < 1024 for v in incidence)
    assert incidence.count(512) == 2
    available = []
    for v in incidence:
        used = {j for e,j in enumerate(edge_rows) if v >> e & 1}
        assert len(used) == v.bit_count()
        available.append(7 ^ sum(used))
    ends = [tuple(i for i,v in enumerate(incidence) if v >> e & 1) for e in range(10)]
    assert all(len(p) == 2 for p in ends)
    return tuple(available), ends.pop(), tuple(ends), tuple(lists)


def check(desc):
    available, (u,v), endpoints, lists = desc
    @lru_cache(None)
    def extend(allowed):
        # Distinct edge indices are retained even for parallel marked edges.
        n = len(lists)
        adj = [{j for j in range(n) if i!=j and
                not set(endpoints[i]).isdisjoint(endpoints[j])} for i in range(n)]
        def search(free, todo):
            if not todo:
                return True
            i = min(todo, key=lambda e: free[e].bit_count())
            remaining = todo - {i}
            for c in bits(free[i]):
                nxt = free.copy()
                for j in adj[i] & remaining:
                    nxt[j] &= ~c
                if search(nxt, remaining):
                    return True
            return False
        return search(list(allowed), set(range(n)))

    for pair in ROW_PAIRS:
        active = sum(1 << i for i,m in enumerate(available) if (m & pair).bit_count() == 1)
        assert active.bit_count() % 2 == 0
        @lru_cache(None)
        def good(flips):
            assert flips & ~active == 0
            rowsets = tuple(m ^ pair if flips >> i & 1 else m for i,m in enumerate(available))
            for color in PALETTES:
                occ = tuple(color[m] for m in rowsets)
                assert occ[u].bit_count() == occ[v].bit_count() == 2
                if occ[u] & occ[v] & X and (occ[u] | occ[v]) & Y:
                    continue
                allowed = tuple(L & ~(occ[p] | occ[q]) for (p,q),L in zip(endpoints,lists))
                if all(allowed) and extend(allowed):
                    return True
            return False
        trials = 0
        for matching in all_pairings(active):
            trials += 1
            masks = [0]
            for pq in matching:
                masks += [flipped | pq for flipped in masks]
            if not any(good(f) for f in masks):
                break
        else:
            return pair, active.bit_count(), trials
    return None


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    lines = (Path(__file__).with_name("p0_b9_fourfull.out")).read_text(encoding="utf8").splitlines()
    stats = Counter()
    failures = []
    cases = [parse(s) for s in lines if s.startswith("CASE ")]
    assert len(cases) == 504
    for idx,desc in enumerate(cases,1):
        result = check(desc)
        if result is None:
            failures.append(idx)
        else:
            stats[result] += 1
    print("cases", len(cases), "covered", sum(stats.values()), "remaining", len(failures))
    print("pair mask, #terminals, #all pairings per case -> #cases", sorted(stats.items()))
    print("terminal pairings certified", sum(key[2]*value for key,value in stats.items()))
    print("failed CASE numbers (1-based)", failures)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
