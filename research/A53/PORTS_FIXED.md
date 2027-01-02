# 一轮外围交换不够，第二轮可以改变答案

2026-12-22　项目内部证明稿。适用范围为 P0 第一类障碍的一个充分解法。三组实例都有完整列表解，均不反驳 P0 或 LECC。

## 查新与三项检查

在 arXiv 上检索 “list edge coloring conjecture” 和 “list edge colouring conjecture”，各命中 6 和 2 条。另查 “edge-Kempe” 与 “cubic”、 “multipoles” 与 “snarks”，核对了 [Fiol–Vilaltella 引理 4.1](https://arxiv.org/pdf/1308.0480)用开路径交换得到更多普通边界状态的步骤和 [Goedgebeur–Östergård 定理 1、5](https://arxiv.org/pdf/2105.01363)。后文使用普通双色分量交换，构造特意选用唯一普通分解的图。[Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 直接请求返回 403，查阅项目保存的[登记原文](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)，并联网读取[固定提交的 Lean 主文件](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，其八点图在线三色失败，离线三色成立。没有重编。未见上述资料直接解决一般离线猜想或下述有限轮数问题，检索不保证穷尽。

在线检查　预先确定全部静态列表再分出标记边，故不给在线策略。  
核定向检查　只讨论普通三边染色和标记边上的局部补色，不假设核完美定向。  
DP 检查　整条路径上的行名和端点的固定色名全图一致，不能套用任意扭转的对应。

## 1　规则与结果

$H$ 是带根边 $r$ 的三正则 Class-1 图。给 $X=H-r$ 的每条边三列表。取 $P=\{x,y,z\}$，$T$ 是异于 $P$ 的标记边集。先保留根边，在 $U=H-T$ 上从任意普通三边分解的限制出发，行名 $1,2,3$，根行为 1。一轮可以选一个行对，交换其当前双色子图中任意若干完整连通分量，允许路径和圈。最后任选行到 $P$ 的双射，要求根取 $x$ 或 $y$，然后允许 $T$ 中所有边任取其表内色正常补全。成功后删除根边，两端都避根色。

另考察先删根的规则。在 $U-r$ 上完成交换，最后只要求 $X$ 上有逃逸解，即某个根端避 $x$ 或两个根端都避 $y$。从完整根出发的成功操作可投影到先删根规则，因为删根只会把原有分量切小。两种规则均只考虑从 $H$ 的普通分解出发。

| 顶点数 | $B_X(P)$ | 保留根时最少轮数 | 先删根时最少轮数 |
|---:|---:|---:|---:|
| 36 | 24 | 2 | 1 |
| 48 | 32 | 2 | 1 |
| $50+2t$，任意整数 $t\ge0$ | 32 | 2 | 2 |

全是简单、平面、三顶点连通的图，普通三边分解模换名唯一。没有证明点数或 $B$ 最小。这里的一轮必须全图使用同一个行对。如果允许不同分量各选不同行对，须另行分析。

## 2　冻结一行的局部矛盾

一轮交换后必有一个原行 $k$ 未参与交换。记它的像为 $c$。于是未标记边中原第 $k$ 行全部取 $c$，其他行全部避 $c$，下称冻结 $(k,c)$。反方向也成立。若在这个限制下找到正常补色，其余两行相对于原名次序在每个双色分量上只能整体不动或整体交换。因为每个相邻边对必须取那两种颜色，沿分量从第一条边就确定后续整段。

取普通三角形 $vuw$，三条外接边分别在 $j,i,k$ 行，三行互异。$vu,vw,uw$ 分别在 $k,i,j$ 行。只标记 $vu,vw$，在 $P$ 中分别把 $c,d$ 替换为同一个外色 $a$，其中 $c\ne d$。三条外接边和 $uw$ 均未标记。

**若冻结 $(k,c)$，则 $v$ 的外接边只能取 $d$。** 在 $w$ 的外接边取 $c$，设 $uw$ 取 $p$。在 $u$ 的外接边必须取 $P\setminus\{c,p\}$ 中的唯一色 $q$。于是 $vu$ 只能取 $a$。$vw$ 须避开 $a,c,p$，只剩 $q$，故 $q\ne d$，从而 $p=d$。在 $v$ 的外接边须避 $c,q$，只能取 $d$。

把两个这样的三角形的 $v$ 端用同一条 $j$ 行中心边连接，左右分别取 $P\setminus\{c\}$ 的两个不同元素作为 $d$。中心边被强制成两个不同色。一个这样的构件用四个标记表项，排除一个冻结选择。即便远端放弃全部限制，这个矛盾仍成立。

当根保留时，冻结 $(1,z)$ 因根色要求自动不可能。其余八种选择各放一个构件即可。先删根时，只要两根端的四条邻边都是未标记边，冻结 $(1,z)$ 会让每个根端恰好使用 $x,y$，同样无法逃逸。其余八个构件都不涉及根，仍可在删根后使用。

## 3　图与列表的精确生成

从顶点为 $0,1,2,3$ 的 $K_4$ 开始，边的行号为两端按位异或。展开顶点 $t$ 时用三角形替换它，旧外边按行 $s$ 接到编号 $4+3t+s-1$ 的子点。两子点间的边取剩余行。每个三角形外的三条边在任意普通三边染色中必三色齐全，因为每个完美匹配在奇数点集上穿出奇数条边。缩回后是原图分解，反向延拓也唯一。因此从 $K_4$ 开始始终只有一个普通分解，忽略行名。展开保留简单性、平面性和三顶点连通性。删去至多两点时，若均在新三角形外可缩回判断。若至少一个在三角形内，原图去掉被展开点和至多另一个点后仍连通，剩下的三角形部分仍连通且至少保留一条接到外面的边。

对 50 点图，先依次展开 $0,1,\dots,6$，得到 18 点母图。留住根边 $(19,22)$ 和两个端点，其余 16 点各展开一次。以下每行选母图的两点作为一对三角形，其间旧边为中心边，旧边行号 $j\ne k$。在每个三角形内，按第 2 节为 $v,u,w$ 分配外边行 $j,i,k$，两端按 $x,y,z$ 顺序选剩余的两个 $d$。

| 母图边 | 冻结目标 | 母图边 | 冻结目标 |
|---|---|---|---|
| 7–8 | $(1,x)$ | 9–12 | $(1,y)$ |
| 10–11 | $(2,x)$ | 13–14 | $(2,y)$ |
| 15–24 | $(2,z)$ | 16–18 | $(3,x)$ |
| 17–23 | $(3,y)$ | 20–21 | $(3,z)$ |

48 点例先展开 $0,\dots,5$，再展开全部 16 点。八对中心边和根位置见[检查器](ports_fixed.py)的第三组数据。根不是中心边，根色限制只会删减可选颜色。

36 点例先展开 $0,\dots,3$，再展开全部 12 点。节约两个构件的办法是直接让根充当一个特殊构件的中心边，$j=1,i=3,k=2$。左三角形在 $vu,vw$ 分别缺 $x,z$，右三角形分别缺 $y,z$。冻结 $(2,x)$ 或 $(2,y)$ 时，左侧或右侧迫使根取 $z$。冻结 $(3,z)$ 时交换两侧各自的 $u,w$ 角色，左侧迫使根取 $x$，右侧迫使根取 $y$。故这个构件排除三种选择。其余五个常规构件对应 $(1,x),(1,y),(2,z),(3,x),(3,y)$。此处用到根色约束，不能直接移用到先删根的规则。

**较小两图若先删根，恰好一轮可逃逸。** 36 点图的五个常规构件均不接触根。一旦不交换，所有行都被冻结。常规构件要求第 1 行和第 3 行都取 $z$，不成双射。48 点图的根端来自母图点 8、9，冻结第 2 行的三个构件均不接触根，因而不交换时第 2 行无法取色。反之，按检查器最后一段的见证，两图均只需交换第 2、3 行。36 点图冻结 $(1,z)$，两根端用色集均为 $\{a,x\}$。48 点图冻结 $(1,x)$，两根端用色集依次为 $\{a,y\},\{x,y\}$。第 2 节的反方向保证一轮能够达到。这个差异说明保留根时的下界不能直接用于先删根。

## 4　两轮证书与任意大扩张

三图都可先交换行 1 和 2，再按新状态交换行 1 和 3，最后用 $1\mapsto x,2\mapsto y,3\mapsto z$ 补全。按 36、48、50 点排序，最终根色依次是 $y,x,y$。用 Z3 找到见证后固定在[标准库检查器](ports_fixed.py)的 words 中。第一串记录第一轮结束时 $U$ 全部边的行号，第二串记录最后 $H$ 全部边的颜色，两者按小端点再大端点的升序排列。检查器逐轮重建当前双色分量，验证每个分量全部交换或全部未动，另逐边检查列表、逐点检查冲突。它也直接核对各目标局部 11 条边的所有可选赋色，均无解。这些局部零计数只作交叉核对，第 2 节已给手证。

在 50 点图上反复展开根的任意一个端点，仍以原根的后继为根，三角形内三条新边全取 $P$。全部冻结矛盾保持，且两根端仍不接触标记边。两轮证书可逐轮提升，因为在被展开点的三条外边上每个时刻都有三个不同行。一次任意行对交换，若原来经过该点的分量交换，就交换穿过新三角形的同一分量。三角形内部该行对的两条边组成连接对应外边的路径，第三行保持不动。得到的状态正是新外边行号的唯一普通延拓。最终将新边按同一双射赋色，仍为正常列表解。这样得到全体 $50+2t$ 点的主张。

在项目根目录用 Python 3.11 运行以下三项，保留断言。本机均已通过。

~~~powershell
python A53/ports_fixed.py
python A53/ports_fixed.py --large
python A53/ports_fixed.py --bare
~~~

## 5　适用边界

这些图排除了只用一个行对的普遍证明策略，甚至已允许所有普通分解和任意标记边补色。未排除两轮或更多轮交换的普遍充分性，也未检验本项目其他匹配修补是否一开始即可解决这些例子。它们有许多非平凡三边割，不能直接对无割类作出判断。

## 6　附录  ports_fixed.py

~~~python
"""Verify the two-triangle obstruction. Standard Python 3.11, assertions on."""
from itertools import combinations, product
from sys import argv

P = "xyz"
R = (1, 2, 3)
E = {e: e[0] ^ e[1] for e in combinations(range(4), 2)}


def edge(a, b):
    return tuple(sorted((a, b)))


def child(t, s):
    return 4 + 3*t + s-1


def expand(t):
    adj = [e for e in E if t in e]
    assert len(adj) == 3
    for e in adj:
        s = E.pop(e)
        E[edge(sum(e)-t, child(t, s))] = s
    for s, z in combinations(R, 2):
        E[edge(child(t, s), child(t, z))] = s ^ z


bare = "--bare" in argv
small = not bare and "--large" not in argv
bound = 7 if bare else (4 if small else 6)
for t in range(bound):
    expand(t)
groups = [
    (10, 13, 2, None), (4, 5, 1, "x"), (6, 15, 1, "y"),
    (11, 12, 2, "z"), (7, 9, 3, "x"), (8, 14, 3, "y")
] if small else [
    (7, 8, 1, "x"), (9, 12, 1, "y"), (10, 11, 2, "x"),
    (13, 14, 2, "y"), (15, 24, 2, "z"), (16, 18, 3, "x"),
    (17, 23, 3, "y"), (20, 21, 3, "z")
] if bare else [
    (7, 9, 1, "x"), (10, 12, 1, "y"),
    (16, 17, 2, "x"), (6, 19, 2, "y"), (18, 21, 2, "z"),
    (8, 14, 3, "x"), (13, 15, 3, "y"), (11, 20, 3, "z")
]
ra, rb = (19, 22) if bare else ((10, 13) if small else (8, 9))
untouched = (ra, rb) if bare else ()
assert sorted(t for s in groups for t in s[:2]) == [
    t for t in range(bound, 4+3*bound) if t not in untouched]
assert E[ra, rb] == 1
root = (ra, rb) if bare else edge(child(ra, 1), child(rb, 1))
mid = dict(E)
for t in range(bound, 4+3*bound):
    if t not in untouched:
        expand(t)
palette = {e: P for e in E}
palette[root] = "xy"
witness = {e: "x" for e in E}
labels = {}

for a, b, k, c in groups:
    j = mid[a, b]
    assert j != k
    i = j ^ k
    center = edge(child(a, j), child(b, j))
    assert E[center] == j
    if c is None:
        assert center == root
        for frozen in [(2, "x"), (2, "y"), (3, "z")]:
            labels[frozen] = center
        sides = [(a, "x", "z"), (b, "y", "z")]
    else:
        labels[k, c] = center
        sides = [(t, c, d) for t, d in zip((a, b), P.replace(c, ""))]
    for t, h, d in sides:
        v, u, w = (child(t, s) for s in (j, i, k))
        vu, vw, uw = edge(v, u), edge(v, w), edge(u, w)
        assert (E[vu], E[vw], E[uw]) == (k, i, j)
        palette[vu] = P.replace(h, "a")
        palette[vw] = P.replace(d, "a")
        witness[uw] = "y"
        witness[vu], witness[vw] = ("a", "z") if h == "z" else ("z", "a")

assert set(labels) == {(k, c) for k in R for c in P if (k, c) != (1, "z")}
assert sum("a" in L for L in palette.values()) == 4*len(groups)
vertices = sorted({v for e in E for v in e})
assert len(vertices) == 6*len(groups)+len(untouched) and 2*len(E) == 3*len(vertices)
assert E[root] == 1
if bare:
    assert all("a" not in palette[e] for e in E if not set(root).isdisjoint(e))
for v in vertices:
    assert sorted(E[e] for e in E if v in e) == [1, 2, 3]
    if not bare:
        assert len({witness[e] for e in E if v in e}) == 3
if not bare:
    assert all(witness[e] in palette[e] for e in E)
print("n",len(vertices),"m",len(E),"B",4*len(groups),"root", root)


def count_extensions(k, c):
    # Local projection on two triangles plus their four boundary edges.
    # Ignore any extra restrictions at far endpoints of the four edges.
    v, z = labels[k, c]
    tri = {s for t in (v, z) for s in range(4 + 3*((t-4)//3), 7 + 3*((t-4)//3))}
    domain = {}
    for e, row in E.items():
        if tri.isdisjoint(e):
            continue
        L = palette[e]
        if "a" in L:
            domain[e] = L
        elif row == k:
            domain[e] = c if c in L else ""
        else:
            domain[e] = L.replace(c, "")
    assert len(domain) == 11
    if bare:
        assert root not in domain
    incident = [[r for r, e in enumerate(domain) if t in e] for t in tri]
    return sum(all(len({seq[r] for r in indexes}) == 3 for indexes in incident)
               for seq in product(*domain.values()))


for (k, c), e in labels.items():
    n = count_extensions(k, c)
    print("frozen", k, c, "center", e, "local extensions", n)
    assert n == 0


# First word: rows after swapping 1/2, in lexicographic order of unmarked
# edges (root included). Second word: final colours on all edges after a 1/3
# swap, 1->x, 2->y, 3->z, and arbitrary proper completion of the marked edges.
words = (
    "322331133123212232213222123123",
    "xzyayxzyxaxzaxzzxayzzyxayzyazxayyzzzayyxayxazyxxzyazax"
) if small else (
    "2313131233113331233123323323321312113112213",
    "yzxzxxazzyxzaxyxzaxzxyzayzzaxxyzyaxazyxzayyzxazayxzzaxyyzaxyzayzxaxyayxxzya"
) if bare else (
    "2213211321123212312112232123233233213213",
    "zayyxzzyxaxzayxxzayzxayxxyzaxyyzxzazyayzayxxayxzyayxzayyxazxazyzxxyzaxya"
)
U = sorted(e for e in E if "a" not in palette[e])
start = {e: E[e] for e in U}
after = dict(zip(U, map(int, words[0]), strict=True))
final = dict(zip(sorted(E), words[1], strict=True))
last = {e: P.index(final[e])+1 for e in U}


def check_step(source, target, i, j):
    pool = {e for e in U if source[e] in (i, j)}
    swapped = []
    assert all(source[e] == target[e] for e in U if e not in pool)
    while pool:
        first = min(pool)
        component = {first}
        active = list(first)
        while active:
            v = active.pop()
            for e in [f for f in pool if v in f]:
                pool.remove(e)
                component.add(e)
                active.append(sum(e)-v)
        flip = target[first] != source[first]
        assert all(target[e] == (i+j-source[e] if flip else source[e])
                   for e in component)
        if flip:
            swapped.append((first, len(component)))
    for v in vertices:
        incident = [target[e] for e in U if v in e]
        assert len(incident) == len(set(incident))
    print("swap", i, j, "(first edge, size)", swapped)


check_step(start, after, 1, 2)
check_step(after, last, 1, 3)
assert all(final[e] in palette[e] for e in E)
for v in vertices:
    assert len({final[e] for e in E if v in e}) == 3
print("two rounds OK, root", root, final[root])

# When deleting the root before all swaps, there are one-round escapes
# in the two smaller graphs. No changes on U would freeze all three rows.
if not bare:
    frozen, word = (
        "z", "xazzyxyazzxxyaxayzxxayzzyyxayxa-zyyyxzzaxzxazyxxyzaxya"
    ) if small else (
        "x", "zaxxyzzyxayzay-xzxyazazxxyyyzxazayxzyayzayxxzyazyayzzyxxzyazazxyyyzxazya"
    )
    esc = dict(zip(sorted(E), word, strict=True))
    assert esc.pop(root) == "-"
    assert all(esc[e] in palette[e] for e in esc)
    for v in vertices:
        F = [esc[e] for e in esc if v in e]
        assert len(set(F)) == len(F)
    ends = [{esc[e] for e in esc if v in e} for v in root]
    assert "x" not in (ends[0] & ends[1]) or "y" not in (ends[0] | ends[1])
    assert all((E[e] == 1) == (esc[e] == frozen) for e in U if e != root)
    print("delete first: one round OK, root-end sets", ["".join(sorted(F)) for F in ends])
~~~
