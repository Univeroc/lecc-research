# STRIKE_TASK_01｜自适应 Tan 剥色的最小起点障碍

**第 2 问为假。最小阶数为 10，最少实用色数为 4。** 以下简单、循环 4 边连通的三正则 Class‑1 图有 15 条边。对同一套静态三元表，所有普通分解和所有方向合计产生 12 种不同的端点秩。在全部 $12\times4=48$ 个组合中，支持的偏好有向图都只有一个强连通分量，且该分量内都有循环偏好五圈。第 3 节逐格给出五圈，第 4 节用手证排除所有更小阶数，不限制色盘大小。

**第 1 问要区分局部操作。** 如果每个单色块都必须对较优邻边封闭，连第一步都不存在。如果允许只给选中匹配的实际冲突边记账，本例能在固定秩下一步降至偶圈。第 5 节证明这个较宽规则的精确条件，并给出本例所需的最小首步匹配大小。宽规则的一般全程存在性尚未证明。本例有显式完整列表染色。

## 1　查新与三道屏障

本轮检索了 arXiv 的 [coloring](https://arxiv.org/search/?query=list+edge+coloring+conjecture&searchtype=all) 和 [colouring](https://arxiv.org/search/?query=list+edge+colouring+conjecture&searchtype=all)、Tan stable partition、stable matching odd cycle、Fleiner restricted lists、kernel-perfect orientation、Gale–Shapley、[Palomar 近期登记](https://data.palomar-registry.org/recent.json)、Crossref 和公开 Lean 源码。没有在可读取的结果中找到覆盖这里全部量词的现成定理。部分 Crossref、OpenAlex、期刊和 JSTOR 请求限流或拒绝访问，Fleiner 限制列表方向未取得可直接套用的原文结论。检索不保证穷尽。

- [Tan 1991](https://doi.org/10.1016/0196-6774(91)90028-W) 核到出版记录。稳定分划条件与奇圈结论按 [Pittel §1](https://arxiv.org/html/1705.08340v1) 和 [Glitzner–Manlove 定理 2.10](https://arxiv.org/html/2406.00437v4) 的陈述核对。**任意循环偏好奇圈**与**稳定分划中的奇圈**有区别。前者的存在不能判定稳定匹配不存在。本报告的反证直接检查前者，不依赖稳定分划存在定理。
- [McDonald 定理 2](https://arxiv.org/html/1508.01820v1) 给出线图核完美定向的判据。下文只使用边间偏好弧和实际支持上的可达性。[Cao 等定理 3](https://arxiv.org/html/2612.35796)、[Narayanan 等定理 1.1](https://arxiv.org/html/2610.16258v1)、[Jafari v2](https://arxiv.org/html/2608.22895v2) 的预印本结果有各自的图类条件，未将其外推到本题。
- [固定版 G₈ 源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 分列静态可染与在线失败。[一般 LECC 规格](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean) 的主命题仍以 `sorry` 结尾。本轮读源码，未编译 Lean。

**在线**　先读完整列表构造每个支持，再同时检查所有秩和首色。第 5 节的选择需要预知整行的共同色，无法推出 Catlin 图 $G_8$ 在线三可涂。  
**核定向**　仅在实际排除循环偏好奇圈时才可按题设调用 Tan。下面直接检验反例及一份具体稳定匹配，未假定非二部线图核完美。  
**DP**　支持、整行同色及两端冲突删除都使用同一全局色名。对应扭转破坏该条件，余偶圈的普通二列表结论也不能推广到任意 2-DP。

## 2　完整输入与假设核对

顶点为 $0,\ldots,9$。两位数表示无向边，保留前导零。表中 `123` 表示集合 $\{1,2,3\}$。右栏是一份完整实际解，方便分辨策略反例与猜想反例。

| 边 | 静态表 | 实际解 |
|---|---|---|
| 03 | 123 | 1 |
| 14 | 234 | 2 |
| 25 | 124 | 2 |
| 06 | 123 | 3 |
| 16 | 134 | 1 |
| 26 | 124 | 4 |
| 17 | 124 | 4 |
| 27 | 124 | 1 |
| 37 | 124 | 2 |
| 08 | 123 | 2 |
| 48 | 123 | 3 |
| 58 | 123 | 1 |
| 39 | 134 | 3 |
| 49 | 134 | 1 |
| 59 | 134 | 4 |

每点度三，边无重无环。以下三个完美匹配构成一份普通分解，编号与真实色相互独立。

$$
\begin{aligned}
M_0&=\{37,14,08,26,59\},\\
M_1&=\{17,48,06,25,39\},\\
M_2&=\{03,16,27,58,49\}.
\end{aligned}
$$

$M_0\cup M_1$ 按 `3714806259` 走一圈，故图连通。取 $M_2$ 为中秩，偶圈按所写方向定向，就是下表 A+。

**割条件。** 由边表逐对检查，相邻两点没有公共邻点，故无三角形。取割的较小岸 $U$，令 $s=|U|$。对 $s=2,3,4$，内边至多分别为 $1,2,4$ 条，割至少为 $4,5,4$。若 $s=5$ 且有六条或更多内边，由于没有三角形，诱导图只能是 $K_{2,3}$。具体地，最大度小于三时至多五边，存在度三点时它的三个邻点独立，第五点必须接满这三点才有六边。但全图中没有两点的邻点集相同。故五点岸至多五条内边，割至少五。单点岸不含圈。于是无非平凡三边及以下割，且无非平凡紧奇割。

**支持。** 记 $\nu$ 为最大匹配大小。每行给出的匹配已经足以证明严格不等式。后三行各有一个孤立点，分别为 $9,2,0$，所以所列大小也确为最大值。

| 色 | 支持边数 | 支持内匹配 | $3\nu$ |
|---|---:|---|---:|
| 1 | 14 | 03 16 27 58 49 | 15 |
| 2 | 11 | 03 26 17 58 | 12 |
| 3 | 10 | 06 14 39 58 | 12 |
| 4 | 10 | 14 26 37 59 | 12 |

边数合计 $45=3\cdot15$。每色均有缺席，均满足 $|S_c|<3\nu(S_c)$。每色含奇圈由下节直接见证。每点的秩为 $0,1,2$，每边两端秩和为二，所以起点逐边 $b(e)=2<3$。

## 3　全部秩与全部汇分量的五圈证书

把中秩完美匹配记为 $M$。可选的 $M$ 恰为补图 $H-M$ 全由偶圈组成的完美匹配。必要性来自另两行的交替性，充分性来自在各偶圈交替分行。检查全部 $\binom{15}{5}=3003$ 个五边子集共得八个完美匹配，其中两项不合格。

| 排除的匹配 | 补图的两个五圈 |
|---|---|
| 03 16 27 48 59 | 37149 和 06258 |
| 03 26 17 58 49 | 37259 和 06148 |

其余六项的补图均为单个十圈，正、反向分别产生一份秩。每个十圈按奇偶位置交替取边就能恢复另外两条普通行，互换行名不增加秩。正向以表内次序行走，末位回到首位。每点出边秩零，中间匹配秩一，入边秩二。反向只交换零、二。

| 编号 | 中秩匹配 | 正向十圈 |
|---|---|---|
| A | 03 16 27 58 49 | 3714806259 |
| B | 03 26 17 48 59 | 3725806149 |
| C | 14 06 27 58 39 | 4803716259 |
| D | 14 26 37 08 59 | 3061725849 |
| E | 25 06 17 48 39 | 4162730859 |
| F | 25 16 37 08 49 | 3062714859 |

在支持边集上画弧 $e\to f$ 当且仅当两边在某个端点相邻且该端点严格偏好 $f$。每格的五位数字表示按顺序行走的五圈，末位回首位。行是完整秩，列是真色，**每格的唯一汇分量等于该列整个支持**。

| 秩 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| A+ | 06258 | 06258 | 06148 | 14937 |
| A- | 85260 | 85260 | 84160 | 73941 |
| B+ | 06258 | 06258 | 06148 | 14937 |
| B- | 85260 | 85260 | 84160 | 73941 |
| C+ | 06258 | 06258 | 03948 | 72593 |
| C- | 85260 | 85260 | 84930 | 39527 |
| D+ | 06258 | 06258 | 84930 | 72593 |
| D- | 85260 | 85260 | 03948 | 39527 |
| E+ | 62730 | 62730 | 85930 | 73941 |
| E- | 03726 | 03726 | 03958 | 14937 |
| F+ | 62730 | 62730 | 85930 | 14937 |
| F- | 03726 | 03726 | 03958 | 73941 |

**核验方法。** 对每格取支持中编号最小的边为根，分别沿弧和反弧求闭包。两次闭包的大小对每一行均为 $(14,11,10,10)$，即每条支持边都能到根且根能到每条支持边。再逐格检查五条边的表和五个严格比较。第 6 节的标准库程序直接读取本报告中的表格完成这些有限检验。

例如 A+ 的色 3 沿 `06148`，五点处的（前驱边秩，后继边秩）依次为 $(2,0),(2,1),(1,0),(2,0),(2,0)$。反向秩同时反转所有偏好弧，因此反向五圈也逐点合格。

这就否定了第 2 问。任何非空、对同色较优邻边封闭的块也必须包含从其中任一边可达的全部支持边。在本例中，这样的块只能是整个支持。即使首步允许重新选择普通分解及所有方向，结论仍成立。

## 4　最小性手证

设一个起点反例使用 $q$ 种真色。因每表三项且无公共色，$q\ge4$。三正则简单图阶为偶数且至少为四。

**必要条件。** 对任一真色 $c$，若某点 $v$ 在 $S_c$ 内度一，唯一边为 $e$，就把包含 $e$ 的普通行与另一行配对，将相应偶圈定向成 $e$ 进入 $v$。于是 $e$ 在另一端秩零，在 $v$ 无同色邻边，故在支持内无出弧。单边汇分量没有奇圈，矛盾。每个支持的非孤立点度数因此只能为二或三。

**四点。** 母图只能为 $K_4$。含奇圈的支持若仅三边，就是饱和三角形。若四边，则在三角形上多出一条通向第四点的边，出现度一。故每色至少五边，合计至少 $20>3\cdot6$。

**六点与八点的图类。** 六点或八点的三角形若存在，其三条出边形成循环三割，因为补岸有 $s\ge3$ 点、$(3s-3)/2\ge s$ 条边，必含圈。因此母图无三角形。最短奇圈没有弦，否则会产生更短奇圈。六点时五圈的五条外臂无法由一个外点承接。八点时同理排除七圈，只剩五圈。五圈外三个点诱导两条边，构成三点路。路的中点在圈上有一个邻点，两端点各有两个互不相邻的圈上邻点。固定中点所接的圈点后，剩下四点沿圈排成一路，分为两个不相邻点对的方法唯一。因此母图唯一，即 Wagner 图 $W$。它可以写成八圈 $01234567$ 加四条对径边 $04,15,26,37$，其中 $01234$ 是一个五圈。

**八点的额外限制。** 若 $e=uv$ 是 $W$ 的任一边，则能令它为中秩边，并任意指定 $u,v$ 的各一条其他边为该点的出边。由旋转只需两类。

- 对 $01$，取中秩匹配 $01,23,45,67$。补图两圈 $2156$ 与 $4073$ 分别包含 $1,0$，可独立定向。
- 对 $04$，全体对径边作中秩时，八圈正反向给出出边对 $(01,45),(07,34)$。改取中秩 $04,12,37,56$，补圈 $70154326$ 正反向给出 $(01,34),(07,45)$。

故支持中不可能有一条边连接两个支持度二的点。否则把两端各自缺席的边指定成出边，这条中秩边又成为单边汇。

设支持有 $u$ 个非孤立点，其中 $b$ 个度二。由含奇圈知 $u\ge5$。度二点间没有支持边，故
$$
2b\le3(u-b),\qquad |S_c|=(3u-b)/2 .
$$
从非孤立点集到孤立点集的母图割至多 $b$ 条，因为每个度二点只缺一条边。若 $u=5,6$，由补岸大小三、二及无三角形，该割至少五、四条，而 $b\le3$，矛盾。若 $u=7$，则 $3\le b\le4$，由奇偶性 $b=3$。于是 $|S_c|=9$ 且 $\nu(S_c)\le3$，违反严格非饱和。故只能 $u=8$，从而 $b\le4$，每色至少十边。总需求至少 $40>3\cdot12$，仍矛盾。

综上，十点、十五边和四种真色同时达到第 2 问反例的最小值。这个下界不依赖随机样本、图生成器或预设四色上限。

## 5　局部色块究竟需要什么条件

**单色局部记账引理。** 固定当前秩及支持 $S_c$。选择非空匹配 $A\subseteq S_c$ 染 $c$。记 $W$ 为 $S_c\setminus A$ 中与 $A$ 相邻的边，且仅从这些边删去 $c$。对边 $e$ 记 $N^+(e)$ 为比它好的当前邻边集。在简单图中，以下条件足以保持预算，在每条边都满足 $b(e)=|L(e)|-1$ 时也必要。

$$
\forall e\in W,\qquad N^+(e)\cap A\ne\varnothing . \tag{1}
$$

证明很直接。对余边 $e$，列表长度减少 $\mathbf 1_{e\in W}$，预算数减少 $|N^+(e)\cap A|$。相减即得。若有余量，精确条件为这两个减少量之差不超过原余量 $|L(e)|-1-b(e)$。选择块本身为 $A$ 时，它无相邻边，当然也无循环偏好奇圈。此时真正要验证的内容全在块外的 (1)。若另行要求色块对所有较优邻边封闭，第 3 节已排除这种选择。

**一个可推广的正引理。** 在任意三正则 Class‑1 图上，若某普通行 $M$ 的所有边有共同色 $c$，令该行为中秩。每条非匹配边在其入端都更喜欢该端的中秩边。故 $M$ 是 $S_c$ 上的稳定匹配，即使 $S_c$ 有循环偏好奇圈。给 $M$ 染 $c$ 后只余偶圈，每张表至少两项。各圈若所取二元表全同则交替染，否则选相邻异表，从其中一张取另一张没有的色，背离另一张沿圈贪心，最后一边自动避开首色。全程无需换秩。本例取 A+，用色 1 染 A 行的中秩匹配即可，第 2 节右栏给出一种收尾。

**本例最小的局部首步为三条边。** 第 6 节遍历 12 种秩、四种真色和每种支持内全部一、二边匹配，没有一份满足 (1)。三边即可完成全程。固定 B+，按下表逐行使用 (1)。例如首步对 $03,14,26,27,08,58$ 的较优见证依次为 $06,48,25,25,06,48$，而 $17,37$ 都保留色 2。

| 步 | 真色 | 同时染的匹配 | 实际删色的余边 |
|---|---|---|---|
| 1 | 2 | 06 25 48 | 03 14 26 27 08 58 |
| 2 | 1 | 03 16 27 49 58 | 37 17 26 39 59 08 |
| 3 | 2 | 17 | 37 |
| 4 | 3 | 08 14 39 | 59 |
| 5 | 4 | 26 37 59 | 无 |

所以本例既不迫使多色联合吸收，也不迫使动态换秩。较宽版本的第 1 问仍须证明，每个允许的输入都存在一个初始秩和一串满足逐边余量条件的单色匹配，使剩余分量最终均可直接收尾。不能用这里否定的起点命题替代这个存在量词。

## 6　可复跑核验

将下面唯一的 Python 代码块保存为 `verify.py`，与本报告放在一起，运行 `python verify.py STRIKE_TASK_01_RESULT.md`。使用 Python 3 标准库，不依赖外部图文件、图生成程序、搜索器或网络。程序直接读上述表格，故改动边、秩、奇圈或剥离表都会进入复核。不要加 `-O` 关闭断言。

```python
import sys
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
lines = Path(sys.argv[1]).read_text(encoding="utf-8-sig").splitlines()

def table(header):
    i = lines.index(header) + 2
    while i < len(lines) and lines[i].startswith("|"):
        yield [x.strip() for x in lines[i].strip("|").split("|")]
        i += 1

def edge(a, b):
    return "".join(sorted((a, b)))

def cycle(word):
    return [edge(a, b) for a, b in zip(word, word[1:] + word[:1])]

def matching(A):
    return len(set("".join(A))) == 2 * len(A)

def cut(U):
    return sum((a in U) != (b in U) for a, b in E)

V = set("0123456789")
Q = set("1234")
rows = list(table("| 边 | 静态表 | 实际解 |"))
L = {e: set(t) for e, t, col in rows}
E = set(L)
assert len(E) == len(rows) == 15
assert all(a < b and {a, b} <= V for a, b in E)
assert all(len(T) == 3 and T <= Q for T in L.values())
assert not set.intersection(*L.values())
assert all(x in L[e] for e, t, x in rows)
for v in V:
    assert cut({v}) == 3
    assert len({x for e, t, x in rows if v in e}) == 3
assert min(cut(U) for k in range(2, 6) for U in combinations(V, k)) == 4
S = {c: {e for e in E if c in L[e]} for c in Q}
support_rows = list(table("| 色 | 支持边数 | 支持内匹配 | $3\\nu$ |"))
assert len(support_rows) == 4 and {a[0] for a in support_rows} == Q
for c, n, a, b in support_rows:
    A = set(a.split())
    assert matching(A) and A <= S[c]
    assert len(S[c]) == int(n) < int(b) == 3 * len(A)
    assert len(set("".join(S[c]))) // 2 == len(A)

PM = {frozenset(A) for A in combinations(E, 5) if matching(A)}
assert len(PM) == 8
bad = set()
for a, two in table("| 排除的匹配 | 补图的两个五圈 |"):
    M = frozenset(a.split())
    x, y = two.split(" 和 ")
    assert len(x) == len(y) == 5 and set(x + y) == V
    assert set(cycle(x) + cycle(y)) == E - M
    bad.add(M)
orders = {}
good = set()
for name, edges, w in table("| 编号 | 中秩匹配 | 正向十圈 |"):
    M = frozenset(edges.split())
    assert len(w) == 10 and set(w) == V and set(cycle(w)) == E - M
    good.add(M)
    for sign, z in [("+", w), ("-", w[::-1])]:
        r = {}
        for a, b in zip(z, z[1:] + z[:1]):
            r[a, edge(a, b)] = 0
            r[b, edge(a, b)] = 2
        for e in M:
            for v in e:
                r[v, e] = 1
        D = {e: {f for v in e for f in E if v in f and r[v, f] < r[v, e]}
             for e in E}
        assert all(len(D[e]) == 2 for e in E)
        orders[name + sign] = D
assert len(bad) == 2 and len(good) == 6 and good | bad == PM
assert len(orders) == 12
assert len({tuple(tuple(sorted(D[e])) for e in sorted(E))
            for D in orders.values()}) == 12

def reach(root, D, T):
    R = {root}
    todo = [root]
    while todo:
        for f in (D[todo.pop()] & T) - R:
            R.add(f)
            todo.append(f)
    return R

def lost(T, A):
    return {e for e in T - A if set(e) & set("".join(A))}

def safe(D, T, A):
    return all(D[e] & A for e in lost(T, A))

checked = set()
for name, *words in table("| 秩 | 1 | 2 | 3 | 4 |"):
    D = orders[name]
    rev = {e: {f for f in E if e in D[f]} for e in E}
    assert len(words) == 4
    for c, w in zip("1234", words):
        T = S[c]
        assert reach(min(T), D, T) == reach(min(T), rev, T) == T
        P = cycle(w)
        assert len(w) == len(set(w)) == 5 and set(P) <= T
        assert all(P[i] in D[P[i - 1]] for i in range(5))
        for k in (1, 2):
            for A in combinations(T, k):
                if matching(A):
                    assert not safe(D, T, set(A))
        checked.add((name, c))
assert len(checked) == 48

D = orders["B+"]
R = set(E)
stages = list(table("| 步 | 真色 | 同时染的匹配 | 实际删色的余边 |"))
assert len(stages) == 5
for j, (i, c, a, w) in enumerate(stages, 1):
    A = set(a.split())
    assert int(i) == j and A and matching(A) and A <= S[c] & R
    if j == 1:
        assert len(A) == 3
    W = lost(S[c] & R, A)
    assert W == (set() if w == "无" else set(w.split()))
    assert safe(D, S[c] & R, A)
    S[c] -= W
    R -= A
    assert all(len(D[e] & R) < sum(e in T for T in S.values()) for e in R)
assert not R
print("PASS: 8 perfect matchings, 12 ranks, 48 strong supports and 5-cycles")
print("PASS: minimum local first move 3, five legal moves, 0 edges left")
```

**核验边界。** 本轮用本机 nauty `geng` 生成候选图，用 C++ 搜索支持，再用 NetworkX 直接重建秩、汇分量和奇圈。最后用上述独立实现核对报告本身。最小阶数依据第 4 节手证。结果属于同一轮内部核验，没有独立同行审阅或 Lean 内核验收。
