# OpenAI 公开结果与同表奇圈的共同匹配

2027-01-02 · 本轮 oai · 接续[弦上补完 §2](../../LECC_CHORD_FINISH.md)和 [G₈ 对照 §4](../../LECC_G8_ONLINE.md#transfer)。**未查到 OpenAI 公开解决一般静态 LECC。** 找到能直接给出整图解数量的外部定理。下述三列表充分条件及构造由本轮提出，手证自查，未作首创性判断。完整染色存在性的证明不依赖外部预印本。计数下界中明确标出的部分引用 OpenAI 的结果。

## 1　来源及核验范围

- [OpenAI 官网发布说明](https://openai.com/index/sharing-ai-progress-in-mathematics/)直接指向 [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185)。2027-01-01 UTC 查询 [main 提交](https://api.github.com/repos/openai/math/commits/main) 得到 2026-12-31 合并的 `a2bbc6fd79ca59f967fa6599169d1e688ca75185`。[README](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md)说明内部模型产出、核验程度不同。README 的 386 组数字与[目录](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md)已列第 391 组不一致，按[版本历史](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md)核对。第 387–391 组为 BSD、Navier–Stokes、算术张量曲线、宇宙审查与牛顿爆炸等主题。目录和形式化索引查两拼法、edge choosability、chromatic index 均未见本题。第 157 组列表染色给团子式阶的常数倍，第 184 组对应染色需固定禁图和足够大度数，均不能直接取线图的目标表长。未逐篇搜索全部正文。
- [第 113 组原稿](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/build/sections/01-introduction.tex#L33-L42)定理 1.1 适用于有完美匹配的有限无自环多重图，平行边按身份计。实读 [§2 的奇割拼合](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/build/sections/02-polytope.tex#L39)、[§3 的协方差迹论证](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/build/sections/03-entropy.tex#L118)、[§4 的计数](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/build/sections/04-consequences.tex)、[§5 的三角形扩张](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/build/sections/10-examples.tex#L99)。三角形割边只取一条时原匹配唯一展开。作者亦回溯 Klee 图和先前匹配收缩工作。本轮用到的是控制一次穿越，以及在缩图上计数。
- [官方形式化范围](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/113.md)中要区分两条熵界。[旧入口](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/PerfectMatching/Main.lean)的 `entropy_main` 给系数 8 的另一种式子。本轮所用的是 [MatchingEntropyBounds 配置](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/MatchingEntropyBounds.json)所列的 [Refined.pointwise_entropy 证明体](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/MatchingEntropy/Pointwise.lean#L18-L24)，调用 refined_lower 和 refined_upper。[比较题面](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/MatchingEntropyBounds.lean)有 sorry。另核 [triangle_expansion_face](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/TriangleFace/Main.lean#L51) 和 [minimalFace_rank](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/MatchingEntropy/MinimalFace.lean#L157)。后者有单独源码，不能从前者的比较范围推出。未重编、未运行 Comparator、未核查全部依赖，未查得这些稿件的同行评议记录。
- 查阅本轮通查缓存，含 arXiv 两拼法、Palomar 修订 4910、GitHub、[Tanaka 代码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)及 [Goel 原文](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)。Tanaka 是在线分离。Goel 在致谢列出多种模型，包括 ChatGPT，署名与责任属作者。另检 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=OpenAI+list+edge+colouring)和[美式](https://data.palomar-registry.org/api/v1/results?q=OpenAI+list+edge+coloring)均零条。[arXiv 交叉检索](https://export.arxiv.org/api/query?search_query=all:OpenAI+AND+(all:%22list%20edge%20colouring%22+OR+all:%22list%20edge%20coloring%22+OR+all:%22chromatic%20index%22)&max_results=25)只返回 [Jing 的普通边染色稿](https://arxiv.org/abs/2308.15588v7)，其摘要称局部 AI 辅助核查。另查 [arXiv 奇圈及匹配](https://export.arxiv.org/api/query?search_query=(all:%22odd%20cycle%22+OR+all:%22triangle%20expansion%22)+AND+(all:%22list%20edge%20colouring%22+OR+all:%22list%20edge%20coloring%22+OR+all:%22perfect%20matching%22)&sortBy=submittedDate&sortOrder=descending&max_results=30)、[Palomar 匹配熵](https://data.palomar-registry.org/api/v1/results?q=matching+entropy)、[公开仓库](https://github.com/search?q=%22triangle+expansion%22+%22perfect+matching%22+in%3Areadme&type=repositories)和 [Open Math Agents 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)及其 [R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean#L94)，后者要求 H1、H2。猜测的官网路径 advancing-mathematics 和原稿根目录 main.tex 返回 404，已改用官网站点地图和原稿 build/sections。通查缓存有 DataCite 超时及 supports 路径 404，未以失败请求支持结论。

## 2　奇阶块判据

在线检查　先看所有表才决定用哪种真色，以及哪些边能进入缩图。  
核定向检查　仅取一次普通匹配并解路圈，没有要求所有诱导子图有核。  
DP 检查　匹配上统一使用同一真色，其他边只删一个同名项，偶圈可以交替。这两步不适用于任意对应。

设 $G$ 是有限无自环多重图，最大度至多三，每条边有三元表。取真色 $a$，令 $S$ 是含 $a$ 的边，顶点暂取整个 $V(G)$。把 $S$ 中各边表完全相同的奇圈称作危险圈。允许平行边，二圈为偶圈。

**定理。** 将顶点分成若干奇阶块 $B$，每块给子图 $H_B$，点集为 $B$，边选自 $S[B]$。保留一批跨块的 $S$ 边作为出口，缩块得到无自环多重图 $Q$。以下条件保证每份 $Q$ 的完美匹配都能给出一份不同的完整列表染色。

1. 每个出口端点 $v$ 所在的块都满足 $H_B-v$ 有完美匹配。单点块允许空匹配。
2. 每个危险圈 $C$ 至少能找到一个块 $B$，其中有两个不同的圈点 $u,w$ 各自在 $H_B$ 中的所有关联边都是 $C$ 的边。也可仅要求有一个这样的圈点且它不是保留出口端点。

特别地，若 $Q$ 有完美匹配则整图可染。不需要预先知道 $G$ 有普通三边染色。

**证明。** 一份缩图匹配在每个块指定唯一一个出口端点 $v$。按第一项给其他顶点配满，合成 $S$ 上一份完美匹配 $M$。第二项的两个圈点至多一个是这个 $v$，另一个必被圈边覆盖。单点变体同理。因此 $M$ 同时击中全部危险圈，允许圈与圈相交，亦允许圈跨块。

给 $M$ 用 $a$，其余边一律删 $a$，每边至少有两色。剩余图最大度二。路可贪心。圈若有三色边则留到最后，若全为二元表且有相邻异表，则从第一张中选第二张没有的色，沿另一方向贪心至第二张即可。全同二元表偶圈交替，若是奇圈，原表都为这个二元表加 $a$，与已击中矛盾。最后，从所有用 $a$ 的边中取出跨块者即读回原来的缩图匹配，故不同匹配对应不同完整染色。证毕。

**可执行的检查。** 给定块及内图，对每个出口端点做一次普通完美匹配测试。验证第二项的一种简便充分条件为跨块的 $S$ 边不与任何块内 $S$ 边同表、跨块同表子图均二部、每个 $H_B=S[B]$ 中每个同表奇圈至少有两个内度二点。最后一条可将内度二点全部删除，再每次只加回一个，逐表测试二部性。若没有二度点，直接测原内图。全图每个同表奇圈必全在块内，因为从内边切换到跨块边会更换列表。一般版第二项可非常宽松，给定圈后直接检查即可，不主张已给出搜索最优分块的多项式算法。

**与旧稿的关系。** 这里只用 [弦上补完](../../LECC_CHORD_FINISH.md) 中所有顶点都可用 $a$、不取辅助弦的情形。旧稿接受已经挑好的无危险余圈匹配。本判据选匹配前即可检查，随后任取缩图解都能展开，并保留不同解。若只要存在性，可在旧稿的辅助图上按同样的块与圈条件构造其第一种证书，再用该稿 §3 处理其他顶点。此时不同辅助匹配未必能从最终真色读回，计数不作这种推广。

## 3　直接代入 OpenAI 的熵定理

假定 $Q$ 有 $2m$ 个点，$m\ge1$，有完美匹配。给定任意 $x$ 属于其完美匹配示性向量的凸包。按 §2 选定每个出口的局部匹配和每条路圈的确定性完成方式。令 $Z_L$ 为原图完整列表染色数。将 OpenAI 定理 1.1 的最大熵匹配分布按上述单射送到原图，熵保持不变，故

$$
\log Z_L\ge H_Q(x)\ge
-\sum_e x_e\log x_e+
(2-2/m)\sum_e(1-x_e)\log(1-x_e).
$$

用自然对数，零项取零。若 $Q$ 为 $d$ 正则且每个奇点集至少有 $d$ 条割边，$d\ge2$，由 Edmonds 完美匹配多面体定理 $x_e=1/d$ 可行。也可直接给 $d$ 份互不交的完美匹配取平均。于是

$$
 Z_L\ge d^m(1-1/d)^{2(m-1)(d-1)}.
$$

当 $d=7$ 时，每个 $m$ 对应的渐近对数增长系数为 $\log 7+12\log(6/7)>0.096$。这里 $d$ 可以大于三，因为它是块的出口数。直接在三正则原图代 $d=3$ 时渐近系数为负。这个应用只需一个真色的分布。其他真色均由同一份匹配的余图完成，不假设不同真色的匹配分布可以独立拼合。

## 4　相交奇圈族与边界

任取无自环七正则多重图 $Q$，每个奇割至少七条边。每个点换成两端之间三条内部点互不相交的路径，长度分别为 2、5、5。每块 11 点，9 个内度二点。选其中七个接回原来的七条边，各用一点，余下两个点跨块任意无自环配对，例如先将块两两配对，配对块间补两边。原图简单、三正则。三条路在每块统一用表 $\{0,1,b_B\}$，其中 $b_B\in\{2,3\}$ 可任取。七个出口使用 $\{0,2,3\}$，后补边使用 $\{1,2,3\}$。取 $a=0$。

删去一个共同端点时，每条五边路留下四个内部点可配满，二边路的中点配给另一个共同端点。删去二边路中点时余下十圈。删去某条五边路的内部点时，左右两段内部点共有三个，奇数段配掉相邻的共同端点后其余内部点均可配满，二边路的中点配给另一共同端点，未动的五边路内部四点自行配满。唯一的两种块内奇圈共享二边路，每圈都有五个内度二点。跨块的含零边是匹配，表与块内不同，故 §2 成立，§3 适用。允许任意多块，例如偶数个点排圈，相邻重数交替三和四，两个点时改用七条平行边。任一奇岸至少有一个三重边界和一个四重边界，因为两种边各自的底边构成完美匹配。

[check.py](check.py) 对两个块的例子依次试删 11 个点，枚举每个删点后的所有完美匹配并检查两圈均被击中，再展开七个缩图解，直接判定所得 22 点 33 边上的七个不同染色均合表且正常。根目录运行 `python audit/forty/oai/check.py`。这个程序只查构造样例，未穷举全部列表或图。未作已有图族之外的首创性认定。

**确切局限。** [弦上补完 §5](../../LECC_CHORD_FINISH.md) 的三棱柱上，顶圈和竖边用 $012$，底圈用 $123$。零色支撑唯一完美匹配是三条竖边，必漏掉顶圈。把顶圈缩成一点就得到三叶星，没有完美匹配。按对应顺序，顶圈取 $0,1,2$，竖边取 $1,2,0$，底圈取 $3,1,2$ 却是全解。故不可指望对预选真色总能通过缩块构造。本稿还不能保证一般输入存在某个合格真色和块系，也没有证明所有三列表或一般静态 LECC。

## 5　续查第 120 组及指定度构件的精确代价

[OpenAI 第 120 组 §10 原文](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/build/sections/10-f-factors.tex)给简单图每点一个固定非负整数度数，且不超过原度数。作者声称可在近线性字长时间内找到因子，存在时成功概率至少三分之二，不存在时总返回 NO。一次 NO 不能判无解。其方法用每条边两端的关联口和局部置换网络将问题化为一次最大匹配。未独立检查运行时间证明。官方 lean/docs/120.md 返回 404，目录该项未见 Lean 链接。续查 [Palomar](https://data.palomar-registry.org/api/v1/results?q=odd+cycle+factor)、[arXiv](https://export.arxiv.org/api/query?search_query=all:%22cycle+cover%22+AND+all:%22forbidden%22&max_results=12)、[GitHub](https://api.github.com/search/repositories?q=%22restricted+cycle+cover%22)，未见直接解决此边界问题的结果。一般检索同 §1。

在线检查　先由全表定危险圈和所有出口。  
核定向检查　采用固定度因子与无向匹配。  
DP 检查　仍用 §2 的同名删色和余圈完成。

**一个可同时处理多个奇圈的充分条件。** 设所有危险圈两两点不交，在每个圈上指定三个出口顶点，要求它们沿圈的三个间隔长度皆为奇数，且圈长至少五。每点至多有一条圈外边。缩圈时只留下指定点的跨块支撑边，丢掉块内弦，其他顶点各自为单点块，保留单点之间的支撑边。在每个缩圈点附加两个辅助点，两者彼此相连且都连该缩圈点。缩圈点指定度三，其他点包括辅助点指定度一。可能的平行边逐条换成长三的路，两个新点度一，故两端选择同步。越界的度要求直接判失败。

两辅助点彼此匹配或都连中心，故原出口恰取三个或一个。取一个时删该点剩偶数个点的路，取三个时剩下的三段各有偶数个点。每种情况都能在圈内补满，并且至少用一条圈边。于是一次指定度因子同时解决全部圈，余图由 §2 完成。三角形只能取一个出口。实际程序用 §10 的关联口办法，在有界度下直接将每点的全部口与度差个辅助点完全相连，无需置换网络。两个五圈各在连续三个圈点接叶子、圈边和叶边都给 012，所有叶子迫使三出口，全取一口会失败。此例本身普通三边可染，例如按五圈顺序用 12123，各叶边取端点所缺色。

**更一般的精确覆盖数。** 在长度为奇数 $n\ge5$ 的无弦圈上，每点都有一个可选出口。称出口集可行为删掉它后余下圈点能由圈边配满且至少选一条圈边。考虑用有限多个固定度构件覆盖全部可行集合，每个构件都有原来这 $n$ 个单边出口，内部允许任意新增点和指定度，但不能产生不可行集合。则最少需要

$$
\lceil n/2\rceil
$$

个构件。

上界取圈的最小点覆盖，对每个覆盖点建一个原圈的副本，全指定度一，禁用该点出口。任一内部匹配边都接触至少一个覆盖点，选其构件即可。禁出口可用插入一个指定度零的端点实现。

下界只查恰好留下两个相邻圈点的 $n$ 种模式。用未选出口集合记模式。任一固定度构件的两个解的边差染红蓝，每个内部顶点的两色边数相同，任意逐对配红蓝，得到交替闭迹和连接差异出口的交替迹。由任一差异出口出发，翻转其迹，恰切换两个不同出口，仍保持指定度。此性质对未选出口集合也成立。

若一个构件同时接收两个不交的圈边 $A,B$ 作为未选集合，则 $A$ 中有一点 $u$ 不邻接 $B$ 中任一点，否则会出现三角形或四圈。取另一个点 $v$，从 $A$ 对应的解翻转始于 $v$ 的迹。若另一端为 $u$，未选集合变空。若另一端属于 $B$，未选集合为两个不相邻点。两种都不合法。因此一个构件只能接收两两相交的圈边，至多两条。下界得证。

对若干点不交的圈，逐圈独立地选一个构件组成一轮，每轮最多覆盖各圈各两条的笛卡尔积，故至少需各圈长度除以二的乘积轮数才能覆盖任意组合。这限制独立替换法，不代表全图算法的时间下界。对相交圈，给每圈选一个点禁出口仍是精确的分支办法。该点在所选匹配中必须用该圈边，不同圈同点要求取交集。每圈只枚举一个预定点覆盖内的点即可，正确性由所击中的圈边保证。没有得到一般多项式搜索或整图无条件解。

### 复算附件

以下为完整 Python 脚本，使用 NetworkX 3.6.1 的一般匹配实现，未实现 OpenAI 的近线性随机算法。实测奇数长度 5 至 13 的所有不交边对及上述两个五圈的缩图。§4 的另一份程序一并附后。

~~~python
from itertools import combinations
import networkx as nx

def factor(E, f):
    H=nx.Graph()
    for i,(u,v) in enumerate(E):
        H.add_edge((u,i),(v,i))
    for v,k in enumerate(f):
        ports=[(v,i) for i,e in enumerate(E) if v in e]
        if len(ports)<k:return None
        for j in range(len(ports)-k):
            for p in ports:H.add_edge(p,(v,-1-j))
    M=nx.max_weight_matching(H,maxcardinality=True)
    if len(M)*2!=len(H):return None
    F={i for ((u,i),(v,j)) in M if u!=v}
    assert all(sum(v in E[i] for i in F)==k for v,k in enumerate(f))
    return F

for n in range(5,14,2):
    pairs=[{i,(i+1)%n} for i in range(n)]
    for A,B in combinations(pairs,2):
        if A&B:continue
        assert any(all({u,v} not in pairs for v in B) for u in A)
    assert all(any(i in A for i in range(0,n,2)) for A in pairs)
# Two disjoint five-rings, with three exits apiece forced by degree-one leaves.
E=[]; f=[]
for v in range(2):
    f.extend([3,1,1,1])
    E.extend([(4*v,4*v+j) for j in [1,2,3]])
assert len(factor(E,f))==6 and factor(E,[1]*8) is None
print('odd lengths 5..13 checked; two three-exit factors verified')
~~~

~~~python
"""Finite checks for REPORT.md. Python 3, no imports outside the standard library."""
from itertools import combinations
from math import log

def matchings(vertices, edges):
    if not vertices:
        yield ()
        return
    v = min(vertices)
    for i, e in enumerate(edges):
        if v in e and set(e) <= vertices:
            for rest in matchings(vertices - set(e), edges):
                yield (i,) + rest

paths = [(0, 2, 1), (0, 3, 4, 5, 6, 1), (0, 7, 8, 9, 10, 1)]
def edges_of(p):
    return list(zip(p, p[1:]))
inner = [e for p in paths for e in edges_of(p)]
n = 11
V = set(range(n))
for v in V:
    near = list(matchings(V - {v}, inner))
    assert near
    for m in near:
        for p in paths[1:]:
            assert set(inner[i] for i in m).intersection(edges_of(paths[0]) + edges_of(p))

# Two copies, seven parallel edges after contraction. Two missing-color edges
# join the remaining ports. Every vertex has degree three.
E = inner + [(x+n,y+n) for x,y in inner] + [(x,x+n) for x in range(2,n)]
L = [(0,1,2)] * (2 * len(inner)) + [(0,1,3)] * 7 + [(1,2,3)] * 2
assert all(sum(v in e for e in E) == 3 for v in range(2*n))
adj = [[j for j,f in enumerate(E) if j != i and set(f).intersection(e)] for i,e in enumerate(E)]
def complete(f):
    if len(f) == len(E):
        return f
    opts = [(set(L[i]) - {0} - {f[j] for j in adj[i] if j in f},i)
            for i in range(len(E)) if i not in f]
    choices,i = min(opts, key=lambda x: (len(x[0]),x[1]))
    for c in sorted(choices):
        r=complete({**f,i:c})
        if r is not None:
            return r
    return None

# Use a different palette for the second block so the two non-support edges
# themselves fail the auxiliary-chord test. Seven contracted edges stay in S.
L[len(inner):2*len(inner)] = [(0,1,3)] * len(inner)
L[2*len(inner):2*len(inner)+7] = [(0,2,3)] * 7
seen=set()
for v in range(2,9):
    a=next(matchings(V-{v},inner))
    f={i:0 for i in a}
    f.update({i+len(inner):0 for i in a})
    f[2*len(inner)+v-2]=0
    y=complete(f)
    assert y is not None and len(y)==len(E)
    assert all(y[i] in L[i] and all(y[i]!=y[j] for j in adj[i]) for i in range(len(E)))
    assert {i for i in y if y[i]==0}==set(f)
    seen.add(tuple(y[i] for i in range(len(E))))
assert len(seen)==7
print('11 deletions, both odd cycles hit in each near-perfect matching.')
print('22 vertices, 33 edges, 7 distinct full list colorings verified.')
print('entropy exponent for d=7:',log(7)+12*log(6/7))
~~~

## 6　共享大块的指定度分配

接续 [firstcolour §9](../firstcolour/REPORT.md) 和[旧稿 §3](../../../A53/LECC_KELSHI_OVERLAP.md)。本次重查第 120 组 §10，实读 [Haxell–Wdowinski](https://arxiv.org/pdf/2305.10595) 定理 7、13 和推论 15，补查 [独立横截](https://export.arxiv.org/api/query?search_query=all:%22independent%20transversals%22&max_results=6&sortBy=submittedDate&sortOrder=descending)、[Palomar 彩虹匹配](https://data.palomar-registry.org/api/v1/results?q=rainbow+matching) 修订 4926、[GitHub](https://api.github.com/search/repositories?q=rainbow+matching)。一般猜想通查和来源界限同 §1。以下只使用原文定理 7 和 13 及本次自证的计数，不依赖第 120 组时间界。

在线检查　输入需要预先知道全部待命中的候选集。  
核定向检查　用指定度因子和独立横截，无需核定向。  
DP 检查　命中后给所选边同一真色，删去该真色的余表必须预先固定。

取任意有限族成员 $K$，每个给一组允许真色 $a$ 的候选实边 $P_K$，母图最大度三。可以是 firstcolour 的所有极小余表坏块，也可只取去冗余后的子族。候选允许任意重叠，无需每项只有三个候选。令 $U$ 是候选并集，$I(x)$ 为含 $x$ 的成员集。在 $U$ 上建图 $C$，两条不同实边共端即连边，唯一例外是它们都只属于同一个成员。取任意有理容量 $0\le c_x\le1$，满足对每条冲突边 $xy$ 有

$$
\sum_{z\in N_C[x]\cup N_C[y]} c_z\le1.
$$

**定理。** 若能沿归属把每个候选容量分给相关成员，使全族相对于每成员一单位的总缺口严格小于一单位，则有一份真实匹配同时击中该族。这里缺口按各项不足一单位的部分求和，超额不抵扣其他项。容量可与分配一起做线性规划。

**证明。** 先证明对任意 $W\subseteq U$，独立复形连通度加二满足 $\eta(C[W])\ge\sum_{x\in W}c_x$。对任意删边子图同样成立，因闭邻域只会缩小。空点集和有孤点时成立。否则任选一边，Meshulam 不等式的删边分支不损失容量，爆破分支总损失至多一而连通度界补一。按点边总数归纳即得。

每条候选为其各归属分别做一个副本，各副本之间不连边，不同实边若在 $C$ 相邻则两组副本全部相连。按成员分块。取任意非空子族 $J$ 的整块诱导图，每条保留下来的实边只留一个副本不改变独立复形同伦型。事实上把同实边所有副本映到该代表，得到单纯收缩映射，复合包含与恒等映射在每个单形上的两像之并仍是单形，因此线性同伦成立。故对这组块，$\eta$ 至少为其候选并集的总容量，严格大于 $|J|-1$。由整数性和定理 7 得独立横截。相同实边若被多项选中只保留一次。不同实边若共端而被省去冲突，则两者仅能来自同一块，横截不会同时选中。故所得确为一份匹配。证毕。

**直接的整数判据。** 对相邻实边 $uv,vw$，闭邻域并至多含三点 $u,v,w$ 的关联边，至多 $3+3+3-2=7$ 条。平行情形只会更少。因此 $c_x=1/7$ 永远可取。由容量 Hall 条件，只需对所有非空子族 $J$ 有

$$
\left|\bigcup_{K\in J}P_K\right|\ge 7|J|-6.
$$

可用一次指定度因子测试。增添六个可派给任意成员的虚候选，成员各指定度七，所有实虚候选指定度一，候选连到它可服务的成员和一个接收多余项的点，该点度为实虚候选总数减七倍成员数。负数时直接失败。等价性由给每成员做七个副本后用 Hall 定理得出，同一成员只取部分副本不会增大邻域需求。删去虚项后缺口至多 $6/7$。因子仅负责验证容量，最终匹配存在性还用了独立横截，未给出近线性构造整个横截的算法。

**更小的局部代价。** 对任意非孤立点 $z$ 取 $c_z$ 为包含它的所有上述闭邻域并大小最大值的倒数，孤点取一。每个闭邻域并内每项至多为该并大小的倒数，故可行。特别在全私有的极小余表坏块区域，每条候选在其成员内部有至少两个邻边，故跨成员冲突度至多二，整分量若全私有即可按四计费。更进一步，若分量最大度二且无长度模三余一的圈，按 firstcolour §4 的路圈估计，任意诱导子图都能直接按三计费。这类分量与其余分量可相加，因为独立复形不交图的连通度参数超可加。允许共享的区域也可用此三等分规则，无须把出现次数重复收费。

**无私有候选的应用。** 若每个成员至少有十四条候选，每个候选至多属于两项，则双计数满足上述七等分判据。不限总项数、任两项可共享多条、允许相邻共享候选交叉。一般地每条候选至多属于 $r$ 项时，用 $7r$ 即可。全族满足条件时，击中后余图不含极小坏块，从而得到完整列表解。三项各含十四条、共用二十一条且每条恰属两项的抽象分配已测试，不声称它们是实际极小余表坏块。

**边界。** 第一阶段的分配条件仍可能远强于实际命中要求。一个真正的抽象障碍是四个两两不接触的母图三边星，每星每边都归属三项，六项按 $K_4$ 的六条边编号，各项取对应两颗星的全部实边。此时每星三条边的容量之和至多一，总容量至多四，六个请求不能按容量支付，但每星任选一条便同时命中全部。这些集合无包含，未证明可由极小坏块实现。故尚缺一般共享大块密度或低容量时的另一命中定理。

### §6 复算

下方独立代码也包含 §5 小样本。测试在不用虚项时的二十一条分配和删一条后的强条件失败，不把后二十条宣称为带六个虚项的判据失败。另测六个虚项时总缺六通过、缺七失败。

~~~python
from itertools import combinations
import networkx as nx

def factor(E, f):
    H=nx.Graph()
    for i,(u,v) in enumerate(E):
        H.add_edge((u,i),(v,i))
    for v,k in enumerate(f):
        ports=[(v,i) for i,e in enumerate(E) if v in e]
        if len(ports)<k:return None
        for j in range(len(ports)-k):
            for p in ports:H.add_edge(p,(v,-1-j))
    M=nx.max_weight_matching(H,maxcardinality=True)
    if len(M)*2!=len(H):return None
    F={i for ((u,i),(v,j)) in M if u!=v}
    assert all(sum(v in E[i] for i in F)==k for v,k in enumerate(f))
    return F

for n in range(5,14,2):
    pairs=[{i,(i+1)%n} for i in range(n)]
    for A,B in combinations(pairs,2):
        if A&B:continue
        assert any(all({u,v} not in pairs for v in B) for u in A)
    assert all(any(i in A for i in range(0,n,2)) for A in pairs)
# Two disjoint five-rings, with three exits apiece forced by degree-one leaves.
E=[]; f=[]
for v in range(2):
    f.extend([3,1,1,1])
    E.extend([(4*v,4*v+j) for j in [1,2,3]])
assert len(factor(E,f))==6 and factor(E,[1]*8) is None
print('odd lengths 5..13 checked; two three-exit factors verified')
# Seven tickets per member, one ticket per distinct candidate, unused tickets go to spare.
def allocate(blocks,D):
    U=sorted(set.union(*blocks))
    if len(U)<D*len(blocks):return None
    offset=len(blocks)+1
    E=[(i,offset+j) for j,x in enumerate(U)
       for i,B in enumerate(blocks+[set(U)]) if x in B]
    f=[D]*len(blocks)+[len(U)-D*len(blocks)]+[1]*len(U)
    F=factor(E,f)
    return None if F is None else [(i,U[j-offset]) for k,(i,j) in enumerate(E) if k in F and i<len(blocks)]
# Three cyclically overlapping sets with no private candidate.
blocks=[{x for x in range(21) if x%3!=i} for i in range(3)]
allocation=allocate(blocks,7)
assert len(allocation)==21 and len(set(x for i,x in allocation))==21
assert allocate([b-{20} for b in blocks],7) is None
print('21 shared tickets assigned; one-ticket deficit rejected')

for count in (15,14):
    trial=[{x for x in range(count) if x%3!=i}|set(range(21,27)) for i in range(3)]
    assert (allocate(trial,7) is not None)==(count==15)
print('six dummy tickets: deficit 6 accepted, deficit 7 rejected')
~~~
