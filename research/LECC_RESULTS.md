# 列表边染色猜想｜阶段成果总览

[整图特例](#positive) · [四项归约](#reductions) · [形式化](#lean) · [方法边界](#limits) · [公开版本与六份附录](#archive)

陈冯鹏宇（Univeroc）与 AI 协作研究 · 2026 年 12 月至 2027 年 1 月 2 日

**我们已经得到若干能染完整张图的特例，四项经项目内部核查的结构归约，以及一批通过 Lean 检查的定理。一般静态 LECC 和三列表全称命题仍未证，项目也没有给出真实反例。**

目标是给每条边一张预先确定的颜色表，每条边从自己的表里选一种颜色，让有公共端点的边异色。若原图能用 $k$ 色正常边染色，每张表至少有 $k$ 个颜色是否总够？图有限、无自环，允许平行边并逐条计数。下文称普通染色中同色的边为一行。见[目标与量词](audit/GeneralListEdgeColoringSpec.lean)及[Lean 规格](audit/GeneralListEdgeColoringSpec.lean)。

**读表方法**　 [项目评级](AUDIT_LOG.md)分开记录贡献和核验。A 表示消除一般路线的一项关键障碍，B 表示有推广价值的条件定理。V1 有证明稿或计算记录，V2 经过项目内逐步审查，V4 仅覆盖核过规格的形式化命题。“候选”保留原意。公开版本、内部审查、外部同行评议分别记录。

<a id="positive"></a>
## 一　哪些情况下已经能染完整张图

| 成果 | 准确范围 | 证据与限制 |
|---|---|---|
| [缺色匹配的六端点定理](audit/LECC_SIX_TERMINALS.md) | 普通三边可染的三正则图，每边给三元表。若有一种颜色，所有缺它的边组成匹配，删去该匹配后每个分量至多含该匹配的六个端点，则原表可染。 | **B / V4**。[Lean 总定理](audit/LECC_OMIT_SIX.lean)给出整图结论。缺色边总数不限，六个端点按分量分别计。 |
| [三张种子图上的任意菱形链](audit/LECC_DIAMOND_TRANSFER.md#zh) | 在指定的 $G_8,N_{10},G_{16}$ 上，每条原边独立换成任意长度的菱形链，长度可为零。可同时换相邻边或全部原边。所得图对任意静态三元表可染。 | **B / V1**，整族靠[种子证书](audit/LECC_DIAMOND_SEEDS.md)和归纳。[局部传递](audit/LECC_DIAMOND_LOCAL.md)为 V4。图阶无上限，母图仍限这三张。 |
| [恰两份完美匹配分解](../papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) | 非空 $k$ 正则多重图，$k\ge3$。恰好有两种把边分成完美匹配的方式，忽略各行的命名，允许两份分解共享行。则任意至少 $k$ 项的表可染。 | **B / V1**。[英文短稿](../papers/two-factorizations/LECC_TWO_FACTORIZATIONS.tex)待独立评审。[后续计数 §8.1](audit/LECC_SIGNED_COMMON_ROW.md)指出，$k\ge5$ 时前提不可能成立，适用次数只可能是 3、4。 |
| [删一点后二部的短表](audit/NEARLY_BIPARTITE.md) | 普通 $k$ 边可染，删 $v$ 后二部。$v$ 的关联边表长至少 $d(v)$，其余至少 $k$。若 $d(v)\le7$，或存在二分使 $v$ 到其中一岸至多三条边，则可染。 | **候选 B / V1**。[恰三条的续稿](audit/NEARLY_BIPARTITE_THREE.md)用计算机辅助证明，允许平行边。两岸各四条的情形尚未普遍覆盖。 |

选用特例时，先看手里有什么信息。六端点定理用到具体的列表。菱形链和两份分解定理只需核对图的结构，随后允许任意符合长度要求的列表。删一点后二部的结论还允许指定点附近的表短于 $k$。

<a id="reductions"></a>
## 二　四项归约各自省去了哪一步

以下沿用[正式收录的四项 A / V2](PROJECT_STATUS.md#research-public-a31)。四项均为手证，应用时需分别核对输入。

| 原来的困难 | 已能做到 | 尚缺 |
|---|---|---|
| [任意度数下的紧奇割](A53/LECC_TIGHT_CUT_REDUCTION.md) | 可只证连通、普通 $k$ 边可染的 $k$ 正则图，要求每个非平凡奇岸割都大于 $k$。新图的解能读回原图。 | 这类图上的一般静态列表解。旧 A 组逐割拼接可以绕开。 |
| [三列表下的循环四边割](A53/LECC_KELSHI_PACKING.md) | 若有坏例，可同时要求简单三正则、大围长、循环五边连通、每点至多见四色，且关联表不全相同的点彼此任意远。 | 排除这类坏例。每点四色允许全图使用很多种颜色。 |
| [二部本体内部也可能留空](A53/LECC_RESERVE_F_LAST.md) | 在指定稀疏序列上换掉全部接线，可先染满二部本体，把最少空边数原样转成同岸匹配的最少错对数。 | 能从一份解走到另一份解，仍不能保证错对数下降。 |
| [远距离接回时还要保持扩张](audit/LECC_DISTANT_JUNCTIONS_expansion.md) | 固定距离后，任删同岸匹配的子集，整图和每种颜色的支撑图仍保持统一正扩张。可[接好指定位置以外的边并读回原图](audit/LECC_DISTANT_JUNCTIONS_ports.md)。 | 同一份解中，剩下的原边两端读到的颜色还要一致，或证明错配足够少。 |

**为什么分母重要？** 设 $d$ 是最少空边数，$N$ 是点数。在第 3 项所用序列里，删去 $f$ 条同岸边就得到二部图，且 $f=o(N)$。由 Galvin 定理已有 $d\le f$。即使把这 $f$ 条边全空着，也能做到 $d=o(N)$。真正够用的是在每条合格序列上得到 $d=o(f)$。第 2 项改用异表点数，第 4 项才可用总点数。三种估计都还缺证明，准确量词见[附录 03](audit/LECC_REVIEW/03_reductions.md)。

<a id="lean"></a>
## 三　Lean 通过的结论怎样使用

- **一般目标的等价归约。** [局部压色](audit/LocalStar.lean)和[等量分组](audit/PaletteBlocks.lean)共用一条证明链，均为候选 A / V4。只需处理 $k\ge3$、每点至多见 $\lfloor k^2/2\rfloor$ 色，且不存在一个色集让每张表都恰有相同的 $a$ 项落入其中的输入，其中 $0<a<k$。剩下的命题仍待证。
- **三列表的严格缩图。** [原图提取与归纳](audit/LECC_U3_DIFF_EMBED.md)为 B / V4。两点有三个不同公共邻点时，可取出 $K_{2,3}$，六张内表全都允许不同。因而只须处理任意两点至多有两个公共邻点的图。
- **局部收尾。** [混合路径与圈](audit/DIRECT_MIXED_FINISH.lean)和[分组选色](audit/DIRECT_GROUP_LAYER.lean)已核对给定前提下的构造。若允许每条边单独成组并任意缩表，任何已知完整解都能反过来提供合格子表。只把目标改写成“存在合格分组”仍有原问题的难度。

手证另有[指定空边跨表归约](A53/LECC_CROSSING_TRANSFER.md)，候选 A / V1。可先选坏图和起点，再从该边的任一删边解出发，在至多 $8(4k+1)$ 步内把空位移到另一张表。移动后仍有一条空边。它与上述两项候选 A 的核验范围分见[既有记录](PROJECT_STATUS.md#research-public-candidates31)。

<a id="limits"></a>
## 四　哪些推论还不能用

| 容易误读的进展 | 已知边界 |
|---|---|
| 每个请求分别能满足 | 两条相邻边的表为 $\{1,2\}$、$\{2,3\}$。第一条避 1 和第二条避 3 分别可行，同时要求就会迫使两条都取 2。[偶路稿](audit/LECC_ROOT_EVEN_PATH.md#path)限制了失败色对数。一般图仍要找同一份外图解。 |
| 已染对的边可以全部保留 | [可染的 $96t$ 点三正则图族](audit/LECC_DIRECT_CELL_SWAP.md)中，从给定四色全集内任何普通三边染色出发，最终都至少要改变 $t$ 条原本符合列表的边。这个例子限制修补规则，图本身有解。 |
| 带符号计数一旦为零，便没有办法 | [双标记交换](audit/LECC_SIGNED_EXCHANGE.md)处理了两份分解异号抵消的情形。但[高阶构造](audit/LECC_SIGNED_ORDER_BOUND.md)说明，首次非零的同行计数所需标记数可以任意大。[特征零传播](audit/LECC_SIGNED_RESOLVENT.md#result)还需要合适的起点及可删整行。 |
| 已经穷尽了极小反例 | [全长表档案](audit/LECC_FULL_DOSSIER.md#transfer)给出三类情形。满度且所有边的邻边数严格大于 $k$ 这一类，丢掉最少边条件后仍与一般问题等价。另一路根边安排的[第⑤步](CORRECTIONS.md#scope45)仍须处理部分尝试受阻的情形。 |

在线问题另有 [Tanaka 的 $G_8$ 反例及项目复算](audit/LECC_G8_ONLINE.md)。静态问题预先知道所有列表，允许重选整份解。该例也限制了会自动推出在线结论的通用核定向办法。这里的构造使用跨边一致的颜色名称，不能直接搬到任意对应染色（DP 染色）。

<a id="archive"></a>
## 五　公开版本与原始材料

| 既有公开记录 | 内容 |
|---|---|
| [cubic16-edge-choosability · 5692418](https://github.com/Univeroc/cubic16-edge-choosability/tree/56924184feb2a6cebacc40bbaa913dfa7acf4627) | Galié 例 7.10 的 16 点单图证书和验证器。 |
| [v0.1.0](https://github.com/Univeroc/lecc-research/tree/v0.1.0) · [v0.2.0](https://github.com/Univeroc/lecc-research/tree/v0.2.0/reductions) · [v0.3.0](https://github.com/Univeroc/lecc-research/tree/v0.3.0/candidates) | 局部障碍与证明稿、四项归约、三项候选归约，依次收录。 |
| [v0.4.1](https://github.com/Univeroc/lecc-research/tree/v0.4.1/special-cases) · [v0.5.0 中文总页](https://github.com/Univeroc/lecc-research/blob/v0.5.0/README.zh-CN.md) | 六端点、菱形链及局部形式化。v0.5.0 加入两份分解的英文短稿。 |

**归属与核验**　 据[放大稿署名说明](A53/LECC_KELSHI_PACKING.md)，陈冯鹏宇提出比较不同极大匹配的漏项，放大推导、构件与代码由 AI 辅助完成。[六端点稿](audit/LECC_SIX_TERMINALS.md)单列总目标提出者及推导、形式化分工。[外部对照](audit/LECC_A_OVERLAP_2026-12-31.md)记录了与 Galié、Goel、Goldbach 等材料的重合。本文按项目记录整理，未作首创性认定。

**历史范围**　本页保留阶段性整理的六个专题。后续修订见[范围与进展](PROJECT_STATUS.md)、[证据说明](AUDIT_LOG.md)和[纠错记录](CORRECTIONS.md)。

| 分题附录 | 适合回查的问题 |
|---|---|
| [01　有限证书与菱形链](audit/LECC_REVIEW/01_finite.md) | 16 点实例查了哪些输入，如何扩展到无限图族？ |
| [02　三列表与三正则结构](audit/LECC_REVIEW/02_cubic.md) | 六端点、余圈、P0 和原 A、B、C 分支分别能用到哪里？ |
| [03　一般归约与计数](audit/LECC_REVIEW/03_reductions.md) | 哪些假设可以同时要求，怎样的误差界足够？ |
| [04　极小反例与两端口](audit/LECC_REVIEW/04_minimal.md) | 为什么不能叠加不同的极小性，哪些相容性仍未解决？ |
| [05　Lean 验收范围](audit/LECC_REVIEW/05_lean.md) | 哪些定理直接得到整图解，哪些只证明等价或局部结论？ |
| [06　直接构造与割拼接](audit/LECC_REVIEW/06_direct.md) | 预染、余圈、共同端色和代数证书分别卡在哪里？ |
