# P0 高树宽与稀疏偏离｜查新记录与匹配替换的边界

2026-12-23。对应[当前进度表](../PROJECT_STATUS.md)中的 A 组 P0。没有查到一般离线列表边染色猜想已被解决的可靠依据，也没有找到直接给出本项目高树宽第一类障碍上界 $n\le C(B+1)$ 的定理。以下是当轮核对所得，不能作为新颖性声明。

在线检查　只有读完全部静态列表，才知道哪些区域同表以及哪个替换保住外部逃逸检验。  
核定向检查　下文八点例只对普通三边着色和匹配计数，不要求非二部母图的线图有核完美定向。  
DP 检查　三个颜色名沿整条边一致，路径中边的补色直接依赖这一点。一般对应扭转后失效。

## 一　普通猜想、在线版与计算的范围

- [Bonamy、Delcourt、Lang、Postle，arXiv:2007.14944](https://arxiv.org/abs/2007.14944) 把普通猜想列为 Conjecture 1。作者稿定理 5、6 的局部列表条件要求最小度数充分大，给不出三元表或根端限制。[Palomar 000050](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000050-v1.json)及其 [Kahn 定理 Lean 仓库](https://github.com/jtraverso/kahn-list-edge-colouring)也属于渐近方向，此处只查阅登记与仓库，未运行。
- [Jafari，arXiv:2608.22895](https://arxiv.org/abs/2608.22895) 定理 1.1、1.2 研究 $K_{p-1}$ 与 $K_{2p}$ 的 Alon–Tarsi 系数，限奇素数 $p$ 所定义的完全图族。[Narayanan 等，arXiv:2610.16258](https://arxiv.org/abs/2610.16258) 定理 1.1、3.4 针对 elementary graphs，未给出一般三正则线图的根端逃逸。均按所见作者稿主张记录，本轮没有独立审查。
- [Vítková 2026 论文](https://hdl.handle.net/20.500.11956/213325)的[全文 PDF 第 4 页](https://dspace.cuni.cz/bitstream/20.500.11956/213325/1/130475687.pdf#page=4)报告以 Alon–Tarsi 多项式系数导出坏表约束、用 Picat 筛查，再暴力检查余例，结论限于论文枚举的至多八点三正则图。没有复跑其代码，也没有把普通可染性当成 P0 逃逸。
- [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)和[固定提交的 Main.lean 第 74–77 行](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean#L74-L77)均可访问。定理 G8_separation 的四项结论分别是三正则、普通边色数 3、离线列表边色数 3、在线为 4。本轮阅读源码，未重编。[McDonald，arXiv:1508.01820](https://arxiv.org/abs/1508.01820) 定理 5、9 给无相应出度的 proper Galvin orientation 的具体情形，不能借此断定不存在任何其他定向。[Bernshteyn–Kostochka，arXiv:1705.04883](https://arxiv.org/abs/1705.04883) 定理 1.11 给 $d$ 正则图的边 DP 色数至少为 $d+1$，$d\ge2$。特别地，普通偶圈的二边染色不自动给出 DP 结论。

## 二　局部替换和高树宽工具能保住什么

| 一手资料 | 可以调用的内容 | 高树宽 P0 缺失的前提 |
| --- | --- | --- |
| [Fiol–Vilaltella，EJC 2015](https://doi.org/10.37236/3629)，[作者稿](https://arxiv.org/pdf/1308.0480)引理 4.1、命题 5.1、7.4 | 双色开路和对普通状态关系取子集的多极点约化。固定口数时给出代表规模的有限性。 | 狭义可约性不要求保住与真实外部相容的指定状态。固定口数的有限性也不强迫存在有界割口，或给随口数线性增长的有效常数。 |
| [Garnero、Paul、Sau、Thilikos，arXiv:1312.6585](https://arxiv.org/pdf/1312.6585)，第 5 页定义、第 12–13 页引理 3、定理 1 | 给定相应有限编码及与动态规划相容的等价关系，可替换有界树宽的区域。$t$-protrusion 同时要求边界大小至多 $t$ 和诱导树宽至多 $t-1$。 | 即使有小割，也不能由全图高树宽推出某一岸满足此树宽前提。外部逃逸关系不能自动当成该定理中已验证的编码。 |
| [Dvořák–Lidický，arXiv:1907.04066](https://arxiv.org/abs/1907.04066)，Observation 4、Theorem 5，[作者程序](https://lidicky.name/pub/4cone/) | 平面近三正则图按边界顺序和双色配对计数，给出计数向量的锥约束。 | 平面嵌入及指定边界是约束的一部分，不能把无交叉配对移用于任意同表区域。 |
| [Goedgebeur–Östergård，arXiv:2105.01363](https://arxiv.org/abs/2105.01363)，定理 1、5 | 三边可染等价于有偶二因子，并有二部三正则图上的多个边 Kempe 等价类。 | 单份普通分解的一组换色可以给候选状态见证，不能视为全部普通状态。 |
| [Edwards 等，arXiv:1407.4339](https://arxiv.org/abs/1407.4339)，Theorem 8 | 次三度多重图上，从四色调色板出发可延拓任意已预染的匹配。 | P0 的每边三元列表无需同属可用四色调色板，也没有单个匹配预染的限定。 |
| [Cavallaro 等，arXiv:2605.14902](https://arxiv.org/abs/2605.14902)，Theorem 1.2；[Thilikos–Wiederrecht，arXiv:2607.09342](https://arxiv.org/abs/2607.09342)，Theorems 1.1、1.3、1.4 | 前者分析 vital linkage 和终端的 bidimensionality。后者给 Terminal Cyclability 与 Spanning Disjoint Paths 适用无关顶点技术的结构条件。 | 能保住要求的无交路径，仍需证明能把余边同时补成三个相容的色类，并保住三度、Class-1 和根接口。两篇预印本均未给这个转换。 |
| [Eppstein–Vazirani，arXiv:1802.00084](https://arxiv.org/pdf/1802.00084#page=5)，第 2 节定义 1、引理 2 | 匹配替换网络保留内部点全被覆盖时哪些终端恰能被同一份匹配覆盖。任意固定终端数的引理 2 是有限性论证。 | 分别保住单色匹配不能保住同时使用三色的完整边界状态。下节给出两个连通的八点实例。 |

[Karabáš 等作者稿](https://arxiv.org/abs/2308.13639) Remark 7.3 引出六端口实现性问题，引用 [2013 年 6-Decomposition of snarks](https://doi.org/10.1016/j.ejc.2012.07.019) 的分类。[Ulyanov 的 2026-12-07 预印本](https://hexagonmath.org/pdf/2612.00727)定理 1.1 只声称排除 $\mathcal E_{13},\mathcal E_{14},\mathcal E_{15},\mathcal E_{16},\mathcal E_{28}$ 及其可染子集。项目九词为 $\mathcal E_{17}$，见[编号对照](PORTS_B_REFERENCES.md)。这项排除与本轮高树宽上界不是同一问题。对 Vilaltella 博士论文的 oracle 用法沿用[既有核对](PORTS_B_REFERENCES.md)，本轮 UPC 链接返回 418，没有声称重查正文。

<a id="三单色匹配签名遗漏三色耦合的八点实例"></a>
## 三　单色匹配签名遗漏三色耦合的八点实例

令两枢纽 $a,b$ 之间有三条各长三的路径 $a x_i y_i b$，$i=1,2,3$。$x_i,y_i$ 各接一个带编号的端口。比较此六口构件和交换两条 $y$ 端口标签的副本；左右划分保持不变。底图与[二部六端口稿](PORTS_B_BIPARTITE.md)使用的八点图相同。

把一个色类可能占用的端口集合 $W$ 的**匹配条件**定义为删除 $W$ 的内接点后，剩余内部图有完美匹配。两个构件都恰允许每侧各选 $k$ 个端口，$k=0,1,2$。平衡两侧是必要条件；$k=3$ 时仅余 $a,b$，二者不相邻。$k=2$ 时两枢纽各匹配本侧唯一余点。$k=1$ 时，若所删的为同编号的一对，可选另一条路径的首尾匹配给枢纽；若删 $x_i,y_j$ 且 $i\ne j$，就取 $a x_j$ 与 $y_i b$，余下完整的一条路径取中边。$k=0$ 时任取一条路径的首尾边，再取另两条的中边。这是完整带标签的单色签名，所以交换两个右端标签不改变它。由于可全局换名，另外两种颜色的单色签名也相同。

现在考虑左右各现三色一次的普通边界词。记路径 $i$ 的两口颜色为 $l_i,r_i$，两枢纽所见的首尾边色为 $a_i,b_i$。若 $l_i=r_i$，则必须 $a_i=b_i\ne l_i$；若两口异色，则必须 $a_i=r_i,\ b_i=l_i$。这些局部条件也充分，因为中边取该点尚未出现的颜色即可。因此原构件允许同编号的匹配和两个三循环。换位使两个移动位置锁定枢纽所见的两色，未移动位置只余自己的端口色，故不允许。交换两条 $y$ 口标签后，三个允许的配对全变成奇排列。特别地，同编号三对的二二二词可在原构件实现，却不能在交换标签的构件实现。

所以用匹配签名替换时，即使状态编号、内部连接性与各色的单独匹配模式全保住，也可能丢掉指定普通状态。这排除的是以**单色签名完整替代三色边界关系**的推论；它没有否定其他匹配构造，也没有给出 P0 反例。

## 四　检索记录

arXiv 对两种拼写分别做带引号的精确查询，返回 6、2 条，去引号查询报告 56、26 条。另查 cubic multipoles、matching cut signatures、rooted reducibility、protrusion replacement、treewidth、irrelevant vertex、edge-disjoint paths、Kempe switching、boundary extension，读了以上可访问的原稿、期刊记录、参考文献、作者代码页和学位论文。交叉查询 Crossref、OpenAlex、Semantic Scholar 被引 API、GitHub 和 Palomar。部分 arXiv 查询返回 400，改用直接原稿和引文追索；部分索引返回 429，GitHub 的提交索引及 SIAM 页面返回 403，但固定提交的 Lean 原文和 Garnero 等作者稿可访问。尚未得到足以把普通匹配、平面计数或无关顶点理论移用于本轮目标的应用链。
