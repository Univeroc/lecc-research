# 列表边染色猜想｜当前成果与新增进展

2027 年 1 月 2 日，北京时间 02:12 的历史截面 · [后续多层展开](audit/LECC_NESTED_TRIANGLES.md) · [正式进度](PROJECT_STATUS.md) · [历史总览](LECC_RESULTS.md) · [原始核验记录](AUDIT_LOG.md) · [撤回与修订](CORRECTIONS.md)

**截至本次整理，一般静态 LECC 和三列表全称命题均未证，未取得真实反例。** 这次最明确的进展是给定一部分合法着色后，若余图能普通二边染色，就能精确判定原着色能否保留并补完。仍缺普遍选出合适起始着色的办法。

[已有成果](#base-now) · [新增 Lean 结论](#chain-now) · [待核手稿](#drafts-now) · [限制与撤回](#limits-now) · [分题文件索引](#reports-now)

<a id="base-now"></a>
## 一　哪些成果已经能用

图均有限、无自环，平行边逐条计。给定普通正常 $k$ 边染色，每个色类称为一行。给每条边预先指定至少 $k$ 个可用颜色，要从各边自己的表中取色，使相邻边异色。这是[一般目标的等价表述](audit/GeneralListEdgeColoringSpec.lean)。

| 结论 | 实际能用到哪一步 | 现有证据 |
|---|---|---|
| [三正则图的六端点定理](audit/LECC_SIX_TERMINALS.md) | 已有普通三边染色。某颜色缺席的边组成匹配，删去它们后每个分量至多含六个匹配端点，就能把原三元表染完。全图端点数不限。 | B / V4，[整图 Lean 定理](audit/LECC_OMIT_SIX.lean) |
| [三张种子图的菱形链](audit/LECC_DIAMOND_TRANSFER.md#zh) | $G_8,N_{10},G_{16}$ 的每条原边独立换成任意非负长度的链，允许同时换相邻边。所得无限图族的任意静态三元表可染。 | 整体 B / V1，[局部传递](audit/LECC_DIAMOND_LOCAL.md) V4 |
| [恰两份无名完美匹配分解](../papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) | 非空 $k$ 正则图恰有两份这样的分解时，任意至少 $k$ 项的表可染。按[次数复查 §8.1](audit/LECC_SIGNED_COMMON_ROW.md)，$k\ge3$ 中只有 3、4 可能符合前提。 | 已公开的研究手稿，B / V1，整证待独立评审 |
| [四项结构归约](audit/LECC_REVIEW/03_reductions.md) | 分别消去非平凡紧奇割、绕开三列表循环四边割拼接、把空边无损集中到同岸匹配、让远距接回与逐色扩张同时成立。 | [正式四项](PROJECT_STATUS.md#research-public-a31)仍为 A / V2，输入条件不能随意叠加 |
| [局部压色与等量分组](audit/PaletteBlocks.lean)、[三列表缩星](audit/LECC_U3_DIFF_EMBED.md) | 一般图可限制每点见色数并排除等量分组。三列表另可只看任意两点至多有两个公共邻点的图。 | 前两项共用证明链，候选 A / V4。缩星 B / V4。剩余命题待证 |

[项目评级](AUDIT_LOG.md)中，A、B、C 分别指消除一般路线的关键障碍、条件定理、明确的方法限制。V1 有稿或计算记录，V2 经项目内逐步检查，V4 限通过核查的具体形式化命题。贡献与核验分开看。本文沿用原评级。

<a id="chain-now"></a>
## 二　从强制取色到冲突对

下面的五份 Lean 源码组成同一条条件证明。每一行只记录实际解决的步骤及尚需满足的前提。

| 文件与声明数 | 这一步解决的问题 | 下游仍需提供的条件 |
|---|---|---|
| [保留已有颜色并补完](audit/DIRECT_FINISH_TWO.lean) · 7 | 余图有普通二边染色，各余表至少两项时可以补完。若某边只剩一色，强制取它不会改变可延拓性。 | 要先有合法的部分着色。 |
| [强制步骤的充要判据](audit/DIRECT_NORMALIZE.lean) · 3 | 从合法起点出发，能保留原着色补完，当且仅当任何一串强制取色都不会产生空余表。无需预先给出终态。 | 余图仍须普通二边可染。失败只排除这个起点。 |
| [用 Hall 条件选首行](audit/DIRECT_HALL_FINISH.lean) · 1 | 首行是一份匹配。把会引起失败的选色模式列成禁配，为每项指定一个避色位置。若覆盖所有失败且满足 Hall 条件，可同时避开并染完整图。 | 须给出覆盖与足够的避色位置。 |
| [局部计数](audit/DIRECT_LOCAL_HALL.lean) · 2 | 若每项至少有 $m$ 个可分配位置，每个位置至多被 $m$ 项使用，$m>0$，就能推出上述 Hall 条件。 | 需证明真实输入符合计数。 |
| [从失败提取冲突对](audit/DIRECT_FIRST_PAIR.lean) · 2 | 若每条剩余边原表至少三项，强制过程产生空表时，一定能在原先已染的边中找到两条，它们的异色同时被某条邻接余边列出。 | 能覆盖坏选择，还没有保证冲突对够少。 |

**可以用一个三色例子看出缺口。** 两条首行边都影响同一条余边，三张表都为 $\{1,2,3\}$。若把首行取不同色的所有情况都禁掉，就有六个有序禁配。每条首行边至多避开两个颜色，合计只有四个位置。粗略列出的六项塞不下，但有些选择只会让余边剩下一种颜色，仍然能补完。因而还要分辨哪些冲突真正造成失败。

**另一个已形式化的进展是固定次序的取整判据。** [按项数分组](audit/LECC_THRESHOLD_SPLIT.md#robust)允许先看每条边的各组项数，在给定两岸次序和预算条件下分组，再对任意符合条件、相邻异组列表不交的实际表取色。[Chart.exact](audit/LECC_THRESHOLD_COVER.lean)在有限前缀公理下证明，一次二分有整数解，等价于每个顶点关联边次序的每个前缀都能各自找到一份有理解，使该前缀和不落在整数加二分之一上。各前缀的见证允许不同。V4 限[形式化范围](audit/LECC_THRESHOLD_ROUND.md#lean)，一般图上始终选对次序仍无保证。

<a id="drafts-now"></a>
## 三　并行稿里哪些值得优先看

以下是截至整理截点能读到的手稿主张，按原任务列出。没有把自查或标题当作项目验收，也不以这些稿件改写既有评级。

| 原问题 | 稿件主张与实际增量 | 不能省略的前提 |
|---|---|---|
| [旧 C 组饱和支撑 §2](audit/forty/transversal/REPORT.md) | 从此前的[三正则审查](round3/REVIEW.md)及[四正则补证](R4/C4.md)推广到任意正整数 $k$。方法是将支撑分成全图、缺一颗星、独立中心的星并三类，再用交错路重新分配匹配。若成立，每色可取一个最大匹配，合起来恰好划分全图。 | 图连通、$k$ 正则且普通 $k$ 边可染，无非平凡紧奇割，每边恰 $k$ 项。**每种颜色都须饱和**，即允许该色的边数等于其支撑图最大匹配大小的 $k$ 倍。无紧奇割归约未保证饱和。 |
| [二部母图展开三角形](audit/forty/online/REPORT.md) | 最高度至多三的二部多重图，任选一批三度点各展开一次三角形，允许选中相邻点甚至全部三度点。稿件给出所得整图对任意至少三项静态表的染色方法。 | 母图二部，限一层展开。[局部三角形 Lean](audit/LECC_TRIANGLE.lean)不能替代整族手证。 |
| [缺色匹配与多端点](audit/forty/cubic/REPORT.md) | 一个新充分条件允许每个分量有同样多的奇数个端点 $t\ge15$。 | 缺色匹配逐边跨分量。每个端点都要能在本分量某份普通三边染色中成为第一行唯一漏点。不能将旧六端点定理的 6 直接换成 15。 |
| [四口块围成环](audit/forty/synthesis/REPORT.md) | 两种指定块可任意排列、连接，包含旧 $G_{36}$ 的十二条接线任意给表的情形。 | 每块内表须含该块共同的三元集。未解决旧 B-G 的余式覆盖问题。 |
| [最优空位的同时分离](audit/forty/switching/REPORT.md) | 在所列高围长和间距条件下，从一份全局最优记录出发移动空位，使所有错位都分开，原有例外数可减至零。 | **位置分开了，空位总数没有减少。** 仍未得到一般归约所需的低阶上界。 |

就旧任务的实际变化，我会先看饱和支撑和三角形展开两稿。前者若通过审查，可替换原来分度数处理饱和支撑的步骤。后者给出由母图结构直接识别的整族结论。两者都写有明确的范围限制，均未在这里独立复证。

<a id="limits-now"></a>
## 四　哪些结果要降回方法限制

- **改次序的局限。** [三棱柱及其扩张族](audit/LECC_THRESHOLD_ROUND.md#allorders)中，给定四色的两对分组偏好，所有互补次序都无法满足阈值规则，实际仍能染完。例族有 $6+4t$ 个点。[扩张证明](audit/LECC_THRESHOLD_ROUND.md#expand)按手证登记。
- **三种规则可以同时失效。** [完全图合用检验](audit/forty/joint/REPORT.md)在奇数 $k\ge9$ 的 $K_{k+1}$ 上同时阻住双色压缩、逐端失色计数和同表相邻处理，按普通行公共色却能全染。该例不具备极小坏表的全部性质，C / V1。
- **两岸接回仍有前提。** [二边割单岸界](audit/LECC_DIRECT_CONFLICT.md#pole-tie)在全长表最少边坏例、普通同行两边割、所选岸为有指定非零差商证书的正则删边片且阶至少四时，给出该岸至多 $2k$ 点。三色连通岸依赖[已有分类](audit/LECC_DIRECT_CONFLICT.md#six-outside)只余六点型。[合并菱形](audit/LECC_DIRECT_CONFLICT.md#diamond-sync)继续限制外侧，未排除一般二边割或无证书的情形。
- **已经撤回的判断。** [环接判据](audit/LECC_DIRECT_CONFLICT.md#ring-covered)覆盖的图族已有更强结果，不重复计功。[余圈传播稿](audit/DIRECT_CYCLE_BINARY.md)给出六圈反例，推翻单色余表同名就足以延拓的猜想。另撤回仅凭有存活路径就能保证至少一半根色可闭合的判断。见[更正记录](CORRECTIONS.md)。

**离总目标还差什么？** 直接构造要取得一份让所有余分量同时可补的部分着色。若改走放大归约，则需对[相应图类和分母](audit/LECC_REVIEW/03_reductions.md)证明误差足够小。两条路线可分别尝试。此次整理无待跑计算，没有重编 Lean、重跑枚举或重新查新。后续验收以[正式进度](PROJECT_STATUS.md)为准。

<a id="reports-now"></a>
## 五　并行分题文件索引

索引按主题收录当时可见的 30 份文件。标题沿用原稿，含临时稿与未写完的段落。文件数不代表交付人数、已证定理数或独立验证次数。项目对照文献包含外部预印本，不能计为本项目成果。右栏可直达原文件。

| 主题 | 分题文件 |
|---|---|
| 支撑、匹配与压缩 | [任意度的饱和支撑分解与彩虹匹配](audit/forty/transversal/REPORT.md) · [从局部色支撑的压缩到不可等量分组的坏表](audit/forty/compression/REPORT.md) · [首色匹配与交叉坏块](audit/forty/firstcolour/REPORT.md) · [拟阵交能否消除奇圈](audit/forty/matroids/REPORT.md) · [固定偏好下局部合法匹配的最大覆盖定理](audit/forty/stable/REPORT.md) · [双色压缩和两行计数同时停住的无限族](audit/forty/joint/REPORT.md) |
| 三列表与具体图族 | [从在线反例到整族静态三列表定理](audit/forty/online/REPORT.md) · [缺席匹配的分量选择计数](audit/forty/cubic/REPORT.md) · [四口块环上的静态三表及反例搜索](audit/forty/synthesis/REPORT.md) · [四色三列表中两组同时改投](audit/forty/labs/REPORT.md) |
| 边界与接回 | [平行束及缩短列表](audit/forty/bundles/REPORT.md) · [带号行计数的六边匹配割与六口配对张量](audit/forty/determinants/REPORT.md) · [两端关系合成与真实反例](audit/forty/relations/REPORT.md) · [两叶端口的共同重选与分歧图圈数](audit/forty/rootports/REPORT.md) · [逐色支撑与多端口接回的仿射证书](audit/forty/supports/REPORT.md) |
| 移空、重染与普通行 | [局部单射与可逆交换　所有最优空边的同时分离](audit/forty/switching/REPORT.md) · [单空原任务续稿，压缩分叉及逐色匹配配对](audit/forty/hole/REPORT.md) · [普通行重选与成对删行的异色计数](audit/forty/rows/REPORT.md) · [局部矩的精确秩与仅指定部分出边的逐层强制](audit/forty/goelcommon/REPORT.md) |
| 计数与方法边界 | [高围长放大中，首色匹配需要多少远处的列表信息](audit/forty/girth/REPORT.md) · [多色联合覆盖熵与逐份漏边](audit/forty/entropy/REPORT.md) · [静态列表的不可解证书与任意域上的动态反驳次数](audit/forty/ideal/REPORT.md) · [任意全长表的逐星整除排除与线性阶局部检验的限制](audit/forty/parity/REPORT.md) · [逐色匹配乘积的成批提取和剩余容量](audit/forty/capacity/REPORT.md) · [匹配复形中各子集同时修正的 Hall 判据](audit/forty/topology/REPORT.md) · [对称函数与表示 · 连通交集比较和量子交换的边界](audit/forty/symmetric/REPORT.md) |
| 外部材料对照 | [外部查新及固定普通行上的分组判据](audit/forty/external/REPORT.md) · [OpenAI 公开结果与同表奇圈的共同匹配](audit/forty/oai/REPORT.md) |
| 未完整交稿 | [逐色匹配多面体的联合整数分解](audit/forty/polytope/REPORT.md) · [重复三元表的单端预染与同时分配](audit/forty/triples/REPORT.md) |

其中逐色匹配多面体稿只见开头，重复三元表稿在路径延伸步骤留下明确缺口。另外 28 份也没有按文件数量认定为已完成或已复核。本文仅对上文列出的命题做范围对照。
