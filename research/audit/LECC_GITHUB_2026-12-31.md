# GitHub 上的列表边染色进展核查

2026 年 12 月 31 日，北京时间。目标为有限无自环多重图的静态列表边染色猜想。检索到新的特殊情形和直接研究两端口的稿件，未找到可核实的一般证明或反例。对项目最有用的两项分别是 Goel 的两端口反例判据和三列表重复次数下界。

## 1　先看与定理 4 完全对得上的假设

Dave Goel 的第三份相关稿件题名以彩虹完美匹配开头。它在 [TeX 第 111–127 行](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127) 明确定义了两个不共端点的叶边，要求存在一份普通正常 $k$ 边染色让它们同色。各边有固定 $k$ 元表。两端表为 $A,B$，全图真实可延伸的端色对组成 $R\subseteq A\times B$。

| 论文中的主张 | 必须保留的前提 | 与项目的关系 |
|---|---|---|
| 若 $k\ge3$ 且 $\lvert R\rvert\le k+1$，则 $A=B$ 且 $R$ 含全部对角对 | **先假设固定 $k$ 的一般 LECC 成立** | 逆否方向给出反例构造，允许比纯置换多一个端色对 |
| 若 $r\ge5$ 且 $r>k/2$ 个输入分别只有唯一输出，其映射必须为该输入集的置换。非恒等时须为偶置换，$r$ 为偶数且 $2r-k\in\{1,2\}$ | 同一 LECC 假设 | 给出部分强制输入的检查法，不能套给 $k=3$ |

**逻辑方向。** [项目定理 4](LECC_PROOF_BLUEPRINT_2026-12-30.md#d4)要在不使用一般 LECC 的条件下，从端色关系含指定循环推出还存在循环以外的一对。若恰好只有指定循环，论文能将其转成 LECC 反例。我们已处在假设 LECC 失败的论证里，再得到一个坏图并不产生矛盾。论文没有给出所需的额外端色对。

**可以直接核查的例子。** 见[原稿串接与双中心检验](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L480-L496)和[稀疏关系证明末段](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L547-L559)。

在线检查　先取得整套静态表，才可复制一份并统一换名。  
核定向检查　只拼接两份普通同色见证，不要求核完美定向。  
DP 检查　拼成一条实边时两边读到同一真色，扭转对应不保证这一点。

设三色两端表均为 $\{1,2,3\}$。如果有人能给出满足全部前提的真实块，且证明 **全部** 可行端色对都包含于
$$
S=\{(1,2),(2,3),(3,1),(1,1)\},
$$
则把第二份块的颜色 1 和 2 在所有列表中交换。它允许的端色对仅可能属于
$$
S'=\{(2,1),(1,3),(3,2),(2,2)\}.
$$
两集合不交。剪掉两份的输入叶，把输入基点连成一条边，输出同样处理，两条新边均给表 $123$。两份普通见证可调到两口统一用同一行，故新图普通三边可染。任何列表解切开后却要求同一对属于 $S\cap S'$，矛盾。此处关键在于证明没有任何其他端色对。只展示四份解、或只给抽象矩阵，均不满足这一要求。本轮没有找到这样的真实块。

## 2　两份能直接筛查图与列表的 Goel 稿

**局部列表。** [不同邻表定理](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/7f37a7ea75124e4af260612d1f586b5fe45aa072/paper/list_edge_colouring_local_restrictions_v1.tex#L123-L131)覆盖普通三边可染多重图，也单列无桥三正则多重图。要求每对相邻边的三元表不同。与我们[旧稿 §4](../A53/LECC_START_MAP_DESCENT.md)有重合。

更值得核对的是[重复次数下界](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/7f37a7ea75124e4af260612d1f586b5fe45aa072/paper/list_edge_colouring_local_restrictions_v1.tex#L3111-L3130)与[围长条件](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/7f37a7ea75124e4af260612d1f586b5fe45aa072/paper/list_edge_colouring_local_restrictions_v1.tex#L3222-L3234)。在普通三边可染的坏实例中，记 $T$ 为三张关联表相同的三度点数，$R_2$ 为恰两张相同的三度点数。作者主张 $3T+R_2\ge9$，围长 $g\ge7$ 时至少为 10，另有 $3T+R_2\ge 3g/2-3$。这里 $R_2$ 与上节的端色关系无关。它可以筛掉重复太少的候选，不能保证重复聚成可缩区域。

**颜色支撑。** 对每种真色 $c$，把列有它的边及其端点组成图 $H_c$。[主定理](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L115-L122)主张，若图普通 $k$ 边可染、列表至少 $k$ 项，且每个 $H_c$ 的每个分量均为二部图或单圈图，就有列表解。[次三度另一定理](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L3638-L3655)只要求每条边能各自找到一个列色，使该边在此色支撑中所属的整个分量最大度不超过二。只看两个端点不足以判断。

该文另有[高围长归约](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L7987-L8058)，允许异表点相距很远，且每色支撑为诱导子图，增加色名还可使其连通。此构造增加边数，不能把这些条件叠加到原先按边数最小的坏例上。单色支撑图也不同于我们按两端色号能否拆分而得到的边集。

以上三份均按作者预印本记录。复查默认分支时两份出现新提交，核对后 TeX 文件的 Git 对象没有变化。三仓库的 lean 目录均仅有 README。检查了相关命题和部分推理，未逐行验证三篇完整证明。

## 3　实际写到 Lean 的结果

| 项目与一手材料 | 已查看的内容 | 结论边界 |
|---|---|---|
| Sebastian Sonntag，12 月 30 日，[图定义](https://github.com/sebthedoc/list-edge-coloring-gp/blob/30ae31e7d2b97636fa4d7a55631923c65dc21a71/ListEdge.lean#L1542-L1545)及[推论 2](https://github.com/sebthedoc/list-edge-coloring-gp/blob/30ae31e7d2b97636fa4d7a55631923c65dc21a71/ListEdge.lean#L3009-L3022) | 每个奇素数 $p$ 对应两条 $p$ 圈，跨层加入 $K_{p,p}$ 去一个完美匹配。源码结论包括边色数、列表边色数、在线数均为 $p+1$ | 文件含完整证明正文及公理打印命令。仓库说明提到的 BUILD.log 未见于该快照。本轮未编译。族内证明同时给在线结论，不能覆盖 $G_8$ |
| [Goldbach 协作平台](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring) | 该目录顶层有 106 个 Lean 文件。抽读 15 个。12 月 30 日的[双层图归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring/TwoLayerCyclePrismPfaffianFamily.lean)和[同余式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring/CirculantPartialOrthomorphismCongruence.lean)对应上面同一族 | [离线总连接定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272)仍需排除 Rigid 和 Loose 两类核心。[三乘五延拓](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring/TwoEdgeExtensionAcrossThreeByFive.lean#L943-L970)用六元表、最大度五及 $K_{3,5}$，不能直接验证项目的 $K_{2,3}$ 三元表缩星 |
| Open Math Agents，[12 月 26 日合并](https://github.com/lefttosolve2/open-math-agents/pull/371593) | [源码末段](https://github.com/lefttosolve2/open-math-agents/blob/66958505011a7da3afaf50728300930d438897cf/reductions/wpc-list-edge-colouring-conjecture.R3.H2.R1.lean#L1292-L1318)中的 resolves_root 仍为 H1 与 H2 推出根命题。两支分别处理总调色板大小 $k+1$ 和至少 $k+2$ 的受限障碍 | 同文件无条件结论 at_most_eight 按边数计，允许平行边。不能把题面占位符或分支的 proof 标题当作总证明 |
| [Google DeepMind formal-conjectures 第 10275 号 PR](https://github.com/google-deepmind/formal-conjectures/pull/10275/files) | 对照变更文件，目标为形式化题面和相关定义 | 核查时仍为开放 PR，一般命题证明位置保留 sorry |

## 4　可以借鉴的其他仓库与常见误读

* [Clear1nsight 的强连通分量检验](https://github.com/1337isnot1337/solved-conjectures/blob/2a3adefb1a27cd5d31e71eb5374a55f0fcd380d5/research/list-edge-coloring/ENTRY-COMPONENTS.md)在 [PR 2813](https://github.com/1337isnot1337/solved-conjectures/pull/2813) 合入 research 分支。按原文的出度预算给相邻边定比较方向，以“边、列表色”为状态。对弧 $e\to f$ 和两个不同公共色 $c,d$ 加转移 $(e,c)\to(f,d)$。如果没有一条弧的两端和两种公共色构成的四个状态落在同一个强连通分量中，就能列表染色。证明用出度预算下的极小坏子表，不能直接继承原图的所有最小性。它检验实际列表，有别于只按图形统计圈数。没有给出任意实例都存在合格排序的证明。
* [Qingyong Liu 的二进赋值稿](https://github.com/thriller1982/square-valuation-conjecture/blob/e6ec98af3d9e83de4257179d639353438fd2c90e/README.md)把有序带符号一因子分解计数的二进赋值预测为 $(n-1)^2$，图为 $K_{2n}$。仓库给出到 14 阶的数据。一般式明确列作猜想，未据此解决 $K_{50}$。
* [Graph-Theory-LLM-Proofs 的平行增重稿](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/edge_list_coloring_conjecture/output.md)自评为部分结果，固定底图后研究把每条边复制 $t$ 次的图。即使接受文中的有界间隔结论，也无法指定 $t=1$。
* [Atlas PR 60407](https://github.com/facebookresearch/atlas-lean/pull/60407)整理二部图加平行边束及 Galvin 方法限制。[在线反例](https://github.com/truth-mines/online-list-edge-colouring-counterexample)与[列表全染色反例](https://arxiv.org/abs/2609.38417)各自针对另一条命题。

## 5　复查范围

使用 GitHub 公开仓库与 README 搜索、代码搜索、提交搜索、Issue 和 PR 搜索。关键词覆盖 list edge colouring、list edge coloring、edge list coloring、list chromatic index、edge choosability、two-port、forced rows、K₂,₃、K₅₀ 和相关 Lean 标识。补查 arXiv 与 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)检索，读到修订 4680。GitHub 代码索引未直接命中已实际读到的两端口原文，部分提交检索返回不完整标记。大仓库整树请求超时的部分改查目标目录、文件和合并记录。本报告不主张覆盖私库、全部分支、未索引提交或所有新预印本。未重新构建外部 Lean 工程。
