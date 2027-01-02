# 结论与适用范围 · 2027 年 1 月 2 日

[档案导读](README.md) · [分题目录](INDEX.md) · [证据范围](AUDIT_LOG.md) · [纠错与撤回](CORRECTIONS.md)

这是公开版依据原项目进度整理的数学结论索引。历史稿里“已证”指该稿在其假设下给出了论证，所经核验另列。一般问题与三列表的全称命题都没有在本项目得到证明或反例。

<a id="nested-triangles-jan02"></a>
## 任意层三角形展开

[新稿](audit/LECC_NESTED_TRIANGLES.md)把[一层展开](audit/forty/online/REPORT.md)和[二口传递](audit/LECC_PORT_TRANSFER.md)接起来。允许任何有限深度，不要求逐层另外检查某种输出。每层同时保留三个口的颜色组合。只有最顶层才使用二部图的稳定匹配。[有限部分的复算范围](AUDIT_LOG.md#nested-triangles-jan02)为作者一侧的程序自查。尚未独立审稿。

<a id="wrapup-jan02"></a>
## 哪些假设仍在

| 研究对象 | 目前能推出 | 仍需保留 |
|---|---|---|
| [六端点](audit/LECC_SIX_TERMINALS.md) | 三列表整图解 | 普通三边可染的三正则图，缺色边成匹配，每分量至多六个端点。 |
| [缺色匹配同岸接回](audit/LECC_OMISSION_SWITCH.md) | 在另一组条件下去掉上述数量上限 | 删除匹配后分量二部，各分量的匹配端点位于同一岸。 |
| [阈值分组](audit/LECC_THRESHOLD_CUTS.md#mixed) | 可允许两组中出现三角形 | 每表跨两组为二加一，每个三度点看见两种多数偏好。 |
| [空边首次回返](audit/LECC_HOLE_FIRST_RETURN.md) | 限制可达状态和所需的普通移动 | 每点见色数上界及相应移动前提。 |
| [固定空边的联合试探](audit/LECC_ROOT_TRIALS.md) | 排除某些逐对可行却不能联合的阻挡 | 没有证明普遍存在同一个容量缺口。 |
| [同行矩阵](audit/LECC_SIGNED_FIBRES.md)、[二维核传播](audit/LECC_SIGNED_RESOLVENT.md)、[零行割](audit/LECC_SIGNED_ZERO_CUT.md) | 放宽条件判据，约束可能的反例 | 仍有限秩、可用起点或割结构等各自前提。 |
| [给定预染的延拓](audit/DIRECT_NORMALIZE.lean) | 余图普通二边可染时可检验能否保留该预染 | 不保证每个实例都能找到合适预染。 |

<a id="research-public-a31"></a>
## 四项结构归约

[无非平凡紧奇割](../reductions/LECC_TIGHT_CUT_REDUCTION.md) · [大围长与坏块](../reductions/LECC_KELSHI_PACKING.md) · [空边集中](../reductions/LECC_RESERVE_F_LAST.md) · [远距接回与逐色扩张](audit/LECC_REVIEW/03_reductions.md)

这些是对一般证明任务的化简。若几个结论分别断言存在一列反例，不能据此断言存在同一列反例同时具有全部性质。

<a id="research-public-candidates31"></a>
## 结构限制与形式化

[局部压色](audit/LocalStar.lean)和[等量分组](audit/PaletteBlocks.lean)给出候选归约中的同一条形式化证明链。[三列表缩星](audit/LECC_U3_DIFF_EMBED.md)另有限制公共邻点的结论。限制后剩余的全称命题仍待证明。详见[已发布工程](../candidates/README.md)及[声明范围](audit/LECC_REVIEW/05_lean.md)。

## 归档时的后续稿

下列材料按手稿原状保留，未在此次发布中重新评审。条件和程序覆盖以原文为准。

- [普通行代表匹配的缺额](audit/active177/LEANBRIDGE.md)与[配套源码](audit/ACTIVE177_ROWS.lean)讨论代表匹配至多漏两行的情形。
- [多一色时的候选集](audit/active177/PALETTES.md)和[三候选同时击中](audit/active177/TRANSVERSAL.md)延续[首色匹配](audit/forty/firstcolour/MIXED.md)。
- [最小二部删边集](audit/active177/BIPARTITECORE.md)研究预染部分普通行，[临界秩](audit/active177/SWITCHRANK.md)研究交集结构和可删整行。

每个局部条件各自有解，不保证能够在同一份着色中同时满足这些条件。这也是从这些特殊情形到一般 LECC 之间仍需解决的困难。
