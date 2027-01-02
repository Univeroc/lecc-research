# 列表边染色研究档案 · Research archive

**陈冯鹏宇（Univeroc）** · 2027 年 1 月 2 日 · [Repository home](../README.md) · [中文首页](../README.zh-CN.md) · [研究稿目录](INDEX.md) · [复算与证据](AUDIT_LOG.md) · [纠错记录](CORRECTIONS.md)

**一般静态列表边染色猜想仍未解决。** 这里保存的是已写成的特殊图族证明、结构归约、条件判据、计算证书和失败路线。陈冯鹏宇提出研究目标及部分方法，OpenAI Codex 等 AI 工具参与探索、证明、写作和代码。各稿注明具体分工。公开存档不代表独立同行评议，也不主张所有结论均为首次发现。

## 先读哪些结果

| 想了解的问题 | 入口 | 证据与边界 |
|---|---|---|
| 单层三角形可以继续展开吗？ | [任意有限层证明稿](audit/LECC_NESTED_TRIANGLES.md) · [复算](AUDIT_LOG.md#nested-triangles-jan02) | 可以继续展开新增点。输入母图必须二部且最大度至多三。计算机辅助证明稿，未独立审稿。 |
| 哪一项 Lean 定理直接给出整图解？ | [六端点定理](../special-cases/LECC_SIX_TERMINALS.md) · [Lean](../special-cases/lean/LECC_OMIT_SIX.lean) | 给定普通三边染色，缺一种颜色的边形成匹配。删匹配后每个分量至多六个匹配端点。另有[同岸手稿](audit/LECC_OMISSION_SWITCH.md)。 |
| 三张有限种子图怎样扩成无限族？ | [菱形链专题](audit/LECC_REVIEW/01_finite.md) · [种子与递推](../special-cases/README.md) | 三张指定图每条边都能独立替换。种子计算、整族归纳和局部形式化分别记录。 |
| 两份完美匹配分解发生符号抵消时怎么办？ | [英文论文](../papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) · [次数复查](audit/LECC_SIGNED_COMMON_ROW.md) | 无自环正则多重图恰有两份无序分解。论文未独立评审。 |
| 一般问题还可缩小到哪些输入？ | [四项结构归约](../reductions/README.md) · [候选归约](../candidates/README.md) · [量词对照](audit/LECC_REVIEW/03_reductions.md) | 各归约可能构造不同反例，不能把它们的条件直接相交。 |
| 余图能普通二边染色时，怎样检验部分着色？ | [强制取色证明链](LECC_CURRENT.md#chain-now) · [精确障碍](audit/DIRECT_NORMALIZE.lean) | 检验给定起点能否延拓。未保证总能挑到合适的起点。 |

## 这次去掉的假设

原来的[单层证明](audit/forty/online/REPORT.md)在母图上把三个口拆开选色。若把这个步骤提前到树的中间，上一层就可能需要已经丢掉的选项。[二口串联](audit/LECC_PORT_TRANSFER.md)让相邻片保留一组可共同实现的颜色对。新稿进一步在三口上保留**联合**取值，只到树根才拆开。

[第 6 节](audit/LECC_NESTED_TRIANGLES.md#identity)解释了 24 个剩余情形为什么不能只看抽象编号。[第 8 节](audit/LECC_NESTED_TRIANGLES.md#scope)给出反复展开 $K_{3,3}$ 的例子，说明原来的一层假设已经实质去掉。最后仍靠二部母图上的稳定匹配协调所有片。

## 按问题阅读

| 专题 | 阅读重点 |
|---|---|
| [01　有限证书与菱形链](audit/LECC_REVIEW/01_finite.md) | 从单图证书到任意链长，需要端点上的更强结论。 |
| [02　三列表和三正则图](audit/LECC_REVIEW/02_cubic.md) | 端点数、普通三行和空边传播。 |
| [03　一般归约](audit/LECC_REVIEW/03_reductions.md) | 放大构造中保留的量词与误差分母。 |
| [04　极小反例和端口](audit/LECC_REVIEW/04_minimal.md) | 哪些小图归纳能接回同一份外部解。 |
| [05　Lean 覆盖范围](audit/LECC_REVIEW/05_lean.md) | 形式化命题、前提和整图推论的区别。 |
| [06　从普通行到列表解](audit/LECC_REVIEW/06_direct.md) | 冲突对、Hall 选择与强制取色。 |
| [07　待证设想与限制](audit/LECC_REVIEW/07_last_notes.md) | 两行局部改色的失败例。接头预染仍是假设。 |

[阶段总览](LECC_RESULTS.md) · [后续进展](LECC_CURRENT.md) · [收尾摘要](LECC_WRAPUP.md) · [最终范围及后续手稿](PROJECT_STATUS.md)

## 如何复算

从仓库根目录执行。只需要 Python 3.11 标准库。

~~~sh
cd research
python -I -B audit/verify_nested_triangles.py
python -I -B audit/check_nested_sets.py
python -I -B verify_archive.py
~~~

前两条检验指定有限断言，末条只核对文件清单。其他题目的代码和数据按原相对路径保存，补充复算材料在 [evidence](evidence/README.md)。[文件表](MANIFEST.tsv)列出路径、字节数、SHA-256 和类型。历史源码可能依赖不同的工具链、编译器和求解器。已打包的 Lean 工程以[仓库核验说明](../VERIFICATION.md)为准。这里的源码快照不作为一个统一的 Lean 工程编译。

## English guide

[The new manuscript](audit/LECC_NESTED_TRIANGLES.md) treats arbitrary finite sequences of triangle expansions at degree-three vertices of a subcubic bipartite multigraph. New vertices may themselves be expanded. Each edge has its own fixed list of at least three colours. The two checks above cover the finite transition rules. The reduction to those rules and the final bipartite matching argument are written proofs. The manuscript awaits independent review.

The [catalogue](INDEX.md) groups the mainly Chinese manuscripts by topic. Start with the [status summary](PROJECT_STATUS.md), [verification record](AUDIT_LOG.md) and [corrections](CORRECTIONS.md) when comparing drafts from different dates. The general conjecture and the unrestricted three-list case remain open in this work.
