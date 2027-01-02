# 列表边染色的结构归约与局部障碍

**陈冯鹏宇（Univeroc）** · 2026 年 12 月至 2027 年 1 月 2 日研究记录 · 2026 年 12 月 31 日首次公开

[English](README.md) · [成果档案](research/README.md) · [两份完美匹配分解](papers/two-factorizations/) · [三正则特例](special-cases/README.md) · [四项归约](reductions/README.md) · [三项候选](candidates/README.md) · [核验说明](VERIFICATION.md) · [Lean 源码](lean/) · [编译记录](verification/build.txt)

设有限无自环多重图有一份普通正常 $k$ 边染色。给每条实边分别指定至少 $k$ 个可用色，能否总从各表中取一个颜色，使共端的不同实边异色？下文研究的是事先给齐全部列表的静态问题。平行边保留各自身份。

**本版没有证明一般 LECC，也没有证明任意三正则图上的猜想。**

<a id="nested-triangles"></a>
## 三角形可以反复展开

[完整证明稿](research/audit/LECC_NESTED_TRIANGLES.md) · [有限检查程序](research/audit/verify_nested_triangles.py) · [集合复算](research/audit/check_nested_sets.py) · [核验范围](VERIFICATION.md#nested-triangles)

**v0.6.0 手稿去掉了只能展开一层的限制。** 从任意有限、无自环、最大度至多三的二部多重图出发。选一个三度点，把它换成三角形，三条旧边分别接在三个新点上。可以反复做任意有限次，包括继续展开新点。手稿给出计算机辅助证明，说明所得图每条边任给至少三个可选颜色，都能从各自的静态列表中正常边染色。

关键是把每个片的三个口能共同实现的选色保留到最后，再用二部图上的稳定匹配协调。两份程序已通过，使用同一批模板核查有限断言。整图推理仍待独立评审。

### 全部研究材料

[按问题阅读](research/README.md) · [研究稿目录](research/INDEX.md) · [证书与复算材料](research/evidence/README.md) · [修订与撤回](research/CORRECTIONS.md) · [尚未解决的步骤](research/PROJECT_STATUS.md)

档案收录历史手稿、限制和反例、形式化源码及计算记录。早期稿按成稿日期理解，核验等级只适用于标明的命题。归档源码与下列固定版本的 Lean 工程分开保存。

## 恰有两份完美匹配分解的正则多重图

[五页英文论文](papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) · [LaTeX 源码](papers/two-factorizations/LECC_TWO_FACTORIZATIONS.tex) · [表格检查程序](papers/two-factorizations/check_two_factorizations_table.py) · [核验范围](VERIFICATION.md#two-factorizations)

**v0.5.0 稿件中的定理。** 对任意 $k\ge 3$，设非空有限无自环 $k$ 正则多重图的边集恰有两种划分成完美匹配的方式。给每条边任意指定至少 $k$ 个可用颜色，全图就能从这些静态列表中正常边染色。计数时忽略匹配的排列顺序，区分平行边。两份分解可以共享部分匹配。

**推论。** 普通 $k$ 边可染的 $k$ 正则反例至少要有四份这样的分解。证明通过交换两条标记边的权重，处理两份分解符号相反、相互抵消的情形。

这篇手稿有 AI 协助，尚待独立评审。Python 程序只核对了第 4 节中 $3\le k\le 20$ 的算式。

## 此前的两类三正则特例

- **[每分量六端点](special-cases/LECC_SIX_TERMINALS.md)**。有限三正则无自环多重图已有普通三边染色，每边给三元表。若某个颜色缺席的边组成匹配，且删去该匹配后每个分量至多含其六个端点，则全图有列表解。[Lean 定理](special-cases/lean/LECC_OMIT_SIX.lean)和[复编记录](special-cases/verification/build.txt)已公开。
- **[三张种子图的任意菱形链](special-cases/LECC_DIAMOND_TRANSFER.md#zh)**。在指定的 8、10、16 点图上，每条原边独立选任意非负链长，允许选相邻边和同时全选。所得图对任意静态三元表可染。证明由[种子证书](special-cases/LECC_DIAMOND_SEEDS.md#zh)、[系数传递和归纳](special-cases/LECC_DIAMOND_TRANSFER.md)组成。另有[局部传递的 Lean 证明](special-cases/LECC_DIAMOND_LOCAL.md#zh)。

<a id="reductions"></a>
## 四项 A 级成果

项目内部将这四项归约评为 **A / V2**。A 表示在任意规模上去掉了一项原先需要处理的条件，V2 表示项目内已逐步检查推理和适用条件。四项均为手证。下文的 Lean 编译记录覆盖另列的局部命题。

1. **[消除非平凡紧奇割](reductions/LECC_TIGHT_CUT_REDUCTION.md#statement)**。对任意 $k\ge3$，可只处理连通、$k$ 正则、普通 $k$ 边可染且所有非平凡奇岸割都大于 $k$ 的图。构造不增加真色，原列表的每份解都能延拓，新图的每份解都能读回。三正则时还可要求简单，且每个至多三条边的非空割都孤立单点。
2. **[三列表可归约到大围长、循环五边连通的图](reductions/LECC_KELSHI_PACKING.md#cubic)**。若三列表命题失败，可取一列简单三正则坏例，异表点彼此越来越远，每点最多见四种颜色。任取一种表色和其支撑上的极大匹配，删匹配并从余表扣色后，仍有线性于异表点数的顶点不交坏块。
3. **[先染满连通二部本体，保留最少空边数](reductions/LECC_RESERVE_F_LAST.md#preservation)**。在[指定序列](reductions/LECC_KELSHI_PACKING.md#all-k)上替换全部接线后，可将空边集中到同岸匹配。从任一完整本体解都能到达任一可实现的有序缺色向量，每步涉及至多三种颜色，至多六个同岸端点改变缺色。中途允许费用增加。
4. **[远距指定空位与逐色扩张同时成立](reductions/LECC_DISTANT_JUNCTIONS_expansion.md#original)**。先固定 $k$ 和距离门槛。任删同岸匹配的一个子集，整图和每色支撑仍有统一的正扩张下界。各份原图可分别指定空边，最少空数按副本数精确放大。另可[从给定解读回原星并局部重染](reductions/LECC_DISTANT_JUNCTIONS_ports.md#ports)。

[导读、依赖与适用边界](reductions/README.md) · [手证与 Lean 的核验范围](VERIFICATION.md#reductions)

四项的输入条件不同。第三项的三色六端重染不能直接用于第四项。即便能读出每颗星的端色，仍须让所有原边两端在同一份解中一致。

<a id="candidates"></a>
## 三项候选 A 级成果

[候选稿与复核方法](candidates/README.md)单独列出三项，正式 A 级仍为四项。前两项共用一条 Lean 证明链。

| 候选归约 | 结论 | 核验范围 |
| --- | --- | --- |
| [局部色数上界](candidates/LECC_LOCAL_STAR.md#theorem) | 对 $k\ge3$，只需处理每点关联表的并集至多 $\lfloor k^2/2\rfloor$ 色的实例。三列表时每点至多四色。 | V4，[等价归约](candidates/lean/LocalStar.lean) |
| [等量分组](candidates/LECC_PALETTE_BLOCKS.md#remaining) | 在局部上界内，可进一步只处理无法把真色分组、使每张表在第一组恰有相同正数 $a<k$ 项的实例。 | V4，[剩余命题与原目标等价](candidates/lean/PaletteBlocks.lean) |
| [指定空边跨表](candidates/LECC_CROSSING_TRANSFER.md) | 若有反例，可先选坏图与起点，再从该边任一删边解出发，至多 $8(4k+1)$ 步即可把空位移到不同列表。此时仍有一条空边。 | V1，手证与[有限构件核对](candidates/verification/transfer.txt) |

## 一条有局部形式化的路径定理

固定一条正偶数长度的路及各边的余表。在首边避开 $a$，在末边避开 $b$，要求 $a\ne b$。假定两项请求分别做得到，则最多有一个有序色对不能同时办到。

例如，两条边依次给表 $\{1,2\}$ 和 $\{2,3\}$。首边避开 1 就只能取 2，末边随之只能取 3。故 $(1,3)$ 分别可行而同时失败。对同一组余表，第二个这样的异名色对不会出现。应用于原图时，两次比较必须固定同一外侧。

[路径证明](notes/LECC_ROOT_EVEN_PATH.md#path) · [形式化的递推与奇偶结论](lean/LECC_ROOT_EVEN_PATH.lean)

## 局部结果与证明路线

| 主题 | 手稿 | 使用条件或限制 |
| --- | --- | --- |
| 单点删项 | [摘要](notes/LECC_STAR_SCREEN_SUMMARY.md)、[两个 Hall 条件](notes/LECC_STAR_SCREEN.md)、[方法限制](notes/LECC_STAR_SCREEN_LIMIT.md)、[收缩](notes/LECC_STAR_SCREEN_CUTS.md) | 同一组删项要适用于受检的全部局部记录。局部记录本身不能保证有对应的外图解。 |
| 全部合法根色 | [两份解的比较](notes/LECC_ALL_ROOT_ASSIGNMENTS.md)、[逐臂另取见证](notes/LECC_ROOT_AGREEMENT.md) | 对所有合法根色安排取最小值。分别存在的见证不一定相容。 |
| 具体分歧结构 | [满三角形](notes/LECC_ROOT_TRIANGLE.md)、[偶路](notes/LECC_ROOT_EVEN_PATH.md)、[有侧枝的路](notes/LECC_ROOT_BRANCHES.md)、[树上唯一性](notes/LECC_ROOT_UNIQUE.md)、[含圈分量](notes/LECC_ROOT_CYCLES.md) | 树上的两个单端请求各有解，且任取两类各一解都在每条边上异色，才推出两类各自唯一。 |
| 改色和图替换 | [单空解的换色](notes/LECC_ROOT_SWITCHES.md)、[普通行与奇割](notes/LECC_EARLY_ROWS.md)、[全长表极小反例](notes/LECC_FULL_DOSSIER.md)、[边界表](notes/LECC_BOUNDARY_SIZE.md) | 保留同一份解里的联合取值。检查缩图后的边数与普通行能否读回。 |
| 两行避色 | [路径、偶圈与第三行接回](notes/LECC_ROW_RESERVE.md) | 本版只收 12 月 30 日的前五节手证。 |
| 证明仍缺的环节 | [条件归约](notes/LECC_PROOF_BLUEPRINT_2026-12-30.md)、[两端口目标的依赖](notes/LECC_D4_DEPENDENCIES_2026-12-30.md) | 带 ★ 的目标待证。标号④是研究步骤，定理 4 是两端口存在性问题，两者不同。 |

**两种极小性须分开。** 短表根模型中，指定根的度数小于 $k$，根边允许 $k-1$ 项，其余边保留 $k$ 项。全长表模型每条边有 $k$ 项。在其中一类按边数取极小坏例，不会自动获得另一类同一边数上限下的归纳权限。

## 核验和署名

原有局部结果的 10 个 Lean 文件打印了 74 个声明的公理依赖。[候选目录](candidates/verification/build.txt)另有 3 个模块、12 份报告。[特例目录](special-cases/README.md#run)有 38 个模块和 95 份报告，其中含候选目录的 3 个模块。根目录使用 Lean 4.14.0，其余两个项目使用 4.35.0。图论手稿中仍有未形式化的步骤。[核验范围与更正](VERIFICATION.md)给出了对应关系。复核命令见[英文说明](README.md#reproduce-the-checks)。

本仓库登记陈冯鹏宇主导的原创研究工作。OpenAI Codex 深度参与数学探索、证明草拟、Lean 形式化与检查。已有文献和外部定理按正文注明。手稿尚未经过独立同行评议。
