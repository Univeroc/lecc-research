# 列表边染色中的局部障碍与边界替换

**陈冯鹏宇（Univeroc）** · 2026 年 12 月 30 日研究记录 · 2026 年 12 月 31 日首次公开

[English](README.md) · [核验说明](VERIFICATION.md) · [Lean 源码](lean/) · [编译记录](verification/build.txt)

设有限无自环多重图有一份普通正常 $k$ 边染色。给每条实边分别指定至少 $k$ 个可用色，能否总从各表中取一个颜色，使共端的不同实边异色？下文研究的是事先给齐全部列表的静态问题。平行边保留各自身份。

**本版没有证明一般 LECC，也没有证明任意三正则图上的猜想。** 主要成果是若干可以逐条核验的局部定理、严格替换所需的条件，以及说明某些延拓方法为什么会失败的构造。

## 一条可单独阅读的定理

固定一条正偶数长度的路及各边的余表。在首边避开 $a$，在末边避开 $b$，要求 $a\ne b$。假定两项请求分别做得到，则最多有一个有序色对不能同时办到。

例如，两条边依次给表 $\{1,2\}$ 和 $\{2,3\}$。首边避开 1 就只能取 2，末边随之只能取 3。故 $(1,3)$ 分别可行而同时失败。对同一组余表，第二个这样的异名色对不会出现。应用于原图时，两次比较必须固定同一外侧。

[路径证明](notes/LECC_ROOT_EVEN_PATH.md#path) · [形式化的递推与奇偶结论](lean/LECC_ROOT_EVEN_PATH.lean)

## 阅读顺序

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

10 个 Lean 文件打印了 74 个不同声明的公理依赖。图论手稿中仍有未形式化的步骤。[核验范围与更正](VERIFICATION.md)给出了对应关系。复核命令见[英文说明](README.md#reproduce-the-checks)。

本仓库登记陈冯鹏宇主导的原创研究工作。OpenAI Codex 深度参与数学探索、证明草拟、Lean 形式化与检查。已有文献和外部定理按正文注明。手稿尚未经过独立同行评议，公开记录不代表已确认文献首创性。
