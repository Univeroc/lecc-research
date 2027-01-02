# 复算记录与证据范围

[项目核验说明](../VERIFICATION.md) · [档案导读](README.md) · [状态与边界](PROJECT_STATUS.md) · [修订与撤回](CORRECTIONS.md)

本页整理公开材料的核验范围。工作分派、私人笔记、缓存和本地运行环境均不在公开档案中。较早的研究稿可能使用原有内部标记。A 指一般路线的结构推进，B 指有明确前提的结果，C 指方法限制。V1 表示有稿或计算记录，V2 表示项目内逐步检查，V3 要求独立证明或复现，V4 只指通过形式化检查且已核对规格的具体声明。贡献和核验程度分开记录。

<a id="nested-triangles-jan02"></a>
## 任意有限层三角形展开 · B / V1

[证明稿](audit/LECC_NESTED_TRIANGLES.md) · [主程序](audit/verify_nested_triangles.py) · [集合复算](audit/check_nested_sets.py) · [实际输出](audit/verification_nested_triangles.txt)

| 检查 | 结果 |
|---|---|
| 三颗星的三条线路 | 417 种重数输入，列置换后 103 类。其中 94 类用直接星或一束，7 类用三臂星，余两类需保留三口联合约束。 |
| 模板 | 13 张普通模板在置换与取子集下给出 45,370 种禁集。另有一张带真名条件的模板。 |
| 一张带条件模板与两颗星 | 5,292 项中 5,268 项直接通过。其余 24 项逐个检查了额外线路选择和实际同名约束。 |
| 两张或三张模板 | 分别至多两个或一个禁字。 |
| 集合版 | 从主文件取同一份模板数据，另行生成 2,971 种重名表，用集合检查递推和关键的 24 项。 |

两份程序使用 Python 3.11.1 标准库运行，退出码均为零。集合版未重做初始 417 项的分类。两份程序由同一 AI 助手编写，属于交叉自查。图论归纳、从实际图到有限关系的对应和最后的二部匹配由正文论证。尚无整证 Lean 核验或独立同行评审。

<a id="omitted-six31"></a>
## 六端点定理及其他形式化

[六端点的整图 Lean 定理](../special-cases/lean/LECC_OMIT_SIX.lean) · [既有编译记录](../special-cases/verification/build.txt) · [局部命题汇总](audit/LECC_REVIEW/05_lean.md)

已有工程各自固定 Lean 和 Mathlib 版本。归档的源码保留相对位置，包括单独的引理、备选证明和有条件的接口。此次发布没有重编整个历史源码集。源码文件数不能作为已形式化的独立定理数。

<a id="research-public-a31"></a>
## 结构归约与候选结果

四项结构归约沿用项目内部的 A / V2，核查重点是量词、共同解和不同归约的调用条件。详见[四项归约的核验范围](../VERIFICATION.md#reductions)及[分题说明](audit/LECC_REVIEW/03_reductions.md)。候选结果的[形式化范围](../candidates/README.md)和其他手证分开列出。其他研究稿未在此次整理中升级评级。

## 复算与存档

在本目录运行下列命令，启用断言。

~~~sh
python -I -B audit/verify_nested_triangles.py
python -I -B audit/check_nested_sets.py
python -I -B verify_archive.py
~~~

[按题补出的数据与代码](evidence/README.md)保持对应证书的文件名。主稿、修订稿、附录和程序可能有重叠，应按原问题合并阅读。早期脚本可能依赖外部求解器。历史日志记录的是相应实验当时的输出，未在本版一律重跑。
