# 第 387 组版本、阅读位置与核验边界

2026-12-29 · [研读笔记](README.md) · [列表边染色检验](LECC_CYCLES.md)

## 1　基准版本

[OpenAI 数学仓库](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/README.md) · [目录](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#family-387) · [更新记录](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md) · [合并记录](https://github.com/openai/math/pull/11) · [Lean 范围](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md)

固定版本为 `0364b3e06d1c3b91010358658966a9ae79491f15`。八稿均标为 2026-12-25，合并于 12 月 27 日。本轮读取的主分支版本目录与固定版本一致。上轮[ATG 索引](../ATG/SOURCES.md)固定在前一个合并提交 `25d68c0`，其范围到第 386 组。新版本[旧 ATG 主文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)与项目本地源文件逐字节相同，SHA-256 为 `e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23`。本次还改了上一组有限性稿第 479 页命题 18.3 证明的生成元计数表述，官方记录称定理陈述未变。

OpenAI 将仓库材料描述为内部模型生成、核验程度不一的研究原始材料。这里核对了八篇原稿及说明，并按下列位置追读主张与关键论证。页数按下载的 PDF，未逐页审查。表中罗马数字是八稿顺序，SAC 自身的卷号另列在标题中。

| 顺序 | 原稿 | 页数 | 本轮重点 |
|---|---|---:|---|
| I | [Artin holomorphy and positive interpolation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex) | 34 | 第 1–2 页定理 1.1、1.3，正插值所保留的导数与支撑。另查推论 6.5 的调用。 |
| II | [Synthetic arithmetic cohomology I. Construction and Riemann–Roch](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex) | 441 | 第 1–12 页定理 1.3、2.8、2.9。§§11–13，尤其第 105–113 页的零点恢复、删叶、环常数与 ATG 输入。第 391、413–419 页定理 51.2、53.1、引理 53.3 及最终装配。 |
| III | [Synthetic arithmetic cohomology II. Comparison to Galois cohomology](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex) | 546 | 第 3–5 页定理 1.5、推论 1.6。第 38–39 页定理 7.13 与例 7.15。§52 的局部条件及导出局部化。 |
| IV | [Synthetic arithmetic cohomology III. Periods, heights and regulators](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex) | 641 | 第 3–5 页定理 1.1、式 (1.3) 与定理 1.2。重点查同秩假设、几何同源、共同格与平面密度极限。 |
| V | [The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over ℚ](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex) | 192 | 第 1–2 页定理 1.1 及秩二算例。第 4–8 页核对截面势与椭圆曲线 Euler 商的关系。 |
| VI | [Synthetic arithmetic cohomology IV. L-functions of abelian varieties](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex) | 315 | 第 3、5、7 页定理 1.2–1.5。第 21–22 页绝对比较，第 166 页定理 26.5，第 212 页定理 32.4。 |
| VII | [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex) | 99 | 第 1–3 页定理 1.1 及正号问题，§3 从抵消到无零性。 |
| VIII | [Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf) · [TeX](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex) | 210 | 第 1–2 页定理 1.1、推论 1.2，核对扭曲的阶、首项及适用范围。 |

### 直接核对的源码

- [SAC I 的对象和结论](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Synthetic/Main.lean#L67-L144)。`simultaneous_arithmetic_sections` 给出共同截面系统，`RiemannRoch` 的 `forest` 字段带无圈假设，`mixed` 字段要求两宽乘积非正。`synthetic_riemann_roch` 与 `exists_synthetic_riemann_roch` 明确量化共同系统和各有限轴族。第一卷的有关定理确有内部 Lean 证明源码，不能只看对外表格，也不能据此推断八稿每条中间命题均获核验。
- [强 BSD 对照声明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/NumberFieldBSD.lean#L615-L632) · [实际证明入口](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean#L15-L30) · [配置](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/NumberFieldBSD.json)。挑战文件用 `sorry` 指定要比对的目标，配置另指向解答模块。实际入口有证明体，调用 `strong`、`exists_with_leading` 和 `eq_near_one` 等。配置列出的允许公理为 `propext`、`Classical.choice`、`Quot.sound`。
- [Artin 扭曲对照声明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EquivariantBSDRank.lean#L180-L190) · [证明入口](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/EquivariantBSDRank.lean#L34)。此条 Comparator 比的是消失阶。另据第 387 组说明，将由周期刻画的 zeta 类识别为 Kato 原始的类还用到 Lean 外部的比较。
- [形式化目录](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/formalization.yaml)与[验证说明](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/README.md)。第 387 组说明页列 11 个 Comparator 入口。以上为源码核对，未在本机重建 OpenAI 库、运行 Comparator 或逐项检查所有依赖。仓库的声明范围、内核实际重放、同行评审三者分开记录。

### 本轮取得的原件 SHA-256

每行依次为序号、PDF 和 TeX。可用固定版本的 raw 文件重算。

~~~text
   I  3e1c369c635ffd3428b690c7afb231ba6f17d754a9d49a4ccdcbccd12d303d99  f4d02dab3453c2117a96893d53a7611135639bfeb517d52cd08cc77df62c273f
  II  21323c3f3258581e5b81f430eeedfbe57edfb272678686cc890a12df74741ac7  4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f
 III  6b16b23b1b0b6a2754e4a0d36f05fbaa5a86b98e646d6eafcab4006a206b5fc7  1365ce044c69c6e21c1a6bf1f04b5b98850cac75a5b281a5fb5262a23d38b27a
  IV  7aafcdcb865bf740f43ac0350369b9ae04b6d8720c0a382fa5f5ffc1e0a05aad  48befb921e0e809fb6eb6ee05bafb896bf20847ce1a5fceab903a799ed10f9b3
   V  c63f7ec6b9640ba064c35c20f07a91d25abeb2c61378a792e7b7571e34164a30  aed04b659489a61b29f60468dd783f064006a3be8a8d4d2bfd4723ada09a34dd
  VI  17902720d960885cfbbc030cdcfc591b33c1ad3f1a65ef50dca17a8475caadb6  b16e68addb25aa6f264e064f3fcb8b9ae0110fb1ffc1ad444e615012be8e8d88
 VII  b761ec6c8cb361117e186a701ca1816325b7d13f9411d490afa85f0268181311  a662cbbd56ad64324d16bd596c1aefd145dbedad208b189cec1fde0b36736ee4
VIII  f0d6e32c0660d6b2723ce2e2db02dc5d00b71ce5018c33767a3fd34531c0ed97  889a1afc9872aa783b6d3a0b364709e44f27f34dfe6f414ed85879bacedcd347
~~~

## 2　原稿以后，有环情形的线索

| 材料 | 直接检查到的范围 |
|---|---|
| [He 与 Jian 的预印本](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/2026-12-sac-graph-riemann-roch-en.pdf) · [主公式](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/sections/01-introduction.tex) · [路径比较](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/sections/04-comparison.tex) · [夹逼](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/sections/05-interpolation.tex) · [二部秩条件](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/sections/07-rank.tex) | 定理 1.1 针对有限非空轴集的单个除子，非通用受控族的均匀断言。另读定理 7.1。其 [GuardComparison.lean](https://github.com/yyxxddjj/math-preprints/blob/a521b882d9cb3c501b4aa53cf27c4f041c879f4d/2026-12-sac-graph-riemann-roch/scripts/GuardComparison.lean) 只检查偏序和商长度比较，依赖已给的包含关系及非负损失。作者标明 AI 辅助、未外审。 |
| [Souldssr 三角形稿](https://github.com/Souldssr/synthetic-riemann-roch-triangle/blob/98d2ce865cd19dab3b9674931f74dc5b3637bd9f/paper/triangle.tex) · [主定理](https://github.com/Souldssr/synthetic-riemann-roch-triangle/blob/98d2ce865cd19dab3b9674931f74dc5b3637bd9f/Direct/Main.lean#L20-L53) · [系统特化](https://github.com/Souldssr/synthetic-riemann-roch-triangle/blob/98d2ce865cd19dab3b9674931f74dc5b3637bd9f/Normalized/Systems.lean#L57-L83) | `triangle` 使用框架条件，`system_triangle` 接收给定的三轴单位系统，`specialize_family` 把上游存在性结论特化。与上游的连接方式见该项目说明。这里没有合库编译或用其推出一般图公式。 |
| [ALSTAKL 的中文说明](https://github.com/ALSTAKL/synthetic-cycle-proof/blob/f3fa727f33377cdde9a96a76776747ca330e0e92/Proof.md) · [条件证明](https://github.com/ALSTAKL/synthetic-cycle-proof/blob/f3fa727f33377cdde9a96a76776747ca330e0e92/Cycle.lean#L222-L240) | `cycle_formula` 的输入含可求和性和 `cubes`，后者给出分割、两向夹逼与边界趋零所需数据。此文件没有构造全部算术输入。 |
| [Esm 的 S01 稿](https://github.com/Esythium/math/blob/5e8934f6070c843a398c208cde532fa6928118dc/preprints/S01/paper.tex) | 追查其对 He 与 Jian 的归属、按顶点集恢复环迹之和及区分单个环迹的额外观测。只作为后续稿，未独立核验可识别性定理。 |

这些稿件与 OpenAI 第 387 组分开。对单对共轭标量谱的行列式复算为本文的代数检查，没有独立构造算术截面系统。

## 3　列表边染色及检索说明

- 一般问题检索了 arXiv 的 [coloring](https://arxiv.org/search/?query=%22list+edge+coloring%22&searchtype=all)、[colouring](https://arxiv.org/search/?query=%22list+edge+colouring%22&searchtype=all)、[list chromatic index](https://arxiv.org/search/?query=%22list+chromatic+index%22&searchtype=all)，另查 [Palomar](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 返回修订 4680、GitHub 公开仓库和代码。[Jafari 稿](https://arxiv.org/abs/2608.22895)处理特定完全图等族。
- [静态题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)当前读到的目标仍有占位。[R3](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)第 94 行要求 H1、H2。[G8 证明入口](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)的 `G8_separation` 列出普通、列表、在线指标分别为 3、3、4。另查 [Galvin 定向](https://arxiv.org/abs/1508.01820)和[正则图 DP 下界](https://arxiv.org/abs/1705.04883)。未本机重编。
- 子问题检索了 [SAC](https://arxiv.org/search/?query=%22synthetic+arithmetic+cohomology%22&searchtype=all)、合成黎曼–罗赫、森林、图上同调、[有环图的源码](https://github.com/search?q=%22synthetic+arithmetic+cohomology%22+in%3Areadme&type=repositories)、[loop calculus](https://arxiv.org/abs/1501.04183)、[Holant](https://arxiv.org/abs/1404.4020)、fractional list packing、list edge packing、line graphs 及与列表边染色两种拼写的交叉词。arXiv API 对 SAC 精确短语当时返回零，GitHub 确有后续稿。部分网络请求断连，GitHub 的提交 API 曾限流，改以公开合并记录、仓库树和固定提交的源文件核对。
- [Cambie 等，§6.1 命题 25](https://arxiv.org/pdf/2303.01246#page=18)已有任意阶完全二部图的线图不能分数打包的列表。§6.2 还讨论了可延拓单个颜色但不能分数打包的例子。[后续分数打包稿](https://arxiv.org/abs/2410.02695)及[低树荫度稿](https://arxiv.org/abs/2611.24832)用于核对问题范围。本轮的环构造比较的是任意预选数量的边与全图共同分布两种量词。
- 在所查材料中未找到一般静态 LECC 的可核验证明、反例或将 SAC 直接用于该目标的通用定理。检索局限不能证明新颖性，也不能排除其他工作。
