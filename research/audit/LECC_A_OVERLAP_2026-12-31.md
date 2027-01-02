# A 级及候选 A 的外部对照

2026-12-31　按原任务审查。A 表示对本项目的贡献，V 表示核验程度。两者都不衡量发表优先权。已按[更正记录](../CORRECTIONS.md#alpoge-grade-dec30)排除撤回 A 的 Alpöge 归约和[三层接线](../CORRECTIONS.md#six-port-regrade-dec30)。没有改变其他组评级。

## 能确认重合的部分

[Goel 颜色支撑稿的原定理与证明](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L7987-L8058)与我们的三列表结构归约在这些子结论上重合。若有反例，则可以要求普通可染、简单、连通、正则、任意大围长，且不同异表点相距任意远。外稿适用任意固定 $k$，还可要求逐色支撑是诱导子图，增加色名后可令其连通。这部分建议在对外说明中引用，不能单独宣称为本项目独有。

Goel 用二部正则图删边后接回两条边。对三正则输入，新件内部有圈，取一个不退化的三正则母图时外部也留有圈。例如母图删去一条边后仍有圈，替换其余边不会消灭这个圈。剪掉两条接线即可分开，故该构造本身交不出循环五边连通。也不能把另一篇先消去小割的归约直接接在它之前，最后一次替换又会造出小割。

[Galié 原稿](https://zenodo.org/records/25488563) 第 2 节的列表规范化已使用按支撑连通分量换名，其两端口奇偶传递也被 Goel 明确引用。凯尔希组使用的高围长 snark 材料本身来自 [Karabáš 等原论文](https://arxiv.org/abs/2106.12205)。应分别说明基础构件与把任意坏表送进最终图类的归约。

## 按命题判断

| 原项目条目 | 对照结果 | 需要保留的限定 |
|---|---|---|
| [无非平凡紧奇割](../A53/LECC_TIGHT_CUT_REDUCTION.md) §§1–4，A / V2 | 正则补齐和端口传色有公用基础。未找到同范围归约 | 任意 $k$，两岸均非单点的奇割严格大于 $k$，不增加色名。循环五边连通与本条的三度部分有内部覆盖 |
| [局部压色](../A53/LECC_LOCAL_STAR.md)，候选 A / V4 | 没有查到相同等价。Goel 的[局部并集判据](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/7f37a7ea75124e4af260612d1f586b5fe45aa072/paper/list_edge_colouring_local_restrictions_v1.tex#L184-L193)是另一命题 | 本项目限制一点上全部关联列表的并集至 $\lfloor k^2/2\rfloor$，$k\ge3$。Goel 限制一张表和其余若干张表并集的交。三张同为 123 时满足本项目上界，不满足 Goel 的两表交至多二。三张互不相交的三表则相反 |
| [等量分组](../A53/LECC_PALETTE_BLOCKS.md) §§1–2，候选 A / V4 限等价 | 未查到同一 Lean 归约。若每张表从同一子色域恰取 $a$ 项，就将普通行拆为 $a$ 和 $k-a$ 两组后分别归纳。这一步直接来自定义 | 已验等价有用，方法独创性证据弱。包含前一条，不能算作两次互不依赖的突破 |
| [指定空边跨表](../A53/LECC_CROSSING_TRANSFER.md)，候选 A / V1 | 与 Goldbach 的[删边状态分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272)使用相近对象。未查到同一量词结论 | 指定起点先于所有删边解选择。不要将本条与 12 月 31 日吸收外部刚性分支的另一个结果合并计功 |
| [凯尔希组定理二](../A53/LECC_KELSHI_PACKING.md)，A / V2 限三列表结构 | 大围长和异表点远距明确重合。没有查到同时含循环五边连通及每点至多四色的同一归约 | 只有联合条件才是值得重点再查的差异。局部四色不限制全图颜色数 |
| [特殊边接回](../A53/LECC_RESERVE_F_LAST.md)，A / V2 限全部接线版本 | 未在本次对照中找到相同的无损构造与可达性结论 | 染满二部本体和缺色向量可达不意味着费用下降 |
| [远距接回](LECC_DISTANT_JUNCTIONS_expansion.md)，A / V2 限兼容性 | 与普通远距替换有共同动机。没有查到同一组删除后逐色扩张和定点重新填色保证 | 单独三层接线已降为 B。此处 A 只沿用原核准的联合应用范围，仍欠低阶误差界 |

**查重范围。** 逐项对过项目审查与撤回、Goel 两份 TeX 的相关定理和标题、Galié 的 Zenodo 源文、[GitHub 前次固定提交核查](LECC_GITHUB_2026-12-31.md)。补查 arXiv、Palomar 及公开网页。GitHub 两个目录的实时 API 请求返回 403，回看了先前取回的 Goldbach 目录和部分源码。未逐文件覆盖所有外仓、未排查私库和未索引版本，未做优先权鉴定。Goel 公开稿按作者主张登记。本轮新做的[延后边对](LECC_DELAYED_PAIRS.md)没有计入 A。
