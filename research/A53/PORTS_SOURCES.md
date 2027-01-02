# A53 同表区域替换的文献核对

2026-12-22　聚焦六、七端口。此次为查新和适用范围核对，无新增枚举。

在线检查　须先知道区域内部和全部割边共用同一三色表，才能用普通三色关系还原列表解。  
核定向检查　文中状态数和可约性依据普通三边染色，无需核完美定向。  
DP 检查　端口拼接使用两端相同的全局色名，任意对应可能破坏该条件。

## 结论

给端口固定编号，令 $M$ 为原区域，$N$ 为候选替换件，$s$ 为外部指定的普通三边染色在这些端口上的状态。要同时保留这组普通染色并逐解还原同表区域，需要检查

$$|V(N)|<|V(M)|,\qquad s\in\mathrm{Col}(N)\subseteq\mathrm{Col}(M).$$

传统可约性只要求右侧包含及替换件可染，允许删掉 $s$。若替换件的状态集与原区域相等，自然足够。上述条件只要求保住给定的 $s$，可以随 $s$ 另选替换件。普通三色表内可整体重命名颜色，因此目标轨道保住后就能恢复指定的带色名元组。若内部或割边另有列表限制，还须单独验证每个局部解的还原。

本轮可访问材料没有给出六、七端口满足以上条件的通用小规模上界。另要区分三件事：某次染色的二色路径配对可以实现，某个抽象状态集通过路径换色条件，以及某个真实图的全部状态恰好等于该集合。后两个要求不能由前一个直接推出。

## 核对位置和证据等级

- **已读期刊版。** Fiol 和 Vilaltella，[Some Results on the Structure of Multipoles in the Study of Snarks](https://doi.org/10.37236/3629)，[原文 PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p45/pdf)，[作者稿](https://arxiv.org/abs/1308.0480)。第 3 至 4 节按全局颜色置换合并状态。4、5、6 端口的最少非空状态数依次为 2、3、5，最多为 4、10、31。最少状态数在期刊版为 Proposition 4.1，在作者稿为 Lemma 4.1。第 4 节的色闭指与任意可染同端口数多极点的状态集有交，交点可以随对方改变。第 5 节给出传统可约性定义。文中列出 $v(4)=2,v(5)=5,v(6)\ge12$，在 Lemma 5.2 后推出 $v(7)\ge11$。这里 $v(m)$ 是传统不可约对象的最大顶点数，后两个数是**下界**。不能据此宣称任意六、七端口可分别压到 12、11 点。
- **仅核书目与后续引文。** Karabáš、Máčajová、Nedela，[6-decomposition of snarks](https://doi.org/10.1016/j.ejc.2012.07.019)，European Journal of Combinatorics 34 (2013), 111–122。[机构库](https://repozitorij.upr.si/IzpisGradiva.php?id=7099)转向出版商，全文访问受限。六端口下界据上述 2015 年期刊论文第 5 节转述。
- **已读作者稿。** Karabáš 等，[Cubic graphs with colouring defect 3](https://arxiv.org/abs/2308.13639)，Remark 7.3 和 Problem 2 后一段专门提到，理论着色集 $E_{13}$ 能否由合适六极点实现是相关工作提出的问题。该段说明实现性需要单独研究，未证明不可实现，也不能据此判断今天仍未解决。Mazák 等，[Morphology of small snarks](https://arxiv.org/abs/2112.04335)，第 5 节及正文第 22 页给出特定五端口构件的色等价替换，依赖指定构件性质。
- **方法参考。** [Steinberger](https://arxiv.org/abs/0905.0043) 用最大一致子集筛选。[射影平面稿](https://arxiv.org/abs/2405.16586) Definition 3.9 与 [apex 稿](https://arxiv.org/abs/2608.22870) Definition 3.5 的允许配对带拓扑条件。一般三正则图没有这些条件。筛选后保留的候选关系仍须给出图实现或另行排除。
- **已查登记和源码，未重编。** [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 与[固定提交 Main.lean](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 的 G8 结果区分普通、离线列表、在线指标，分别为 3、3、4。

## 检索边界

arXiv 精确词组 list edge colouring conjecture 与 list edge coloring conjecture 各命中 2 和 6 项。另查 multipoles、snarks、Kempe、6-poles、7-poles、6-decomposition、colouring defect、E13，并经 Crossref 和引用索引追踪。部分索引限流，出版商全文受限。可读材料中未见一般离线 LECC 解答或直接完成上述指定状态替换的结果，不据此作优先权判断。

## 补充专题　六端口的延拓次数

**方法已有直接先例。** Dvořák 和 Lidický，[Coloring count cones of planar graphs](https://doi.org/10.1002/jgt.22767)，Journal of Graph Theory 100(1), 84–100，2022。已核对期刊书目、[作者稿 v2](https://arxiv.org/pdf/1907.04066v2) 第 1.1、1.2、2 节和[作者代码页](https://lidicky.name/pub/4cone/)。作者把方法追溯到四色问题的 block-count reducibility。第 1.2 节定义带符号配对，符号记录两端同色或异色。Observation 4 用沿路径翻转的双射证明固定配对时，兼容预染色的延拓次数相同。式 (2) 和 Theorem 5 对每个颜色对 $i,j$ 同时要求

$$x(\psi)=\sum_{S\ \text{与}\ \psi\ \text{在}\ i,j\ \text{上兼容}}y(S),\qquad y(S)\ge0.$$

这里 $x(\psi)$ 是**一个指定带色名元组**的延拓次数，同轨道的元组次数相同，不把同轨道全部元组的次数加起来。$y$ 可在色对之间共用，因为对三种颜色作整体置换保留配对与端点同异关系。[作者的 Sage 附件](https://arxiv.org/src/1907.04066v2/anc/rays_test.sage) 在五端口用两行 AAABC 约束将同一个状态变量等于两组权重之和，再投影求锥。已读附件，未重跑。

### 与本项目六端口程序的对应

在线检查　已固定内部及割边的统一三色表，翻转双射只用于该区域。  
核定向检查　双射来自交换二色路径，无需对线图定向。  
DP 检查　需要所有相关边共用相同的三个色名，扭转对应不保证保留双射。

原文第 1.2 节条件 (ii) 要求配对不交叉。把端口汇接到一个不施加染色限制的顶点就得到文中的近三正则模型，一般图须删除 (ii)，保留配对互不重叠的条件。随之扩大可用配对集合，翻转双射仍成立。因此原文报告的平面锥 $B_6$ 的 208 条极射线不能移用。以下是对 [ports_count.py](ports_count.py) 中 system 的数学对照，未重跑枚举。

- 固定不参与交换的第三色位置，其余端口数只能是 6、4、2、0。6 个时，任一配对有三条路径，八个翻转结果模掉两色互换得到四个状态。程序的 cubes 取这些四元支撑的指示列，重合的列可合并权重。只出现一或两色的状态都由这些列给出次数，三色状态另设非负变量。
- 4 个时，第三色正占一对位置 $e$。其余位置的偶数次二色词按两色互换合并有四类，一类单色，另三类为两两分组。任意两类都可选取相差两个位置的代表，把差异位置配成一对，其余位置配成另一对，便得到恰含这两类的翻转轨道。故在候选支撑内是完全图的非负边权问题，次数 $x_i$ 是加权度数。消去边权恰得 $2x_i\le\sum_{j\in I_e}x_j$。必要性由每条边贡献两个端点可知。充分性可将周长 $\sum_j x_j$ 的圆按各 $x_j$ 分段，各段最长半周，用对径点将不同段配对，按长度赋权。总量为零时取零权即可。
- 2 或 0 个时，固定第三色位置后只有一个状态，无新限制。程序对候选支撑内每个次数要求至少 1，支撑外为零。Farkas 证书若成立，排除的是**恰好这个支撑**。若扩大支撑，原来被删的列和状态可能重新起作用。通过检验只得到实数锥可行性，不能直接断言存在相应多极点。

### 相关方法及边界

McQuillan，[Approximating Holant problems by winding](https://arxiv.org/abs/1301.2880) 第 3.3 节的 **2-decomposition** 与这里固定第三色位置后的单个二色切片直接对应。它将非负布尔函数写成按配对求和的权重，每个分量在翻转任一配对时不变。原文 Definition 2 的 windability 约束的是两个输入函数值的乘积，第 7.3 节 Lemma 28 讨论匹配电路，不能由单个切片的分解直接得到整个三色函数的匹配实现。Dvořák 和 Swart 的[预染色实现论文](https://arxiv.org/abs/2504.07764)讨论的是顶点着色集合，不能用来实现三正则图的端口边染色关系。

本轮另检索 weighted Kempe、precoloring extension、coloring count cones、block-count consistency、near-cubic、matching realizability 和 windable，并沿 Dvořák 作者书目查到上述原文。合适的项目表述是“采用已有延拓计数锥方法，放宽交叉配对限制，针对六端口消元并检验指定支撑”。本轮未见已公开的完全相同的一般图六端口分类，不据此断言首创。
