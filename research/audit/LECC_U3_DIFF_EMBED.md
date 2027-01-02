# 任意原图里的完整二部子图可以直接提取

2027-01-01 · [Lean 源文件](LECC_U3_DIFF_EMBED.lean) · 接[六表判据及严格缩图](LECC_U3_DIFF_SDR_CHECK.md)、[任意阶交叠行矩形](LECC_U3_DIFF_OVERLAP_CHECK.md)。本地 Lean 核验，尚未独立审稿。

在线检查　已知全部普通边染色，后续修补使用完整静态列表。  
核定向检查　提取只按普通色的出现和缺失情况计数，未给一般图定向。  
DP 检查　重编号保留每条实边身份和原表。同一真名在原端点和缩图一致。

## 1　从原图取子图

输入与[一般目标](GeneralListEdgeColoringSpec.lean)相同，用任意类型 $V$、有限实边类型 $E$ 和端点映射 $g:E\to\operatorname{Sym}^2 V$ 给图，不允许环，允许平行边。给普通正常 $k$ 边染色。只需给 $K_{k-1,k}$ 的点单射和每个行列交点处任一条连接这两个点的实边。**无须给出分侧，无须假定子图诱导，也无须预先知道外接边的普通色互异。**

[LECC_U3_DIFF_EMBED.lean](LECC_U3_DIFF_EMBED.lean) 中命名空间为 `U3DiffSDR.Embed.Copy`。

1. 所选 $k(k-1)$ 条实边两两不同。每行度已满，行点不再接其他实边。每种普通色在每行恰出现一次，故恰好占据 $k-1$ 个不同列，缺失列唯一。
2. 未选实边若接到列点，只能用该列的缺失普通色。它不能同时连接两个不同列点，且同一列点至多有一条这样的边。因而所有未选边分为全外边和单端接列的割边，割边到列为单射。
3. `relabel` 是新旧实边集之间的双射。`tag` 将原点映入外点与片内点的不交和。`corresponding` 核实每条实边在两种编号下的无序端点，`adjacent` 给出邻接等价，`back` 把列表解按原实边身份读回。`remove_count` 给出严格少 $k(k-1)$ 边的计数式。
4. `embedded_six` 直接作用于含 $K_{2,3}$ 的原图。假定普通三边染色、各表至少三项及严格少边命题 `LECC.Ports.Smaller 3`，得到一份完整正常列表解。六张内表之间无相容前提。
5. `embedded_rectangle` 给任意 $k\ge2$ 的相同结论，内表须包含 $U_b\cup C_i$，$|U_b|=h$、$|C_i|+h=k$、$U_b\cap C_i=\varnothing$。不同行的 $U_b$ 之间及不同列的 $C_i$ 之间允许任意交叠。

## 2　三表极小坏图与归纳的准确范围

`sparse_of_failure` 证明，一张给定的无环多重图若有普通三边染色，满足严格少边命题，但某套至少三元表无解，则任意两个不同顶点至多有两个不同公共邻点。不需要先输入一份 $K_{2,3}$ 编号。若能列出三个不同公共邻点，`of_common` 用无环性和邻接证据自行构造副本。

`restrict_three` 用边数归纳，把有普通三边染色的全部图上的三表命题归结到任意两点至多两个不同公共邻点的图类。反向限制显然。这里没有证明剩余类上的三表命题。此排除与六表缩星是同一个结构结论，不能重复计为另一条排除。

## 3　复核

按[六表核验顺序](LECC_U3_DIFF_SDR_CHECK.md)建立空产物目录及本地依赖，之后在 `audit` 编译本文件。Lean 4.35.0，`-DwarningAsError=true`。14 个 `#print axioms` 仅出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。源文件 SHA-256 为 `D1876439A619F81BBF13E49D2075D4C8F2CBBF7D526CDF488429532823B448A4`。

重查 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)与[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)与[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)修订 4761，另查 subcubic、cubic、reducible configuration、$K_{2,3}$、边收缩及三口图。Crossref 一次查询限流。核对[平面三正则预印本](https://arxiv.org/abs/1210.7944)、[完全图新族预印本](https://arxiv.org/abs/2608.22895)、[Mathlib 的 Sym2 源码](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Data/Sym/Sym2.lean)和 Goldbach 分仓的[次三度条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)及[离线接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)。所查资料未见一般证明，检索不穷尽。
