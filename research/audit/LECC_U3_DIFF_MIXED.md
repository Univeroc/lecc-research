# 只有一个跨行冲突色时的统一标记与三种条件的合并

2027-01-01。接[按直接邻行数归约](LECC_U3_DIFF_NEIGHBOR.md)、[统一标记](LECC_U3_DIFF_TRIPLES.md)及[例外行](LECC_U3_DIFF_EXCEPTION_CHECK.md)。本稿给出高邻行数的一种可处理情形。主结论及原图应用已在 Lean 4.35.0 编译。

在线检查　用原表确定单行禁字，读到整个口色字后才分配共享色可用的列。  
核定向检查　单共享色部分只用 Hall，合并其他条件时沿用已核验的有限匹配和延拓证明。  
DP 检查　证明确实需要所有同列冲突使用同一个真名。任意对应并不提供这种共享名。

## 1　单共享色

有 $s\le k-1$ 行、$k=n+1\ge3$ 列，每张原表 $L_{bi}$ 有 $k$ 项。假设有一个固定名字 $p$，使
$$
       L_{bi}\cap L_{ri}\subseteq\{p\}
       \qquad(b\ne r,\ \text{任意列 } i).
$$
没有要求 $p$ 出现在每张表中，也没有限制一行内不同列的交。

**定理。** 设 $M$ 是那些原表并非全行相同、但能被某个口色字删成全行相同 $n$ 元集的行。每条这样的行恰有一个能使它失败的字 $y^b$。取
$$
     m=|M|,\qquad E_i=\{y^b_i:b\in M\}.
$$
则任意字 $x$ 若使余表 $D_{bi}=L_{bi}\setminus\{x_i\}$ 无法取得每行、每列都互异的代表，必满足
$$
        |\{x_i:x_i\notin E_i\}|\le s-m. \tag{1}
$$
覆盖所有 $k-1$ 行时，取 $r=k-m$ 即为严格缩星所需的统一判据。比如所有行在每格都含同一个 $p$，其他候选名字只在本行使用。这时相交图可以是完全图，所有行都无私格。

**单行失败。** 每张余表至少 $n$ 项，单行 Hall 失败只能是 $k$ 张余表共同等于同一 $n$ 元集 $W$。原表逐列都是 $W\sqcup\{x_i\}$。一个非常定行若有两套不同核心，则两套核心的并迫使各列原表相同，矛盾。所以非常定行的单行禁字唯一。若出现这样的失败，每列都命中标记。恒定行造成单行失败只能是常字，此时 $m<s$。两者都给出 (1)。

## 2　哪些行非用共享色不可

下面假定没有单行失败，所以每行余表的并至少 $k$ 项。对行 $b$ 记
$$
       V_i=D_{bi}\setminus\{p\}.
$$
给这行设一批可分配列 $O_b$。如果整行 $V_i$ 有互异代表，令 $O_b$ 为全部列，分给任一列都无需在该列实际使用 $p$。否则 $O_b$ 包含那些 $p\in D_{bi}$ 且其余 $k-1$ 列可以用各自 $V_j$ 取互异代表的位置 $i$。

若能给每行分配不同的列，则所有行都能完成。任一同列冲突只可能是 $p$，而各行使用 $p$ 的位置已经不同。所以失败会给出一个非空行集 $B$ 满足
$$
       S=\bigcup_{b\in B}O_b,\qquad |S|<|B|\le n .
$$

对 $b\in B$ 证明以下两点。
$$
       W_b=\bigcup_i V_i\quad\text{恰有 }n\text{ 项},\qquad
       p\in D_{bi}\ \Longrightarrow\ i\in O_b. \tag{2}
$$

若某个 $i$ 的其余列不能用 $V$ 取互异代表，由于每张 $V_j$ 至少 $n-1$ 项，这 $n$ 张表只能都等于某个 $(n-1)$ 元集。于是所有 $j\ne i$ 的 $D_{bj}$ 都是同一个含 $p$ 的 $n$ 元集。这样的 $i$ 最多一个，否则两组在某列重合，全部 $D_{bj}$ 相同且只有 $n$ 项，与没有单行失败矛盾。故若有这样的 $i$，其余 $n$ 列都属于 $O_b$，与 $|O_b|<n$ 矛盾。于是去掉任一列后都能完成 $V$ 的选择，得到第二点。整行 $V$ 不能完成，只能是并集少于 $k$ 项。它加回 $p$ 后至少有 $k$ 项，所以恰有 $n$ 项。证毕。

## 3　对每个已标记的受阻行扣回一列

每个 $b\in B$ 至少有一列的余表含 $p$，否则违背 (2) 与余表并集下界。因此 $|S|\ge1$ 且 $|B|\ge2$。

**所有 $x_i\ne p$ 的列都属于 $S$。** 否则在这样的列所有 $b\in B$ 的余表都不含 $p$，因而都包含于各自的 $W_b$。各原表有 $k$ 项，$W_b$ 只有 $n$ 项，故每行原表都含 $x_i$。这在至少两行之间造成了共同名字 $x_i\ne p$，矛盾。

置 $A_b=W_b\cup\{p\}$。每行原表 $L_{bi}$ 均包含于 $A_b\cup\{x_i\}$。有一列 $j$ 在 $S$ 外，故 $x_j=p$，从而 $L_{bj}=A_b$。

对 $b\in B\cap M$，原表并非全行相同，故存在一列 $i$ 使 $L_{bi}$ 不包含于 $A_b$。这时 $x_i$ 必在 $L_{bi}$ 内且在 $A_b$ 外，尤其 $x_i\ne p$，故 $i\in S$。$y^b$ 的单行核心包含于 $L_{bj}=A_b$，所以 $y^b_i=x_i$。这一列已经命中标记。不同的 $b$ 必须给出不同的列，否则这些行的同列原表拥有同一名字 $x_i\ne p$，矛盾。

因此未命中名字数至多为
$$
      1+|S|-|B\cap M|
          \le |B|-|B\cap M|\le s-m.
$$
第一项 1 计全部可能还未覆盖的名字 $p$。定理得证。

## 4　同一个剩余分量必须同时满足三项要求

在 $K_{k-1,k}$ 的内表中，任意两个不同行若在某列有同名就相连。各相交图分量可以分别用上面的判据、[至多一个行无私格的判据](LECC_U3_DIFF_EXCEPTION.md)、[直接邻行数判据](LECC_U3_DIFF_NEIGHBOR.md)或[分量行数判据](LECC_U3_DIFF_TRIPLES.md)。

对例外行判据，给定正在检查的行集和口色字，在其余行填充彼此、原表及口色均不相交的常定新表。故如原行集失败，整片也失败。由 `Almost.pairs`，有一列 $z$ 使每个位置 $i$ 都有一个单行禁字在 $i,z$ 同时与口色相同。补行因不含 $x_z$ 不可能作证，实际标记只需取原行集内各非常定行的禁字。未命中位置若存在，就只能由恒定行作证，故都等于 $x_z$，相应行集至少剩一行未被计入 $m$。这个论证也给出 (1)。

不同分量的实际配色不会同列冲突。把标记逐列合并，所用预算加总并按[已有的严格缩星](LECC_U3_DIFF_PRIVATE.md)接回原图。于是对固定 $k\ge16$ 的最少边坏图，任意 $K_{k-1,k}$ 副本及每份 $k$ 元内子表选择，均有**同一个**连通分量满足下列三条。

1. 有一行与本分量至少 $\lceil2k/15\rceil$ 个不同的其他行在某列相交。
2. 至少两行没有私格，即这两行各自的每一格都同本分量内另一行同列有交。
3. 至少两个不同的颜色曾引起同列跨行重叠。这两个颜色对应的列和行对都允许不同。

未证明三项中的见证行彼此相同。若某一分量有很多行且每格都有两个固定公用色，这三条完全可以同时成立，没有构成矛盾。也没有推出极小反例必须包含这样的矩形副本。

## 5　形式化

在[NEIGHBOR](LECC_U3_DIFF_NEIGHBOR.lean)后依次编译下列两个模块。命名空间共同前缀是 `U3DiffPrivate.Profile`。在正式路径使用 Lean 4.35.0，选项 `-DwarningAsError=true`。19 项 `#print axioms` 只使用 `propext`、`Classical.choice`、`Quot.sound`。

| 文件 | 检查数 | SHA-256 |
|---|---:|---|
| [EXCLUSIVE](LECC_U3_DIFF_EXCLUSIVE.lean) | 11 | `F382D0EF5E072760E0250BE9D98FAECCA68EA5887EA65A02215A85E5E98A2D7D` |
| [MIXED](LECC_U3_DIFF_MIXED.lean) | 8 | `EA9FED35633E76C3BBD356BF59B2C214B7AD969B547D7B7E7AF7F1A671A5A902` |

`Exclusive.localRule` 证明 (1)，`Mixed.nearly_rule` 处理子行集上的私格条件，`Mixed.All.uniform` 和 `Mixed.All.embedded` 给出综合标记及原图结论，`Mixed.hard_component` 推出上述三条同分量必要条件。最后一条确实使用普通 $k$ 色见证和所有严格少边实例均可解的假设。统一标记本身无需后两项。

## 6　检索

本轮查询 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)与[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)，[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)与[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)，Palomar 修订 4846。另查列表交、分离表、预着色延拓、Hall 条件和共同颜色。[Goel 同日预印本仓库](https://github.com/david44hello/paper_list_edge_colouring_two_common_colours)声称，整图每一对相邻边列表的交至多两项时能作边列表染色。它的条件同时检查每一端的所有边对。本稿只约束内片同列的跨行冲突，行内列表交可以大于二，外部也没有交数上限。两者适用范围不同，未对该预印本做独立复核。另查 [Goel 的颜色支撑](https://github.com/david44hello/paper_list_edge_colouring_colour_supports)、[局部限制](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions)、[Galvin 代码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)、Goldbach [单缺边转移](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)及[次三度条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)。OpenAlex 和部分 Crossref 被限流，zbMATH 相关请求返回 404。未在所查来源核实一般静态 LECC 已解，未完成首创性比对。
