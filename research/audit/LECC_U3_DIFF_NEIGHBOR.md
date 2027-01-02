# 统一口色标记只需限制每行的直接邻行数

2027-01-01。接[多行余表判据](LECC_U3_DIFF_TRIPLES.md)及[它的 Lean 核验](LECC_U3_DIFF_PROFILE_CHECK.md)。本稿把「相交图每个连通分量小」放宽为「相交图最大度小」，允许相交图连通且每个名字都与另一行共享。证明和原图归约见 [LECC_U3_DIFF_NEIGHBOR.lean](LECC_U3_DIFF_NEIGHBOR.lean)。

在线检查　预先读取整套真实原表并选定标记，之后才处理任意口色。  
核定向检查　只用原有 Hall 和计数，不对相交图可定向性作额外假设。  
DP 检查　第三行是否能挡住一个名字由同名在同一列的出现决定，任意对应无法直接代入。

## 1　适用范围

设有 $s\le k-1$ 行和 $k$ 列。给每格一个表。两个不同行 $b,r$ 相邻，当且仅当存在某列 $i$ 使它们在该列的表有交。行 $b$ 的度 $d_b$ 计算不同邻行的数目。一对行在许多列有交也只算一次。记最大度为 $\Delta$。

**余表定理。** 若每张余表 $D_{bi}$ 至少有 $k-1$ 项，行相交图的最大度至多 $d$，且
$$
        d\ge1,\qquad 2k>15d,
$$
则余表有解等价于对所有非空行集 $B$ 和逐行 $(k-1)$ 元核心 $W_b$ 均有
$$
       |B|\le \sum_i\left|\bigcup_{b\in B}(D_{bi}\setminus W_b)\right|. \tag{1}
$$
有解仍指每格取一个表内名字，每行及每列各自互异。

**统一标记定理。** 若每张原表 $L_{bi}$ 恰有 $k$ 项，且
$$
        k\ge16,\qquad 2k>15\Delta ,
$$
则有只依赖原表的整数 $0\le m\le s$ 和逐列至多 $m$ 个标记 $E_i$，使任何口色字 $x$ 造成的余表 $L_{bi}\setminus\{x_i\}$ 若无解，必有
$$
        |\{x_i:x_i\notin E_i\}|\le s-m . \tag{2}
$$

**极小反例。** 固定 $k\ge16$，对有普通 $k$ 边染色的无圈多重图按边数取最小列表失败实例。若有一个 $K_{k-1,k}$ 副本，则不管怎样在它上面选择每格 $k$ 项的内子表，总有一行与至少 $\lceil 2k/15\rceil$ 个不同的其他行在某列有交。每个邻行可在不同的列与它相交。

例如 $k=16$，把 15 行首尾成环。对环上每条边和每列分别取 8 个名字，所有这些组互不相交。在每格给该行所接两条环边在本列的两组名字。相交图是一个 15 环，所有格内的每个名字都被另一行使用，没有私格。旧的分量规模条件不适用，新的最大度为 2，满足 $30<32$。例子只用于比较两项条件的覆盖范围。

## 2　余表证明的修改

原稿 §2 中用高频阈值 $5d+1$，预选数为 $t=\max(0,k-|H_b|)$，超过 $3d$ 时先不预选。每个有 $t=1$ 的行仍由 (1) 得一份不同的列、名字对。后来一行只需避开与本行相邻的行。已经选定的非邻行没有任何列能发生冲突。由此直接得到原论证用到的全部上界。

* 按预选数非降顺序处理 $2\le t\le3d$ 的行时，能干扰它的先前预选对至多有 $td$ 个。
* 补完一行时，每列能挡住它的名字至多 $d$ 个，同一个名字最多在 $d$ 列被挡住。

因此沿用[预选与补完的计数](LECC_U3_DIFF_PROFILE_CHECK.md)即可得到充分性。必要性与度数无关。删除口色不会产生新的相交关系，故原表满足最大度约束时余表也满足。

## 3　各个候选共同使用一套参考集

取
$$
       d=\left\lfloor (2k-1)/15\right\rfloor .
$$
有 $d\ge2$、$k\ge 7d+2$、$\Delta\le d$。沿用原稿 §3 的候选。候选 $(B,W)$ 的例外列数小于 $|B|$。因 $|B|\le k-1$，总有非例外列，所有行在这一列有同一个额外名字。故 **$B$ 是相交图中的团**。特别地，给定行 $b$，所有含它的候选都完全包含在 $b$ 及其邻行组成的闭邻域 $S_b$ 内，$|S_b|\le d+1$。

于是每条可变行直接使用原稿的局部证明。存在一个 $k$ 元参考集 $P_b$，任何涉及该行的候选都能在这行写成 $W_b=P_b\setminus\{a\}$，并且在这个候选中的每一行 $r$，都有
$$
    |\{i:L_{ri}\setminus W_r\ne\{a\}\}|\le 2d.  \tag{3}
$$

困难只剩固定行之间的长链。一条链可以经过任意大的相交分量，不能直接把原来的行数换成度数。以下给出所需的局部论证。

给每条固定行 $r$ 选其唯一的 $W_r$，无候选的行随意补足。只把全固定候选作为超边。对名字 $a$ 记
$$
       f(r)=|\{i:L_{ri}\setminus W_r\ne\{a\}\}|.
$$
同一超边 $B$ 的两行，$f$ 的差最多为例外列数，因而小于 $|B|$ 且至多为 $d$。

假设某固定行 $b$ 有 $f(b)\le 2d$。先只沿完全位于 $S_b$ 内的超边扩张，得到从 $b$ 可达的行集 $T$。由[逐层计数](LECC_U3_DIFF_PROFILE_CHECK.md)中的 `Flood.reach_bound`，每个 $r\in T$ 满足
$$
       f(r)+1\le f(b)+2|S_b|,\qquad f(r)\le4d+1 .
$$
现在考虑任意与 $T$ 相交的全固定超边 $B$。每个 $y\in B$ 都有 $f(y)\le5d+1$，所以
$$
       f(y)+f(b)\le7d+1<k.
$$
从而有一列 $y$ 与 $b$ 都列有同一额外名字 $a$，故 $y\in S_b$。整个 $B$ 都在 $S_b$ 内，不能离开 $T$。这说明 $T$ 在全固定超图里已经闭合，整个可达集都服从原来的局部界。

因此，若同一固定分量中两行分别对 $a,a'$ 满足 (3)，把 $a$ 的界传到另一行后，两个失配数和仍小于 $k$，迫使 $a=a'$。分量内各行至少有一列额外名等于 $a$，故 $a$ 不在各自的核心中，可以补成 $P_r=W_r\cup\{a\}$。若全分量无任何满足 (3) 的名字，就统一补一个从未出现的新名。凡与可变行同处候选的固定行都满足 (3)，因此选择也和混合候选相容。

至此所有失败见证都已归一到同一批 $P_b$。原稿 §4–§5 的匹配计数和递归选标记并不要求 $s$ 小，直接给出 (2)。当 $s=k-1$，取 $r=k-m$ 即得整片延拓，按[原有缩星](LECC_U3_DIFF_PRIVATE.md)在保留实际口表的情况下严格减少 $k(k-1)$ 条实边。

## 4　Lean 核验与边界

[NEIGHBOR](LECC_U3_DIFF_NEIGHBOR.lean) 导入 [COMPONENT](LECC_U3_DIFF_COMPONENT.lean)。全部声明在 `U3DiffPrivate.Profile.Neighbor` 下。

| 声明 | 内容 |
|---|---|
| `adjacent` | 度数恰好计不同的其他相交行 |
| `characterize` | 余表定理的充分及必要两方向 |
| `raw` | 任意失败口色给出式 (1) 的严格反向不等式 |
| `reached`、`normalized` | 经过任意长度的固定行链都能沿用一套参考集 |
| `localRule` | 任意行子集的式 (2)，输入 $d\ge2$、$2k>15d$ 和最大度上界 |
| `bounded`、`uniform` | 取上文的整数 $d$，从实际各行度数得到整片统一判据 |
| `embedded`、`large_degree` | 在普通色见证和所有严格少边实例均可解的假设下作原图归约，推出极小反例的必要条件 |

正式路径用 Lean 4.35.0 和 `-DwarningAsError=true` 编译通过。17 项 `#print axioms` 均只有 `propext`、`Classical.choice`、`Quot.sound`。源码 SHA-256 为 `C0A2E3B6F21CA560C261FA74CD2647EE4B92D79086E77D7D3F0FB80C8CB220AC`。

尚未排除高度行。特别地，一种名字同时列在所有行的同一列时，行相交图已经是完全图。这项结果没有保证极小坏图含有副本，也没有解决一般静态 LECC。

## 5　检索

本轮查询 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)和[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)，[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)和[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)，Palomar 修订 4842。检索局部颜色度、稀疏相交、完全二部图 Hall 参数、预着色星延拓。所查 [Vu 猜想的特殊情形](https://arxiv.org/abs/2109.11438) 是渐近结论，[新无限族](https://arxiv.org/abs/2608.22895)针对特定完全图。[Cropper 与 Hilton](https://doi.org/10.1002/jgt.10063)的论文本轮只能复核书目，不能据此宣称本稿是第一次研究此类 Hall 参数。另查 [Galvin 代码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)、[Goel 预印本仓库](https://github.com/david44hello/paper_list_edge_colouring_repeated_triples)、Goldbach [单缺边转移](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)及[次三度条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)。OpenAlex 和部分 Crossref 请求受限流，zbMATH 相关搜索返回 404。未从所查来源核实一般猜想已经解决。此次未完成对本定理的独立文献首创性核验。
