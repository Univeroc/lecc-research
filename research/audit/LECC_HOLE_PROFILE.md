# 多条违规边共同改色时的容量不等式

2026-12-31 · 主对话 · 接[单空原任务](LECC_HOLE_JUNCTION.md)。适用一般有限无自环多重图，平行边按身份分开。本文给出一个充分条件和一个极小反例的必要条件。未证明每个待排除对象都触发充分条件。陈冯鹏宇提出总问题及对严格下降的要求，Codex 推导和形式化。

在线检查　先看完整静态表，允许重选已染边的颜色。  
核定向检查　只用普通行、低一阶列表可染性和原图中的匹配交换。  
DP 检查　同名真色在不同边可比较，两端的同名阻挡可合并。任意对应不保留这一点。

## 1　可以直接检验的条件

记 $i\sim j$ 表示不同实边有共同端点，$N(i)$ 是邻边的集合，平行邻边只数一次。$L_i$ 是原表，$M_i$ 是用来限制某些阻挡色的辅助表。选定真色 $a$。给出允许违规的边集 $S$。考虑以下候选。

* $A$ 是一份匹配。$T=\{i\in A:a\notin L_i\}$ 非空且 $T\subseteq S$。
* 对 $f\in A$ 记 $r_f=\max(0,|N(f)|-|L_f\setminus\{a\}|)$。
* 取任意请求集 $D\subseteq\{(i,b):i\in T,\ b\in L_i\}$ 和任意 $W\subseteq A$。定义

$$
\begin{aligned}
 P(D)&=\{(i,j):i\sim j,\ a\notin L_j,\ \exists(i,b)\in D,\ b\in L_j\cap M_j\},\\
 J_f(D)&=\{j\in N(f):a\in L_j,\ \exists(i,b)\in D,\
 i\ne f,\ i\sim j,\ b\in L_j\}.
\end{aligned}
$$

要求对**同一份** $(T,A)$ 同时成立

$$
 |D|\ \le\ |P(D)|+
 \left|\bigcup_{f\in A\setminus W}J_f(D)\right|
 +\sum_{f\in W}r_f. \tag{1}
$$

第一项数有方向的实边对。一条不列 $a$ 的边可同时妨碍两条违规边，不能在这里随意去重。第二项只数实边，即使两端都可能接收请求，也只能使用一次。最后一项把 $W$ 内各接收边能承担的所有请求一起计入预算。

[Lean 的 Screen](LECC_HOLE_ROW_CUT.lean)还保留[逐边版 Profile](LECC_HOLE_PROFILE.lean)。逐边版取一条 $i\in T$ 和 $X\subseteq L_i$，用 $D=\{i\}\times X$，把第一项的 $M$ 放宽为 $L$，再把后两项换为 $\sum_{f\in A\setminus\{i\}}\min(|J_f(D)|,r_f)$。由 (1) 选择 $W$ 收下容量较小的那些 $f$ 再用并集上界就能推出逐边式。形式化分别证明这两项，未依赖上述推出关系。

**普通行判据。** 给定普通正常 $k$ 边染色 $s$，精确 $k$ 元表和低一阶全称结论 $T_{k-1}$。任取一行 $S=\{i:s_i=r\}$、一种真色 $a$ 和每条边一个任意色号 $q_j$。设

$$
 M_j=\begin{cases}L_j\setminus\{a\}& a\in L_j,\\
 L_j\setminus\{q_j\}&a\notin L_j.
 \end{cases}
$$

若找不出符合 (1) 的候选，则原表可染。只需要一次成功的 $(s,r,a,q)$。三列表时 $T_2$ 已在 [PaletteBlocks](PaletteBlocks.lean) 中证明，不带开放前提。若假设一般 LECC 为假，取最小失败的 $k$，则可对每份普通分解逐行使用。不同选择下的 $(T,A)$ 允许不同。

**闭块判据。** 取同一个 [Tight](LECC_HOLE_TIGHT.lean) 极小对象。它先满足[跨表稿](LECC_HOLE_JUNCTION.md)的全部取极小条件，再在同图、同普通行、同覆盖集内按相邻有向表差之和及全表色号总和取极小。选 $b$，取非空边集 $S$，每边列 $b$ 不列 $a$，且所有相邻的列 $b$ 不列 $a$ 的边也在 $S$。若 $a<b$ 或者 $S$ 邻接一条列 $a$ 不列 $b$ 的边，把 $S$ 上的 $b$ 换为 $a$ 得 $M$。

此时存在满足 (1) 的候选，且每条 $i\in T$ 可选 $j_i\notin S$ 及 $f_i\in A\setminus\{i\}$，使 $i\sim j_i\sim f_i$ 且 $a,b\in L_{j_i}$。各 $j_i$ 互异并构成匹配。每个非空 $U\subseteq T$ 都有某个 $i\in U$ 满足 $f_i\notin U$。特别地取 $U=T$ 得至少一个接收者合法使用 $a$，在 $S$ 外。不能把每个 $f_i$ 都放到 $S$ 外。

这里 [selectTight](LECC_HOLE_TIGHT.lean) 给出对象，[Tight.solvePatch](LECC_HOLE_SHIFT.lean) 给出改表解。换色保持每个旧点的表并集大小不增。若该点原来没有 $a$，则遇到的全部 $b$ 都在 $S$ 内，$b$ 随之消失。每对相邻表的差数不增，原来同表处没有新异表，故旧覆盖集仍适用。遇到反向单列边时至少一项严格降，否则用 $a<b$ 降低色号总和。这个比较不允许任意单边改表。

## 2　保留邻色的交换

两种输入各给出一份正常赋色 $p$，只有 $S$ 内部分边可能违规，且违规时必用 $a$。普通行先全给 $a$，其余边从 $M_j$ 染。其余普通行重新编号为 $k-1$ 行，逐表缩至 $k-1$ 项，故低阶前提够用。闭块输入取改表解。

在所有如下 $(T,c)$ 中，先使 $|T|$ 最小，再使 $|A|=|c^{-1}(a)|$ 最小。

1. $T$ 包含于 $p$ 的违规集，$c$ 正常，$T$ 全用 $a$，其余边合原表。
2. $i\in T$ 且 $j\sim i$ 时必须 $c_j=p_j$。

初始赋色可用，原表无解时 $T\ne\varnothing$。此处没有对 $c$ 的其他位置强加初始表限制。保留邻色只在那些仍违规的边周围有效。

取任一由非 $a$ 色换入 $a$ 的匹配 $F$，要求 $a$ 在每条换入边的原表中。取 $R\subseteq A$ 包含所有接触 $F$ 的原 $a$ 边。若每条 $i\in R$ 都有一个 $L_i\setminus\{a\}$ 中的颜色在 $F$ 外的邻边上没出现，就可同时换入 $F$ 并让 $R$ 各取所找到的颜色。$R$ 是匹配，故互不妨碍。未改的违规边既不接触 $F$，也不接触与自己同为旧 $a$ 边的 $R$。新违规集 $T\setminus R$ 的邻色仍正确。由两个极小量得到

$$
 R\cap T=\varnothing,\qquad |R|\le |F|. \tag{2}
$$

令 $F=\varnothing$ 可见每条 $f\in A$ 的每种非 $a$ 表色都有邻边在使用。详细实现见 [Best](LECC_HOLE_FRAME.lean)、[Best.stops](LECC_HOLE_TRADE.lean) 和 [Best.fixed](LECC_HOLE_BATCH.lean)。

## 3　同色整批试换，再合并所有颜色

固定 $b$，令 $U_b$ 为所有满足下列条件的 $i\in T$。第一，$b\in L_i$。第二，凡是当前用 $b$ 且与 $i$ 相邻的边都列 $a$。若 $U_b\ne\varnothing$，则 $b\ne a$。

**整批阻挡。** 对任意非空 $U\subseteq U_b$，令 $F$ 为全部与 $U$ 相邻且用 $b$ 的边。$F$ 为允许换入的匹配。$U$ 中的每条边均可在 $F$ 改色后使用 $b$。由 (2)，至少有一个与 $F$ 相邻的 $f\in A\setminus U$，其非 $a$ 表色每种都仍有 $F$ 外的邻边占用，否则取 $R=U\cup\{f\in A:f\text{ 接触 }F\}$ 即可。选出 $i\in U$ 和 $j\in F$ 使 $i\sim j\sim f$。

**逐个分配。** 给这个 $i$ 分配 $j$，接收者为 $f$，删去 $i$ 后继续。由于 $A$ 是匹配，$j$ 最多接触其中两条边，已经被 $i,f$ 占全。故 $j$ 不接触剩余的 $U$，不会再分配。任一非空子集的最早删除者都指向该子集外。

**预留。** 如果 $b\in L_f$，看首次指定 $f$ 为接收者的那一步。整批阻挡给出 $f$ 的一条用 $b$ 的邻边，完全不接触当时的 $U$。本步和以后的连接边都接触当时的 $U$。因此这条预留边不在任何发给 $f$ 的 $b$ 色连接边中。它可以是发给别的接收者的边。见 [Best.routes](LECC_HOLE_ROUTE.lean)。

对所有真色同时作上述分配。不同颜色不会分得同一实边，因为 $c$ 是同一份赋色。固定 $f\in A$，扣掉所有发给 $f$ 的连接边后，每个 $y\in L_f\setminus\{a\}$ 仍有邻边在用。若有 $y$ 请求发到 $f$，用预留。若没有，就用 (2) 推出的固有邻色。这些见证因颜色不同而互异，所以发给 $f$ 的总请求数不超过 $r_f$。这一论证同时适用于任意需求子集。见 [Joint.reserve 和 Joint.bound](LECC_HOLE_JOINT.lean)。

**计数。** 在 $D$ 中，若 $i\notin U_b$，存在邻边 $j$ 用 $b$ 而不列 $a$。它合原表且保留 $p_j$，所以 $b\in L_j\cap M_j$。固定 $(i,j)$ 只能见证一个这样的请求。其余请求按接收者分，$W$ 内用总预算，$W$ 外用所有可能的连接边之并。即得 [Joint.cut](LECC_HOLE_CUT.lean) 的 (1)。普通行取 [rowCut 或 threeRowCut](LECC_HOLE_ROW_CUT.lean)。

对闭块，原表的 $b$ 在每个 $i\in T$ 上都可请求。用 $b$ 的邻边保留 $p$ 的颜色，故不在 $S$，又由闭性必须双列。于是 $U_b=T$，整套分配给出第 1 节的附加条件。见 [Tight.patchCut 与 Tight.rowScreen](LECC_HOLE_PATCH_CUT.lean)。有些 $T$ 可藏在单纯逐边测试无法排除的同表区，闭块版本要求它们每一条都实际接触双列边。

## 4　和逐边判据的严格区别

取四点路 $u,v,w,x$，两条边 $uv,wx$ 为第一行。$vw$ 与接在 $u,x$ 上各一条新的叶边为第二行。在四个点上各接一条新的叶边，组成第三行。第二行全给表 $\{0,1,2\}$，其余全给 $\{1,2,3\}$。固定 $a=0$，$S$ 为第一行，$M=L$，此时没有用额外删色的便利。

若 $T$ 只有一条边，以 $uv$ 为例，它的两个拒绝位置是 $u,v$ 上的第三行边。在列 $0$ 的三条边中，只有 $x$ 上那一条可能加入 $A$，但它与 $uv$ 没有共同邻边。故三个请求即失败。若 $T$ 两条全取，只能 $A=T$。这时每条违规边有两个拒绝位置，另有 $vw$ 可连到另一条违规边，后者容量恰为一。逐边版对所有子集都通过。

现在取两条边上全部六个请求，$W=\varnothing$。右侧为四个拒绝位置和唯一一条 $vw$，即 $6\le5$，矛盾。[程序](check_hole_cut.py) 对全部五组匹配候选分别检查，逐边版放过一组，(1) 全部排除，另直接找到了三行依次用 $1,0,2$ 的合法解。此树只用于比较两个固定判据，本身早有简单染法。

## 5　来源和未解部分

- [共享颜色稿 §4](../A53/LECC_COMPRESSION_SHARED_COLOUR.md) 已有整行初始赋色。[双色压缩](COLOUR_COMPRESSION.md)采用另一种极值，不把其中的任意子集改表权限搬到此处。[空位循环稿 §2](../A53/LECC_VACANCY_LOOPS.md)按第一次成为空位的时刻记账。此处用的是同一份赋色、同时被要求改成 $a$ 的一整个匹配。
- [Goldbach 分仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring) 的 SimultaneousBlockerRelease、LockedReceiverLoad、SingleListWitness、FrequencyOmissionBudget 等提供对照。此处把同一批例外边与各接收者的容量同时计数，没有调用外部项目的 Core 前提。
- 查新包括 arXiv 两拼写、临界、匹配、预染、避色及三列表，Palomar 修订 4680、GitHub 公开源码、[OMA 规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)、[Goel 色支撑稿](https://github.com/david44hello/paper_list_edge_colouring_colour_supports)、[交叉和圈稿](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/tree/4edef65eb7eff20cd71583ea46e089a5bd43a8e9)。后者要求特定交叉和圈结构。未见可直接给出一般解的证明，未复核全部文献。
- 只得到必要约束。没有证明对每个未解情形都能选到使全部匹配候选失败的行、色号及删色向量，也不能从满足 (1) 推出存在不合法的极小图。式 (2) 允许 $F$ 用不同旧色，但必须仍是一份匹配。
