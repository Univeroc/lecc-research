# 同一单空轨道中，一个颜色能否覆盖一组点

2026-12-31　主对话，接[可达区域和两行](LECC_HOLE_LEAVE.md)。陈冯鹏宇提出一般证明及须检验实际下降的要求，Codex 推导、撰写与形式化。一般 LECC 和三列表 LECC 仍未证明。

在线检查　取定全部原表和一份真实删边解，允许撤回已用色。  
核定向检查　只对一个真色比较普通匹配与真实单空状态，没有假定共同核定向。  
DP 检查　同一颜色从一条实边传到另一条，两端名称一致。任意局部配对不保此性质。

<a id="claim"></a>
## 1　问题和结论

有限无自环多重图 $G$ 可普通正常 $k$ 边染色，每张原表 $L_i$ 恰有 $k$ 个真色，假设没有完整列表解。选定一份只空边 $e$ 的正常列表解 $c$。当前空边 $i$ 若有一个表色只被一条邻边 $j$ 占用，便把它移给 $i$ 并擦去 $j$。每条平行边有独立身份。记可达的所有单空状态为 $\mathcal O$，空过的边构成 $S$。下文说 $S$ 的顶点时只数这些边的端点。外边指不在 $S$ 的实边，允许两端仍在 $V(S)$ 内。其色固定，$C_u$ 记点 $u$ 处外边用色集，$K_{uv}=L_{uv}\setminus(C_u\cup C_v)$，平行边各算各的表。

固定真色 $a$。点集 $P$ 满足以下要求才进入比较。

> 对每一份可达状态和每一个 $u\in P$，只要空边不接 $u$，就有一条接 $u$ 的 **内部** 已染边使用 $a$。

这称为对 $a$ 的要求。可以只用局部数据选 $P$。在 $u$ 处固定外边的颜色，给内部各边从各自 $K$ 取互异代表。若每次都在内部用到 $a$，就将 $u$ 收入 $P_a^*$。每个星至少有一种选择，见第 2 节。$P_a^*$ 是一种合法的要求集，无需它等于轨道允许的最大要求集。

**实现** 指有同一份可达状态，其内部 $a$ 边覆盖了全部 $P$，连空边的端点也按要求算。仍允许有一条空边。我们证明以下断言。

1. 在任意 $S$ 上，若有一步跨过两张不同的表，则在这一步的出发状态，除所传颜色以外，其他所有颜色的要求同时实现。反向亦然。同一轨道的跨表步骤若传过两种不同颜色，则每个颜色都可分别实现。若 $|V(S)|$ 为偶数，即使没有跨表，也能逐色分别实现。
2. 若一个要求集始终无法实现，则每个 $K_i$ 都含 $a$。在每份状态中，内部 $a$ 边都构成覆盖 $V(S)$ 除恰一个点外所有点的匹配。唯一漏点 $u$ 属于 $P$ 且接空边 $i$。在原图中 $d_G(u)=k$，其余边此时用遍 $L_i\setminus\{a\}$。
3. **若 $S$ 二部，对每个合法的 $a,P$，以下三件事等价。**

   - 该要求可在 $\mathcal O$ 内实现。
   - $S$ 有一份覆盖 $P$ 的匹配，每条所选边的 $K_i$ 都含 $a$。
   - $S$ 有任意一份覆盖 $P$ 的普通匹配，完全不检查颜色。

   第三条只保证存在一个状态，不能指定用哪一份匹配。不同颜色的实现状态可以不同。
4. **二部情形的静态判据。** 下列三种失败描述等价。

   - 存在一个合法的 $a$ 要求集，不能在 $\mathcal O$ 内实现。
   - 只用 $K_i$ 含 $a$ 的边，找不到一份匹配覆盖 $P_a^*$。
   - $S$ 有二分 $U,V$，$|U|=|V|+1$。对每个 $u\in U$，有 $d_G(u)=k$，接到 $u$ 的所有内部边原表相同，记为 $F_u$，且 $a\in F_u,\ C_u\subseteq F_u\setminus\{a\}$。

   一旦发生，$\bigcap_{i\in S}K_i=\{a\}$。任意指定 $u\in U$，都可以到达只漏它的内部 $a$ 匹配。对任一普通 $k$ 边染色，每行有一条接大岸的外边。

[要求和单步](LECC_HOLE_REQUEST.lean) · [跨表](LECC_HOLE_SWITCHCOLOR.lean) · [唯一漏点](LECC_HOLE_EXPOSED.lean) · [奇偶](LECC_HOLE_MONO.lean) · [两岸](LECC_HOLE_BANK.lean) · [大岸的列表](LECC_HOLE_BANKLIST.lean) · [普通匹配与实现](LECC_HOLE_BANKCOVER.lean) · [局部要求](LECC_HOLE_STATICSTAR.lean) · [等价判据](LECC_HOLE_BANKTEST.lean) · [外边](LECC_HOLE_BANKROWS.lean)

## 2　只用一次移动就能读出的限制

在状态 $(i,d)$，记 $R_u$ 为点 $u$ 除空边以外的所有实边当前用色，含固定外边。空边 $i=uv$ 在 $u$ 一端有表色没用，因为 $|R_u|\le k-1$。每一个这样的色在 $v$ 端都恰有一条邻边使用，否则直接补完或违反正常性。使用它的边不接 $u$，可以移步，因此在 $S$ 内。这也说明每点都有一份空边不接它的可达状态，故局部取代表从不需要使用空集上的全称断言。

若要求点 $u$ 缺内部 $a$，它必接空边。任何使空边离开 $u$ 的一步都只能传 $a$，因为该点将恢复，且只有原空边可能补上 $a$。由上一段，每个 $L_i\setminus R_u$ 的成员都能这样移动。因此
$$
 L_i\setminus R_u=\{a\},\qquad R_u=L_i\setminus\{a\},\qquad d_G(u)=k.
$$
所以 $a$ 在 $v$ 端由内部边使用，在 $u$ 连外边也没用，且 $a\in K_i$。特别地，$v$ 不会同时缺内部 $a$。

设下一步从 $j$ 传了其他颜色。该步必须仍让空边接 $u$，点 $u$ 仍缺 $a$，$R_u$ 原样不变。新空边也有 $L_j=R_u\cup\{a\}$，故 $L_i=L_j$。取逆否即得第 1 条的跨表断言。这里没有假定某个要求在整条轨道失败。只要它在当前状态失败即可。

## 3　为什么每个点都算进了近完美匹配

现在假设每个状态都有要求点缺内部 $a$。第 2 节给出空边两端恰有一个漏点，也给出 $a$ 在每条可达边的剩余表中。还要排除空边以外的非要求点也漏掉。

设点 $x\in V(S)$ 不接当前空边且缺内部 $a$。只要空位没接触它，它就不能获得 $a$。考虑首次接触它的那一步，原空边不接 $x$，供色边 $j$ 接 $x$，传的一定不是 $a$。原来的要求漏点 $u$ 因此仍是新空边的一个端点，且仍缺 $a$。新空边另一头 $x$ 也缺 $a$，违反第 2 节。每一步可逆，故可从当前状态到达区域中任意一条边作为空边，首次接触一定存在。这证明第 2 条。由无自环和正常性，$|V(S)|=2|M_a|+1$，其中 $M_a$ 是当前内部 $a$ 边集。

## 4　二部情形为何不必预先检查匹配的颜色

若 $S$ 二部且要求始终失败，内部 $a$ 匹配的每条边在两岸各盖一点。由第 3 节，两岸只差一个点，漏点必在大岸 $U$。每个大岸点都接过空边，故全体 $U$ 都在 $P$ 内，并且每个点都能成为唯一漏点。任何普通匹配都不可能覆盖 $U$。反过来，一份实现状态直接给出使用 $K$ 许可边的匹配，忘掉颜色就是普通匹配。第 3 条得证。

每个大岸点 $u$ 的集合 $R_u\cup\{a\}$ 在整条轨道中不变。若传 $a$，这显然成立。若传其他颜色，漏点在大岸且同时接两条边，只有这一个大岸点参与，原色仍在它这里。于是每次某条接 $u$ 的边空着，原表都是同一集合 $F_u=R_u\cup\{a\}$。再用第 2 节得到满度和外色条件。

反过来，若第 4 条最后一项成立，固定外边后对大岸星取任何合法代表。原图满度，全部 $k$ 个互异色都在 $F_u$ 中，必用遍 $F_u$。外边不用 $a$，所以每个大岸点都属于 $P_a^*$。一份匹配不可能覆盖大岸，故要求无法实现。这里各点的 $F_u$ 可以不同。

若另一真色 $b$ 也在全部 $K_i$ 内，则每个大岸星同样强制内部使用 $b$。任何一次空边在大岸的端点都会同时缺 $a,b$，这是第 2 节已排除的。故共同剩余色只有一个。

## 5　普通行和外色

在任意一份普通 $k$ 边染色里，每个满度点都用遍全部行。若某一行在大岸上没有外边，它就用内部匹配覆盖大岸，矛盾。因此至少有 $k$ 条不同的外边接大岸。设其中一条 $j$ 在 $u\in U$ 用固定色 $t$。每当内部 $i=uv$ 为空，$t\in L_i$ 且 $j$ 在阻挡。若它是唯一阻挡，空位可移到 $j$，矛盾。因此 $v$ 端有另一条不同于 $i,j$ 的边也用 $t$。这条重复边可以是外边。

<a id="limit"></a>
## 6　范围和核对

本稿中 $S$ 取自同一份真实单空解，不能先任选一张二部图和任意短表，再套用本判据。要求只管一个颜色在顶点上有没有出现。若无这种亏缺，仍需处理多色在同一份解中的相容性以及消除最后空位。若有亏缺，证出的是固定外色下的限制，还需要排除其发生或有效改变外色。未证明所有二部可达区域都能补完。

[查新记录](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)和[英式检索](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)另查匹配覆盖、预染延拓、Gallai–Edmonds、Tutte–Berge、因子临界、缺色和重染。Palomar [美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)及[英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)修订 4680，核对 GitHub、[Goldbach 分仓](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring) 23 份直接源码与本地版本相同，另查 Goel 的交叉与圈、色支撑与局部限制三份稿件及 [G8](https://github.com/truth-mines/online-list-edge-colouring-counterexample) 的结论。G8 否定在线加强。 [Yokoi 的定理 1.2](https://arxiv.org/abs/1707.05417)所述二部局部界要求每边列表至少有两端度的最大值，不能忽略固定外色造成的删项。[McDonald 的定理 3](https://arxiv.org/abs/1508.01820)涉及 Galvin 定向，本文没有推得这种定向。未发现可直接填补所余缺口的一般静态解。未复核所有外部证明。

**Lean。** 命名空间 LECC.Hole。Request.crossHit 对一步跨表的出发状态直接给出每个其他颜色的覆盖，Shortage.unique、Shortage.allButOne、Shortage.odd、Instance.evenServed 对应一般区域。Instance.realise、Instance.realiseColor 为普通匹配、带色匹配与实现的等价。Instance.bankTest、Instance.staticTest 为两种失败与大岸判据的等价。Shortage.sole、Shortage.moveTo、Shortage.rowOutside、Shortage.repeatOutside 分别给出唯一共同剩余色、任意大岸漏点、每行的外边和重复阻挡。每行外边按行号取不同实边的计数是直接推论。

按[一般规格](GeneralListEdgeColoringSpec.lean)编译，Lean 4.35.0，Mathlib v4.35.0。将空输出目录及预编译依赖目录加到 LEAN_PATH 中，在本目录顺次运行 `lean -DwarningAsError=true -o <输出目录>/<模块名>.olean <模块名>.lean`。

```text
GeneralListEdgeColoringSpec
LocalStar
PaletteBlocks
LECC_STAR_PORTS
LECC_LOCKED_PAIR
LECC_HOLE_RIMS
LECC_HOLE_ORBIT
LECC_HOLE_EXIT
LECC_HOLE_FORK
LECC_HOLE_JUNCTION
LECC_HOLE_COLLISION
LECC_HOLE_CROSS
LECC_HOLE_LEAST
LECC_HOLE_SPACE
LECC_HOLE_LANES
LECC_HOLE_WALL
LECC_HOLE_STRAND
LECC_HOLE_TRACE
LECC_HOLE_RETURN
LECC_HOLE_CROSSING
LECC_HOLE_FIXED
LECC_HOLE_OPPOSITE
LECC_HOLE_PARTNER
LECC_HOLE_UNIQUE
LECC_HOLE_SURPLUS
LECC_HOLE_TWIN
LECC_HOLE_PARALLEL
LECC_HOLE_LEAVE
LECC_HOLE_REBASE
LECC_HOLE_UNIVERSAL
LECC_HOLE_FIRST
LECC_HOLE_REQUEST
LECC_HOLE_SWITCHCOLOR
LECC_HOLE_EXPOSED
LECC_HOLE_MONO
LECC_HOLE_BANK
LECC_HOLE_BANKLIST
LECC_HOLE_BANKCOVER
LECC_HOLE_STATICSTAR
LECC_HOLE_BANKTEST
LECC_HOLE_BANKROWS
```
