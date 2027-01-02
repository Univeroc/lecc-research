# 三列表二部区域中，两条可以接收空位的外边

2026-12-31　主对话。接[单色覆盖](LECC_HOLE_MONO.md)。陈冯鹏宇提出一般证明和严格下降的要求，Codex 推导、撰写及形式化。本文证明一条重染后的外移定理，未证明一般或三列表 LECC。

在线检查　一次读入全部表和指定删边解，可以修改已定颜色。  
核定向检查　只在度不超过二的余图上逐星接回，未假定统一核定向。  
DP 检查　两端共同指向同一个实际颜色，并且同一颗星的两条内边允许互换真色。

<a id="claim"></a>
## 1　结论

沿用[单空移动及要求](LECC_HOLE_MONO.md#claim)的定义和无解前提。普通三边可染的有限无自环多重图，表长三，取一份真实单空解 $(e,c)$，$S$ 是同一轨道中空过的实边集，$K$ 是扣除固定外色后的剩余表。设 $S$ 二部，某色 $a$ 有一组始终不能一起实现的要求。按[大岸等价判据](LECC_HOLE_BANKTEST.lean)也可直接代入以下静态条件。

- $S$ 两岸为 $U,V$，$|U|=|V|+1$。
- $u\in U$ 在原图满度，所有接它的内部边同表 $F_u$，$a\in F_u$，外边颜色都在 $F_u\setminus\{a\}$ 中。

另加一个条件，**每个 $v\in V$ 在 $S$ 内度数都是三。**

**外移定理。** 对任意普通三行分解，至少有两条不同行的外边可分别这样接收空位。对每条这样的 $j$，从起点先走到一个状态 $(i,d)$，其中 $i$ 和 $j$ 相邻。保持空边 $i$，保持全部外边颜色以及内部 $a$ 匹配逐边不变，在区域内重新取色得到另一份真实单空解 $(i,s)$。这时可以用唯一供色的一步，把 $j$ 的固定色给 $i$，空出 $j$。此步后原内部 $a$ 匹配仍完全不变。

两个出口分别取证。内部重染时没有要求经过的中间步骤都属于最初的单空轨道。事实上若可全用原移动，就与 $j\notin S$ 矛盾。最后保住的 $a$ 匹配是到达 $(i,d)$ 时的那一份，不要求是初始 $(e,c)$ 的匹配。外移后仍有一个空位。

[总声明](LECC_HOLE_SHOREROWS.lean) · [外移量词](LECC_HOLE_SHORETWO.lean) · [保留两端](LECC_HOLE_STRIPGUARD.lean)

## 2　两条路端的计数和保留

先证一个局部引理。二部多重图 $R$ 的左右两岸度数均至多二，同一个左点上的边具有相同的表，已有一份合法解 $d$。固定颜色 $t$。称度不超过一的右点为被迫点，如果每一份合法解都在该点用 $t$。

**计数。** 任意一组被迫点的个数不超过 $d$ 中使用 $t$ 的单边左点数。

取组内右点 $v$，唯一边 $i=xv$ 有 $d_i=t$。若 $x$ 只有一条边，删掉它，任何剩余解都能原样接回，其他被迫点保留，左边的单边点也少一个。若 $x$ 的另一条边是 $h=xw$，有 $w\ne v$。记 $b=d_h\ne t$。删掉 $x$ 的两条边后，$w$ 成为被迫点。否则在 $i,h$ 上依次用 $b,t$ 就能让 $v$ 避开 $t$。所以每份剩余解都能按 $t,b$ 原样接回。$w$ 原来不在组内，因为 $d_h\ne t$。现在用 $w$ 代替 $v$，其他被迫点不变。删的是整颗左星，不会产生其他单边左点。归纳即得。

**保留。** 设 $v,w$ 是不同的度不超过一的右点，$d$ 在 $w$ 用 $t$。若另有一份解使 $v$ 避开 $t$，就有一份解既使 $v$ 避开 $t$ 又在 $w$ 保留原 $t$。

若 $d$ 已避开，直接取它。否则仍记 $i=xv$。若 $x$ 单边，照另一解只改 $i$。若 $x$ 另有 $h=xy$，原色 $b\ne t$，则 $y\ne w$。另一解在这两条边上若用了第三个颜色，只改 $i$ 为这个颜色即可。否则它把 $t,b$ 对调。删去这两条边，另一解在 $y$ 避开 $t$，原解在 $w$ 仍用 $t$，两端度数不超过一。归纳取兼具两性质的解，再给 $i,h$ 依次用 $b,t$。这证明能同时保留，不能只分别证明两端各有解。

[度数及星](LECC_HOLE_STRIPE.lean) · [删单边星](LECC_HOLE_STRIPEND.lean) · [删双边星](LECC_HOLE_STRIPPAIR.lean) · [计数](LECC_HOLE_STRIPCOUNT.lean) · [保留](LECC_HOLE_STRIPGUARD.lean)

## 3　三个外接点

每个大岸点至少接两条内边，因为空其中一条时还有另一条在这一端供色。于是从两岸分别数内部边，得
$$
 \sum_{u\in U}(3-d_S(u))=3|U|-3|V|=3.
$$
大岸恰有三个内部度二的点，称为外接点，各有唯一一条外边。任意普通行在大岸至少有一条外边，否则内部匹配覆盖大岸。于是三个外接点给出的外边恰好每行一条，三条实边不同。这里小岸没有外边，因此它们都是割边集里的边。

对外接点 $u$，记它的外边为 $j$，固定真色为 $t_u=c_j$，$F_u=\{a,t_u,b_u\}$。在每一份可达解中，$u$ 总有一条内部边用 $b_u$。当它接空边时另一条内边就用 $b_u$，由[大岸不变量](LECC_HOLE_BANKLIST.lean)知这一个非 $a$ 内色在整个轨道不变。总有 $b_u\ne t_u$。

[三点计数](LECC_HOLE_SHORE.lean) · [固定内色](LECC_HOLE_SHORECOIN.lean)

## 4　同一张余图同时控制两个入口

取一份可达解 $(i,d)$，空边 $i=uv$，$u$ 是外接点。其另一条内边记为 $f=uw$，用 $b_u$。从 $u$ 端有一条不接 $v$ 的内部供色边，只能是 $f$。所以 $v\ne w$，移一步就能改为空 $f$。

从 $S$ 中删去 $i,f$ 和当前内部 $a$ 匹配，得 $R$。在 $R$ 上只准用 $K_h\setminus\{a\}$。上一步前后 $R$ 不变。每个小岸点原来有一条内部 $a$ 边，大岸除 $u$ 外也如此，故剩余最大度至多二。左岸取 $U$。小岸没有固定外色，因此 $R$ 在同一左点上各边的表相同。$v,w$ 在 $R$ 内度至多一。

当 $i$ 为空时，$j$ 的色 $t_u$ 必在 $v$ 端被另一条边重复阻挡，否则 $j$ 可达。阻挡边在 $R$ 中。当 $f$ 为空时同理，由于 $R$ 上的颜色没变，$d$ 在 $v,w$ 两点都用 $t_u$。

现在若 $R$ 有一份解使 $v$ 避开 $t_u$，用第 2 节保留 $w$ 的 $t_u$。接回全部 $a$ 边，保持 $f$ 上的 $b_u$ 和所有外边的色。$w$ 处无冲突正因为这里保留了 $t_u\ne b_u$。其余位置安全由剩余表及删去的 $a$ 保证。此时 $j$ 是 $i$ 唯一的 $t_u$ 阻挡边，实际移一步即可。交换两个入口同样成立。

所以若外边 $j$ 不能这样外移，$v,w$ 在 $R$ 内都是被迫点。由计数引理，至少两个不同的单边左点用 $t_u$。$u$ 在 $R$ 无边，其他左点只删了各自的 $a$ 边，所以这两个点恰为另外两个外接点 $x,y$。因此
$$
 b_x=b_y=t_u.
$$
若 $x$ 也不能外移，则 $b_u=b_y=t_x$，于是 $b_x=t_x$，矛盾。最多一个外接点失败，结合三行计数即得定理。

[两入口](LECC_HOLE_SHORESTART.lean) · [同一张余图](LECC_HOLE_SHOREBAND.lean) · [接回](LECC_HOLE_SHOREJOIN.lean) · [另外两个内色](LECC_HOLE_SHOREFORCE.lean) · [至少两点](LECC_HOLE_SHORETWO.lean) · [不同行](LECC_HOLE_SHOREROWS.lean)

<a id="limit"></a>
## 5　未覆盖范围和查新

小岸即使只有一个内部度二点，本证明也不能照搬。那时右端固定色可使同一左星的剩余表不同，外接点计数也会变化。未证明只靠原来的唯一供色移动可以出界，未排除所有二部可达区域。这个定理给出内部重染后可用的新位置，没有得到直接消去最后空位或严格缩图的结论。

本轮重查两种拼写的一般猜想、arXiv 的预染、Kempe 交换、二部重排、匹配重构、拉丁方和多步链，Palomar 两拼写及近期条目修订 4680。GitHub 目录请求限流，直接取到的 [Goldbach 分仓](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring) 23 份文件与前轮一致，并查 Goel 三份稿件、G8、OMA 及两份局部条件。[Hong 与 Miklós 引理 2.1 和定理 3.1](https://arxiv.org/abs/2103.11990)涉及普通二部染色及交替走法，[列表 Kempe 等价](https://arxiv.org/abs/2211.16728)有图与列表度数限制，[多步 Vizing 链](https://arxiv.org/abs/2210.07363)涉及额外颜色。未找到可直接调用的一般静态解或本稿指定保留结论。未独立复核外部稿件。

**Lean。** 命名空间 LECC.Hole.Stripe。PathData.count、PathData.guard 证明第 2 节，Shore.three、Shore.coinUnique、Start.swap、Start.otherBlock、Start.reopen、Shore.sameOthers 负责还原。Shore.two、Shore.available 给出至少两个外接点。outwardPair 给出两条不同行的外边，Outward 写明重染与最后一步。静态大岸条件通过[BankTest.short](LECC_HOLE_BANKTEST.lean)得到 Shortage。沿用[单色覆盖的编译顺序](LECC_HOLE_MONO.md#limit)，在其后添加以下模块，仍用 Lean 4.35.0、Mathlib v4.35.0 及警告视错。

```text
LECC_HOLE_STRIPE
LECC_HOLE_STRIPEND
LECC_HOLE_STRIPPAIR
LECC_HOLE_STRIPCOUNT
LECC_HOLE_STRIPGUARD
LECC_HOLE_SHORE
LECC_HOLE_SHORECOIN
LECC_HOLE_SHORESTART
LECC_HOLE_SHOREBAND
LECC_HOLE_SHOREJOIN
LECC_HOLE_SHOREFORCE
LECC_HOLE_SHORETWO
LECC_HOLE_SHOREROWS
```
