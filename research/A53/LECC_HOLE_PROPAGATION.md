# 从一条固定边出发，空边能移动到哪里

2026-12-26　列表边染色猜想 A 组一般目标　基线 `3b4020b`　内部证明稿

**本轮结论。** 在一次只能移动一条空边的规则下，若全图确实无解，从缺度点旁出发，空边可达区域里的每个圈都必须经过下文定义的受阻点。三列表时，受阻点一定紧挨另一个三度点。只要找到一个避开这些点的圈，就能推出存在全图解。区域可以依赖初始解。此结论仍允许有受阻点的区域，一般 LECC 和三正则特例均未闭合。

| 定位 | 范围 |
|---|---|
| 目标 | 所有有限无自环多重图，给普通 $k$ 边染色和逐边静态 $k$ 表 |
| 已有 | `A53/P0_FIRST_OBSTRUCTION.md` §7.12 的三色单空边移动和同表奇圈判别。`A53/LECC_LOCAL_STAR.md` §4 的指定臂归约 |
| 缺口 | 一条边的颜色能否在另一份完整解里改变。遇到分支，沿圈指定转弯和返回换色都需要证明 |
| 新用途 | 任意 $k$ 下给出局部转弯规则，证明未受阻部分为森林。消去只有互不相邻三度分支的情形 |
| 停止 | 受阻点确实会使转弯失败。尚无利用普通分解绕过所有这类点的通用步骤 |

**在线**　先选取整套静态表的一份删边解，再同时保存并比较两份移动中的解。在线到色时不能回收已用的颜色作这种移动。

**核定向**　移动由当前唯一的同色阻挡边决定。一处能转向另一处的依据是实际可供颜色的集合，不要求线图存在核完美定向。

**DP**　两端的同一个色名用于判定是否唯一、调换两边及交叉补回。对应允许扭转时，特别是绕偶圈后，“同一对色”不再保证交替赋色可行。

## 1　先说这对 LECC 有什么用

记 $T_k$ 为对任意有普通 $k$ 边染色的有限无自环多重图，每条边一张恰有 $k$ 个不同色名的表，总有正常列表解。普通色可以有空行，表长更长时先缩表。$k\le2$ 已有 `PaletteBlocks.smallDegree`。下文 $k\ge3$。

**定理 1，候选 B / V1。** 若 $T_k$ 失败，可以只看一张连通、简单、无三角形的坏图 $G$，仍有普通 $k$ 色见证，每点关联表并集至多 $\lfloor k^2/2\rfloor$。它有一个度数小于 $k$ 的顶点 $p$，删任何一条边都可染。任选 $e\ni p$，任选一份 $G-e$ 的完整列表解。把 $e$ 当作唯一未染的边，按第 2 节移动，构成可达子图 $H$ 和受阻点集 $S$。则

$$
H\text{ 连通},\qquad \delta(H)\ge2,\qquad H-S\text{ 是森林}.
$$

这些限制对每个这样的起点分别成立。$k=3$ 时 $H$ 至少有四个三度点，至少有一条边的两端都是三度点。更精确地，若 $b$ 是 $H$ 的三度点数，$H$ 中这类边有 $m$ 条，则

$$
2m\ \ge\ |S|\ \ge\ \left\lceil\frac{b+2}{4}\right\rceil .
$$

**与固定边的关系。** 给 $e$ 的表删去任一项，换入只在这里使用的全新色 $x$。现在有解，把 $G-e$ 的解加上 $e=x$ 即可。每份新解都必须用 $e=x$，否则直接得到原坏图的解。将原表放回、暂时擦掉 $e$，就能用下文的传播判据。能给原表补回一份完整解即反驳原坏图假设。若解在 $e$ 上恰好用了被删去的项，它不一定是新表上的换色解。这两套列表不混用。

**也能直接用于上一轮的同一套表。** 在 `LECC_LOCAL_STAR.md` §4 的三列表余图 $Y$ 上，若三条指定臂逐条固定且彼此异色，则给缺边 $uw$ 配三臂共同表 $P$，得到无解图 $G=Y+uw$。此时 $u$ 度二。从任何 $Y$ 解开始，若第 2 节的区域含避开 $S$ 的圈，第 4 节就给出矛盾。实际上，存在 $G$ 解时，把 $uw$ 擦掉便得到**原来那套** $Y$ 表的一份新解。由于 $uw$ 所用的色必须在两端同时空出，原来的三臂至少一条改变。取上轮距离下界至少三时，第 5 节的四分支下界也适用。一般 $k$ 的单独归约在第 6 节给出。

## 2　移动、可达区域与受阻点

固定一张简单图 $G$，最大度数至多 $k$。以下局部论证只需要度数上界。为反证，假设不存在全图解，但有一份只空一边的正常列表部分染色。空边为 $i$ 时，若邻边 $j$ 的色在 $L(i)$ 中，且在 $i$ 的所有已染邻边中仅由 $j$ 使用，就把该色交给 $i$，擦去 $j$。称 $j$ 能向 $i$ 供色。所选的唯一性保证合法，逆向也合法。

**范围。** 固定一份起始部分染色。只做上述移动，所得的全部状态组成 $\mathcal O$。将其中出现过的空边连同其端点组成 $H$。每一步只改变这两条先后空过的边。因此 $H$ 连通，所有 $H$ 外的边在整个 $\mathcal O$ 上始终保留起始颜色。令 $C_v$ 为 $v$ 处这些外边的颜色集。这里没有把所有删边解合成一个可达区域。

**两端都能出发。** 设 $i=vw$ 为空。在 $w$ 至多已用 $k-1$ 色。任取 $L(i)$ 中未在 $w$ 使用的一个颜色，若在 $v$ 也未用，就可直接补回。否则它在 $v$ 由唯一一条边提供。对调两端同理。故 $H$ 的每个点度数至少为二。平行边会同时接触两端，不能是这样选出的供色边。这一步连同逆向移动在 Lean 中允许平行边。

**受阻的精确定义。** 对 $i=vw\in E(H)$，在空 $i$ 的状态 $\sigma$ 中，令

$$
B_\sigma(v,i)=
\{\,\sigma(j): j\in E(H),\ j\ne i,\ j\ni v,\ j\text{ 不能向 }i\text{ 供色}\,\},
\quad
D(v,i)=(L(i)\cap C_w)\setminus C_v .
$$

若 $D(v,i)$ 中的一色在 $v$ 没有出现，它在 $w$ 的外边就能向 $i$ 供色，与该边从未空过矛盾。于是 $D(v,i)\subseteq B_\sigma(v,i)$。其中的色不能用在 $i$ 上，因为 $w$ 存在固定的同色外边。

定义 $S$ 为有某条关联边 $i$ 和某个空 $i$ 的可达状态，满足下列任一条件的点 $v$。

- $|B_\sigma(v,i)|\ge2$。
- $B_\sigma(v,i)$ 中至少有一色不属于 $D(v,i)$。

换言之，在未标记点 $v$，对于每个入口 $i$，其他内部邻边中不能供色的颜色集**恰为固定的** $D(v,i)$，大小至多一。这个定义不要求全图解，也不查询所有外侧重染。理论上可从一个有限的状态连通分量读取。没有给出多项式时间的保证。

**一个只看度数的较弱判据。** 二度点总不标记。若 $d_H(v)=3$ 且 $i=vw$ 的另一端 $d_H(w)=2$，则该入口也不会使 $v$ 被标记。理由如下。$w$ 的唯一其他内边一定能供色。$v$ 处另外两条内边至少一条能供色。若恰一条能供色，则两端合计只有两个不同的唯一供色，其余 $k-2$ 个表色都必须至少出现两次。两端总共至多 $2k-2$ 个位置，已经全部用完。$v$ 的另一条内边必与 $w$ 的外边同色，且该色在 $L(i)$ 中。这就证明了断言。

因此 $S$ 中每个点要么在 $H$ 度数至少四，要么在 $H$ 度三且与另一个度至少三的点相邻。三列表时还可直接读成，在某条两端度三的空边处，该点的其他两条边中有一条不能供色。此时两端都没有固定外边。

## 3　在未标记点可以指定转弯

固定 $v\notin S$，写 $d=d_H(v)$。把 $v$ 的每一条内部关联边叫一个位置。空边在 $v$ 时，其他 $d-1$ 个位置上的颜色互异。只在 $v$ 处移动，就保留了这组颜色。对于位置 $i$，写 $D_i=D(v,i)$。当 $i$ 为空时，除去 $D_i$，所有在场颜色都可以从各自的位置移给 $i$。任何时候 $i$ 都不能带 $D_i$ 中的颜色。

**引理 1。** 若 $d\ge3$，任一颜色至多被 $d-2$ 个位置列入 $D_i$。

若每个位置都禁止这个色，它就不可能在场，但只要其中一处空缺就要求这个色在场。若只有位置 $j$ 不禁止这个色，取一份空 $j$ 的可达状态。此色现在不在场。由两端均可出发，在 $v$ 处走一步，空出的新位置禁止这个色，要求它已在场。一步并未改变在场色集，矛盾。

**引理 2。** 从当前空位置 $i$ 可以在 $v$ 处用至多两步走到任一指定的其他位置 $j$。所以在 $v$ 有空边的每一份可达状态中，全部

$$
Z_v=\bigcup_{i\ni v,\ i\in E(H)}D_i
$$

都在场。

当 $d=2$ 直接走。若 $j$ 现在的色 $t$ 可以移给 $i$，只需一步。否则 $D_i=\{t\}$。由引理 1，除了 $j$ 还有一个不禁止 $t$ 的位置 $\ell$，它必不同于 $i$。先把 $\ell$ 的色给 $i$，再把 $j$ 的 $t$ 给 $\ell$。这两步都合法。既然在场色集不变，可把任一位置变空，而它空时 $D_i$ 必在场，结论成立。

**引理 3。** 当 $i$ 为空，若两条其他边 $j,\ell$ 的颜色 $t,s$ 满足 $t\notin D_\ell$ 且 $s\notin D_j$，则可以保持空位置，调换这两色，且不动其他任何边。

$D_i$ 至多一色。若 $t\notin D_i$，先把 $t$ 给 $i$，再把 $s$ 给 $j$，最后把 $t$ 从 $i$ 给 $\ell$。若第一步不能选 $t$，就交换 $j,\ell$ 的角色。这是三次合法移动，所得两份状态都在同一 $\mathcal O$。

## 4　为什么每个圈都要经过受阻点

**定理 2。** 在第 2 节的假设下，要么 $H$ 是每条边具有同一张原表的奇圈，且圈上各点在 $G$ 都满度，要么 $H-S$ 是森林。

**先处理没有分支的区域。** 若整个 $H$ 二正则，它是圈。每条空边的两条内部邻边都能供色。其他 $k-2$ 个表色都必须在两端各出现一次，位置计数迫使两端在 $G$ 都满度，且两端外色集完全相同。沿圈传递，各点有同一外色集。去掉它后，每条圈边余二项。相邻余表若不同，先在一边选另一边没有的色，沿远离另一边的方向依次贪心，最后那条边至多受一个色限制。若余表全同且为偶圈，直接交替。故只剩奇圈且余表全同，加回共同外色可知原表全同。

**再处理有分支的区域。** 若 $H-S$ 有圈，取其中最短的圈 $K$。它在 $H$ 中没有弦，因为两端未被标记的弦还会留在 $H-S$。连通性及 $H$ 有分支保证圈上有点 $v$ 满足 $d_H(v)\ge3$。在 $v$ 处把圈的两个方向记作出发边 $i$、返回边 $j$。

若 $d_H(v)=3$ 且 $|Z_v|\le1$，选取方向使 $D_j$ 为空。这是可行的，因为引理 1 保证单个颜色至多被一个位置禁止。其他情形任选方向。在 $\mathcal O$ 中取一份空 $i$ 的状态，记 $j$ 当前颜色为 $t$。

沿圈从 $i$ 开始，在圈上各个后续点用引理 2 将空位转到下一条圈边，最后使 $j$ 为空。转弯若需借用第三条边，所借边不经过 $v$。这是因为圈无弦、图简单，且转弯点与 $v$ 若相邻，该边已经是圈上的出发边或返回边。于是 $i$ 被填入一次后不再改变，$j$ 直到最后一步才空出，$v$ 的圈外边全程不动。

**第一种情形，$t\in Z_v$。** 离开 $v$ 时，$i$ 上的新色必须与仍在 $j$ 上的 $t$ 不同。返回时，$j$ 已空，$i$ 上仍不是 $t$，其余位置也都没有 $t$。这与引理 2 矛盾。

**第二种情形，$t\notin Z_v$。** 可在 $v$ 找到圈外第三条内边 $\ell$，其颜色 $s\notin D_j$。度至少四时至少有两个候选。度三且 $|Z_v|\le1$ 时用方向选择。度三且 $|Z_v|\ge2$ 时，两个在场色都属于 $Z_v$，不会进入第二种情形。由于 $t\notin D_\ell$，用引理 3 得到两份只在 $j,\ell$ 上互换颜色的状态。

**同步走到返回前一边。** 在这两份状态上沿同一方向走，停在 $j$ 前一条圈边 $a$ 为空的时刻。每个实际转弯点在 $v$ 与返回点之外。它不能接触 $j,\ell$，否则有弦或提前到了返回点。该点的所有内部位置颜色在两份状态中相同，供色判据只看这些颜色和固定 $D_i$。因此可逐步选择完全相同的转弯，包括临时借用另一位置。临时边的远端即使靠近换色位置，也不影响这个依据。两份状态仍只在 $j,\ell$ 不同。

记 $j$ 另一端为 $y$。在第一份状态中，$j$ 必能向 $a$ 供色。否则 $t\in D(y,a)$，第二份状态在 $y$ 也必须出现 $t$。但 $j$ 已换为 $s$，$y$ 的其余已染边不变，第一份中它们都不同于 $t$。矛盾。因此第一份允许把 $t$ 从 $j$ 移给 $a$。在第二份中，$j$ 不再使用 $t$，而 $\ell$ 不接触 $a$，因为圈无弦且图简单。其他邻边全相同。**直接在第二份给 $a$ 填 $t$，不擦任何边**，得到全图解。矛盾。

两种情形穷尽，故 $H-S$ 无圈。这个论证并不要求全图解能靠唯一供色移动直接到达。关键一步把第一份状态给出的可用色拿到第二份上填入。


## 5　需要多少受阻点

在 $G$ 的缺度点 $p$ 旁出发，$p$ 本身在 $H$ 中，所以定理 2 的满度奇圈例外不可能。若 $R$ 为任意连通图，删一个度为 $d$ 的点使圈空间维数至多减少 $\max(0,d-1)$。对非孤点，这是因为去掉 $d$ 条边、一个点后，该点所在的分量至少还剩一个分量。用 $|E|-|V|+$ 分量数逐次计算，最终森林的维数为零，得到

$$
\sum_{v\in S}(d_H(v)-1)\ \ge\
1+\frac12\sum_{v\in V(H)}(d_H(v)-2).
$$

三列表时所有点在 $H$ 度二或三，标记点度三，故 $2|S|\ge1+b/2$。每个标记点接触一条两端均三度的边，故 $|S|\le2m$。

再看 $p$。三列表时 $p$ 在 $H$ 和 $G$ 中均为二度。其两邻点都在 $H$ 度三，因为两端在 $H$ 都二度的边会迫使两端在 $G$ 满度。简单性保证这两个邻点不同。若 $b=2$，这两点必须相邻，否则没有任何可能的受阻点。这会产生经过 $p$ 的三角形。没有这种三角形时，由 $b$ 为偶数知 $b\ge4$。上一轮输入中，若 $u$ 在 $Y$ 距 $w$ 至少三，补 $uw$ 后不可能有经过 $u$ 的三角形，因此也有此下界。

## 6　如何从任意假想坏图取得所需起点

先用 `LocalStar.degree_iff` 转到每点并集受限的坏实例，取其坏分量。下述两个同表替换只在新点使用一张旧表，在原点保留原表。它们分别用于制造缺度、消去平行边和三角形。保留普通 $k$ 色见证。

**只需一个四口件就能制造缺度。** 选一条边 $ab$，其表记为 $P$。取 Petersen 图，外圈 $a_i$ 下标差一，内星 $b_i$ 下标差二，下标模五，每条辐条 $a_i b_i$ 换成 $k-2$ 条平行边。删去 $a_0,b_0$，露出 $a_1,a_4$ 与 $b_2,b_3$ 两对口。用第一对的两条口边替代 $ab$，分别接到 $a,b$。第二对各自接一个新叶点。四条口边和内部全给 $P$。

闭合的加重 Petersen 图不可能普通 $k$ 边染色。若有，则分解成 $k$ 个完美匹配。每个匹配使用奇数条辐条，不能恰用三条，因为剩余两个下标不可能既在外圈又在内星相邻。用五条时无圈边。用一条时，由辐条下标 $i$ 确定两条余路的匹配，外圈为 $(i+1,i+2),(i+3,i+4)$，内星为 $(i+2,i+4),(i+1,i+3)$。据此每条圈边在两种类型中出现，任两种类型恰好共用一条圈边。若五种类型次数为 $n_i$，则对每对不同下标均有 $n_i+n_j=1$，整数不可能。

四口件的每个内点必须用遍 $P$，所以每个真色在四口上出现偶数次。若第一对口异色，第二对必为同一对异色。补回两个点，辐条用其余 $k-2$ 色，就得到上面不可能的闭图染色。因此第一对口同色，任何列表解都能读回 $ab$，新图仍坏。第二对接的是两条叶边，不能省掉它们，否则内点度数不够。

对普通染色，四口全用 $ab$ 的普通色，每束先保留一条辐条。$a_2a_3,b_4b_1$ 也用该色，余八圈 $a_1,a_2,b_2,b_4,a_4,a_3,b_3,b_1,a_1$ 交替用另两色。每束其余辐条用剩余 $k-3$ 色。于是普通见证存在。

**简单化。** 把现在每条边分别换成一个新的 $K_{k,k}$ 删一边，两处缺口各用一条口边接回旧端点，全部给原表。每个颜色在内部 $2k$ 个点各用一次，所以两口必同色，仍可读回。普通扩张用 $K_{k,k}$ 的循环完美匹配分解，将所删边的普通色指定为原边色即可。不同边的内部点互不相交。原点之间无直边，每个原点向任一件至多接一条边，故图简单且无三角形。连通性保留，两片新叶仍在。无须同时要求无紧奇割。

**按边包含极小化。** 在所得图里取边包含极小的无解子图 $G$，去掉孤点。它连通，每条边删除后均可染。若全体点在 $G$ 都满度，则它在上一步的连通图中没有通向外界的边，且没有遗漏任何关联边。于是它等于整个含叶点的图，矛盾。故有缺度点 $p$。含叶的极小坏图不可能，因为删去叶边后，另一端至多用掉 $k-1$ 色，总能补回。故 $2\le d_G(p)<k$。这就给出定理 1 需要的所有条件。图可以放大，未使用原图规模的归纳。

## 7　压力测试、保留的困难与核验范围

**例一，外色不能假定永远固定。** 五圈每点加一条叶边，所有表都是 $123$。五条叶边先全用 $3$，圈上留一条空边，余路交替 $1,2$。所有唯一供色移动都留在五圈上，外色固定，无法补回。但全图有普通及实际三边染色。圈上按 $1,2,1,2,3$ 排列，各叶补该点缺色即可。此例检验移动范围与全部重染的区别。它没有从缺度点旁出发，且全图可染，不满足定理 1 的反例假设。

**例二，必须继续使用普通分解。** Petersen 图删去外点 $a_0$，剩余图全给 $123$。若能正常三染，三个二度点各缺一个颜色。九个点中每色缺口数为奇数，三色合计三个缺口，故恰各缺一次。补回 $a_0$ 即能染 Petersen 图，矛盾。因此它也没有普通三边染色。附录中外点用 $1,2,3,4$，内点 $b_i$ 用 $5+i$。空 $b_0b_2$，四口件中八圈交替 $2,3$，其余用 $1$。程序得到十二条可达边，六个三度点都被标记。这个例子满足传播层面的强限制，缺少猜想的普通见证。

**第一条未证的蕴含。** 若每个圈都经过 $S$，还不能保证空边绕一圈并保持两份染色同步。供色失败可能来自邻边的颜色根本不在空边表中，也可能来自对端一条可移动的同色内边。两种情况都无法使用固定外色的论证。一般度数还允许同时有两个固定的外侧阻挡。仅靠度数、转弯和可达性，尚不能排除例二的行为。需要用给定的普通分解和实际列表一起证明仍有可补回的状态，或证明这样的共同阻挡不能持续。

**核验。** 新模块 `HolePropagation.lean` 在项目原规格上形式化直接补回、单步移动、逆移、交叉补回、每端存在可供色边和一类双状态同步路径。`traceRescue` 要求路径各步的接收空边与那对交换边都相邻或都不相邻，路径不移动这两条边，最后碰到能单独供色的其中一边。它覆盖这个条件下的任意有限步数。第 4 节允许临时借用第三条边，借用时可能仅邻接一条交换边，所以正文另用未标记点的局部判据证明同步。Lean 没有证明每条需要的路径都满足 `Trace`。第 2 节后半至第 6 节的分支判据、圈定理和一般归约均为手证 V1。局部 Lean 命题候选 B / V4，不能据此提高全链核验等级。未独立外审。

**查新。** 2026-12-26 用 list edge coloring / colouring conjecture、forced color、list edge precolouring extension、uniquely list colorable、flexibility、Kempe swaps、Vizing chains 等检索 arXiv、Crossref、Palomar 和公开 Lean 仓库。首次请求一般题面返回 503，重试读到原始源码。未查到覆盖本轮全称结论的已核实通解，检索不保证穷尽。未判定首创性。

- [Palomar 检索](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[一般题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean?raw=1)和 [R3](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)。题面仍有占位，R3 仍带 H1、H2。外部代码未重新编译。
- [在线反例源码](https://raw.githubusercontent.com/truth-mines/online-list-edge-colouring-counterexample/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)、[Galvin 定向](https://arxiv.org/abs/1508.01820)、[DP 边染色](https://arxiv.org/abs/1705.04883)用于核对三道屏障。
- [多步 Vizing 链](https://arxiv.org/abs/2210.07363)、[短链算法](https://arxiv.org/abs/2410.12479)和[平面图列表交换](https://arxiv.org/abs/2110.06191)所用的额外颜色或图类条件在此处没有保证。本轮只允许真实唯一供色和可证明的双状态交叉。
- [唯一列表染色](https://arxiv.org/abs/math/9906009)、[请求染色](https://arxiv.org/abs/2611.34348)以及[完全图特殊族预印本](https://arxiv.org/abs/2608.22895)不能把全局唯一或部分请求的结论直接用于一个指定臂。[多极子奇偶性](https://arxiv.org/abs/1308.0480)用于第 6 节。论文范围据原文摘要及相关条件筛查，没有复核其全部证明。
- 项目 `A53/P0_FIRST_OBSTRUCTION.md` §7.12 已有三色移动与圈的分析。`A53/LECC_LOCAL_STAR.md` §5 已有加重 Petersen 四口件。此处新增未标记点的转弯和交换、双状态绕圈、受阻点计数，以及单件留两叶的缺度归约。

## 附录 A　两个固定例子的计算

Python 3.11.1 标准库。下列代码保存为 `check.py`，运行 `python check.py`。广度优先遍历从指定染色出发的全部唯一供色移动。每个例子预算 20 秒，超时记 UNKNOWN。若某个空边可直接补、转移后不合法或读出的区域与结论冲突，则相关例子需回查。完整遍历仅检查这两个起点。两例都用同一张表 $123$，所以代码中检验是否为固定外侧颜色时无需再检验表成员资格。

实测输出依次为例名、状态数、可达边数、三度点数、受阻点、反复剥去未标记部分度数小于二的点后剩余的点数。

```text
cycle 10 5 0 [] 5
Petersen-v 120 12 6 [2, 3, 6, 7, 8, 9] 0
```

```python
from collections import deque
from itertools import combinations
from time import monotonic
def inspect(name, edges, initial):
    deadline=monotonic()+20
    all_e=set(edges)
    assert len(all_e)==len(initial)==len(edges)
    def inc(v): return {e for e in all_e if v in e}
    def other(e,v): return next(x for x in e if x!=v)
    def near(e): return (inc(e[0])|inc(e[1]))-{e}
    def proper(c):
        return all(not c[edges.index(e)] or c[edges.index(e)]!=c[edges.index(f)]
                   for e,f in combinations(edges,2) if set(e)&set(f))
    seen={tuple(initial)}
    queue=deque(seen)
    records=[]
    while queue:
        if monotonic()>deadline: raise TimeoutError('UNKNOWN')
        s=queue.popleft()
        assert s.count(0)==1 and proper(s)
        f=dict(zip(edges,s))
        e=edges[s.index(0)]
        donors=set()
        for a in (1,2,3):
            blocks={b for b in near(e) if f[b]==a}
            assert blocks
            if len(blocks)==1:
                b=next(iter(blocks))
                donors.add(b)
                t=list(s)
                t[edges.index(e)]=a
                t[edges.index(b)]=0
                t=tuple(t)
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
        records.append((e,donors,f))
    H={e for e,D,f in records}
    V={v for e in H for v in e}
    S=set()
    for e,D,f in records:
        for v in e:
            w=other(e,v)
            exterior={f[b] for b in inc(w)-H}
            stuck=(inc(v)&H)-{e}-D
            if len(stuck)>1 or any(f[b] not in exterior for b in stuck): S.add(v)
    b=sum(len(inc(v)&H)==3 for v in V)
    remain=V-S
    while True:
        low={v for v in remain if sum(other(e,v) in remain for e in inc(v)&H)<2}
        if not low: break
        remain-=low
    assert (not b and len(H)%2==1) or (b and not remain)
    print(name,len(seen),len(H),b,sorted(S),len(remain))
cycle=[(i,(i+1)%5) for i in range(5)]
inspect('cycle',cycle+[(i,5+i) for i in range(5)],[0,1,2,1,2]+[3]*5)
ring=[1,2,7,9,4,3,8,6,1]
pe=list(zip(ring,ring[1:]))+[(2,3),(9,6),(5,7),(5,8)]
inspect('Petersen-v',pe,[2,3]*4+[1,1,0,1])
```

## 附录 B　Lean 复核

使用 Lean 4.35.0，mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。本机新模块八项 `#print axioms` 均只出现 `propext`、`Classical.choice`、`Quot.sound`。从本文件按模块名提取以下三段代码，在对应 mathlib 工程内依次编译。前两段为已有依赖，最后一段是本轮新增。示例命令假设交付稿位于当前目录，mathlib 路径按机器调整。

```powershell
$file = (Resolve-Path -LiteralPath '.\LECC_HOLE_PROPAGATION.md').Path
$src = Join-Path ([IO.Path]::GetTempPath()) ('lecc-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $src | Out-Null
$md = [IO.File]::ReadAllText($file).Replace("`r","")
$rx = '(?ms)^### (\w+\.lean)\n\n\x60\x60\x60lean\n(.*?)^\x60\x60\x60'
$parts = [regex]::Matches($md,$rx)
if ($parts.Count -ne 3) { throw 'source count' }
foreach ($part in $parts) {
  [IO.File]::WriteAllText((Join-Path $src $part.Groups[1].Value),$part.Groups[2].Value,[Text.UTF8Encoding]::new($false))
}
$env:LEAN_PATH=$src
Set-Location -LiteralPath '<mathlib>'
foreach ($name in 'GeneralListEdgeColoringSpec','LocalStar','HolePropagation') {
  lake env lean -R "$src" -o "$src\$name.olean" "$src\$name.lean"
  if ($LASTEXITCODE -ne 0) { throw $name }
}
```

### GeneralListEdgeColoringSpec.lean

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat

/-!
# Acceptance statement for offline list edge colouring

Each element of the finite edge type is a separate edge. Its unordered
endpoints do not identify parallel edges. Colours are natural numbers, which
can encode the finite union of all lists. This file specifies the conjecture
and checks two equivalent formulations. It does not prove the conjecture.

The chromatic-index formulation follows the public statement
OMA.S_wpc_list_edge_colouring_conjecture.main.
-/

namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f

noncomputable def chromaticIndex {V E : Type} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}

/-- The full target with optimal ordinary edge chromatic index. -/
def Target : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

/-- The same target with a supplied ordinary \(k\)-edge colouring. -/
def TargetWithWitness : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, k ≤ (L e).card) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

private theorem optimalWitness {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  classical
  have h : {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let ix := Fintype.equivFin E
    refine ⟨Fintype.card E, fun e => (ix e).val, ?_, fun e => (ix e).isLt⟩
    intro e f hef hEq
    exact hef.1 (ix.injective (Fin.ext hEq))
  exact Nat.sInf_mem h

theorem target_iff_targetWithWitness : Target ↔ TargetWithWitness := by
  classical
  constructor
  · intro proveOptimal V E _ ends noLoops k ordinary L large
    have hχ : chromaticIndex ends ≤ k := Nat.sInf_le ordinary
    have subsets : ∀ e, ∃ a : Finset ℕ, a ⊆ L e ∧ a.card = chromaticIndex ends :=
      fun e => Finset.exists_subset_card_eq (hχ.trans (large e))
    choose S hsub hcard using subsets
    obtain ⟨c, proper, inS⟩ := proveOptimal V E ends noLoops S hcard
    exact ⟨c, proper, fun e => hsub e (inS e)⟩
  · intro proveFromWitness V E _ ends noLoops L sizes
    exact proveFromWitness V E ends noLoops (chromaticIndex ends) (optimalWitness ends) L
      (fun e => (sizes e).ge)

#print axioms target_iff_targetWithWitness

end LECC.General
```

### LocalStar.lean

```lean
import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
open Finset
open scoped Classical
open LECC.General
namespace LECC.LocalStar

/- This reduction does not prove the bounded local palette assertion. -/
noncomputable section

variable {V E : Type} [Fintype E] {k : ℕ}

def pal (g : E → Sym2 V) (L : E → Finset ℕ) (v : V) : Finset ℕ :=
  (univ.filter fun e => v ∈ g e).biUnion L

theorem memPal {g : E → Sym2 V} {L : E → Finset ℕ} {v : V} {x : ℕ} :
    x ∈ pal g L v ↔ ∃ e, v ∈ g e ∧ x ∈ L e := by
  simp [pal]

def AtDegree (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

def Bounded (k b : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    (∀ v, (pal g L v).card ≤ b) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

/-- Two different occurrences for every colour would occupy too many
ordinary edge colour / list position pairs. -/
theorem single {g : E → Sym2 V} {c : E → ℕ} {L : E → Finset ℕ}
    (hc : Proper g c) (ck : ∀ e, c e < k) (lk : ∀ e, (L e).card = k)
    (v : V) (h : k*k/2 < (pal g L v).card) :
    ∃ x ∈ pal g L v, ∃ e, v ∈ g e ∧ x ∈ L e ∧
        ∀ j, v ∈ g j → x ∈ L j → j = e := by
  by_contra no
  have twice : ∀ x : ↥(pal g L v), ∃ d : Bool → E, Function.Injective d ∧
      ∀ i, v ∈ g (d i) ∧ x.val ∈ L (d i) := by
    intro x
    obtain ⟨e, ve, xe⟩ := memPal.mp x.property
    have ex : ∃ j, v ∈ g j ∧ x.val ∈ L j ∧ j ≠ e := by
      by_contra bad
      exact no ⟨x, x.property, e, ve, xe, fun j vj xj =>
        by_contra fun ne => bad ⟨j,vj,xj,ne⟩⟩
    obtain ⟨j,vj,xj,ne⟩ := ex
    refine ⟨fun b => if b then j else e, ?_, ?_⟩
    · intro a b
      cases a <;> cases b <;> simp [ne, Ne.symm ne]
    · intro a
      cases a
      · exact ⟨ve,xe⟩
      · exact ⟨vj,xj⟩
  choose d inj occ using twice
  let r (e : E) : ↥(L e) ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (lk e))
  let p (t : ↥(pal g L v) × Bool) : Fin k × Fin k :=
    (⟨c (d t.1 t.2), ck _⟩, r (d t.1 t.2) ⟨t.1.val, (occ t.1 t.2).2⟩)
  have ip : Function.Injective p := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have ce : c (d x i) = c (d y j) := congrArg (fun z => z.1.val) eq
    have de : d x i = d y j := by
      by_contra ne
      exact hc _ _ ⟨ne,v,(occ x i).1,(occ y j).1⟩ ce
    have ri := congrArg Prod.snd eq
    change r (d x i) ⟨x.val, (occ x i).2⟩ = r (d y j) ⟨y.val, (occ y j).2⟩ at ri
    have val : ∀ (a b : E) (hx : x.val ∈ L a) (hy : y.val ∈ L b),
        a = b → r a ⟨x.val,hx⟩ = r b ⟨y.val,hy⟩ → x = y := by
      rintro a b hx hy rfl he
      exact Subtype.ext (congrArg (fun z : ↥(L a) => z.val) ((r a).injective he))
    have xy := val _ _ _ _ de ri
    subst y
    exact Prod.ext rfl (inj x de)
  have size := Fintype.card_le_of_injective p ip
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool] at size
  omega

/-- The fresh end of the chain uses the new list. The ordinary colours
other than the colour of the original edge index the parallel edges. -/
def wire {A : Type} (g : E → Sym2 V) (e : E) (v w : V) :
    E ⊕ Option A → Sym2 (V ⊕ Bool)
  | .inl j => if j = e then s(.inr true, .inl w) else (g j).map Sum.inl
  | .inr none => s(.inl v, .inr false)
  | .inr (some _) => s(.inr false, .inr true)

def tables {A : Type} (L : E → Finset ℕ) (Q : Finset ℕ) :
    E ⊕ Option A → Finset ℕ
  | .inl j => L j
  | .inr _ => Q

variable {A : Type} {g : E → Sym2 V} {e : E} {v w : V} {L : E → Finset ℕ}

omit [Fintype E] in
theorem old (j : E) (u : V) :
    Sum.inl u ∈ wire (A := A) g e v w (.inl j) ↔
    (if j = e then u = w else u ∈ g j) := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, ite_eq_right h]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem new (j : E) (b : Bool) :
    Sum.inr b ∈ wire (A := A) g e v w (.inl j) ↔ j = e ∧ b = true := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, h, false_and]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem loops (hg : ∀ j, ¬(g j).IsDiag) :
    ∀ j, ¬(wire (A := A) g e v w j).IsDiag := by
  rintro (j | _ | a)
  · by_cases h : j = e
    · simp [wire,h,Sym2.mk_isDiag_iff]
    · simp only [wire, ite_eq_right h]
      have hj := hg j
      generalize g j = z at *
      induction z using Sym2.inductionOn
      simp [Sym2.mk_isDiag_iff] at *
      assumption
  · simp [wire,Sym2.mk_isDiag_iff]
  · simp [wire,Sym2.mk_isDiag_iff]

private abbrev sumFin (E A : Type) [Fintype E] [Fintype A] : Fintype (E ⊕ A) :=
  ⟨(univ.image Sum.inl) ∪ (univ.image Sum.inr), by
    rintro (x | y)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ y))⟩

local instance (priority := low) {X Y : Type} [Fintype X] [Fintype Y] : Fintype (X ⊕ Y) :=
  sumFin X Y

omit [Fintype E] in
theorem ordinary {c : E → ℕ} (hc : Proper g c) (ck : ∀ j, c j < k)
    (ge : g e = s(v,w)) (vw : v ≠ w) :
    let I := (range k).erase (c e)
    ∃ d, Proper (wire (A := ↥I) g e v w) d ∧ ∀ j, d j < k := by
  let I := (range k).erase (c e)
  let b : Option ↥I → ℕ
    | none => c e
    | some a => a.val
  have diff (a : ↥I) : a.val ≠ c e := (mem_erase.mp a.property).1
  have ib : Function.Injective b := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (diff j h.symm).elim
    · exact (diff i h).elim
    · exact congrArg some (Subtype.ext h)
  let d : E ⊕ Option ↥I → ℕ := Sum.elim c b
  have left (i : E) (u : V) (hu : Sum.inl u ∈ wire (A := ↥I) g e v w (.inl i)) :
      u ∈ g i := by
    rw [old] at hu
    split at hu
    · subst i
      rw [ge, Sym2.mem_iff]
      exact Or.inr hu
    · exact hu
  have cross (i : E) (j : Option ↥I) (z : V ⊕ Bool)
      (hi : z ∈ wire (A := ↥I) g e v w (.inl i))
      (hj : z ∈ wire (A := ↥I) g e v w (.inr j)) : c i ≠ b j := by
    cases z with
    | inl u =>
      cases j with
      | some a => simp [wire,Sym2.mem_iff] at hj
      | none =>
        simp [wire,Sym2.mem_iff] at hj
        subst u
        have ne : i ≠ e := by
          intro eq
          subst i
          simp [old] at hi
          exact vw hi
        exact hc i e ⟨ne,v,left i v hi,by rw [ge]; exact Sym2.mem_mk_left v w⟩
    | inr u =>
      obtain ⟨rfl,rfl⟩ := (new _ _).mp hi
      cases j with
      | none => simp [wire,Sym2.mem_iff] at hj
      | some a => exact (diff a).symm
  refine ⟨d, ?_, ?_⟩
  · rintro (i | i) (j | j) ⟨ne, z, hi, hj⟩
    · cases z with
      | inl u => exact hc _ _ ⟨fun eq => ne (congrArg Sum.inl eq),u,left _ _ hi,left _ _ hj⟩
      | inr u => exact (ne (congrArg Sum.inl (((new _ _).mp hi).1.trans ((new _ _).mp hj).1.symm))).elim
    · exact cross _ _ _ hi hj
    · exact (cross _ _ _ hj hi).symm
    · exact fun eq => ne (congrArg Sum.inr (ib eq))
  · rintro (i | _ | a)
    · exact ck i
    · exact ck e
    · exact mem_range.mp (mem_erase.mp a.property).2

/- At the new left vertex the k different colours cover Q.
The k-1 parallel edges rule out all but one of these at the right. -/
omit [Fintype E] in
theorem transmit [Fintype A] {Q : Finset ℕ} (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) (hq : f (.inl e) ∈ Q) :
    f (.inl e) = f (.inr none) := by
  let b (a : Option A) := f (.inr a)
  have hit (a : Option A) : Sum.inr false ∈ wire (A := A) g e v w (.inr a) := by
    cases a <;> simp [wire,Sym2.mem_iff]
  have ib : Function.Injective b := by
    intro i j eq
    by_contra ne
    exact ok _ _ ⟨by simpa using ne,_,hit i,hit j⟩ eq
  have allQ : univ.image b = Q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ins (.inr a)
    · rw [card_image_of_injective _ ib,card_univ,Fintype.card_option,count]
  obtain ⟨a,_,he⟩ := mem_image.mp (allQ.symm ▸ hq : f (.inl e) ∈ univ.image b)
  cases a with
  | none => exact he.symm
  | some i =>
    exact (ok (.inr (some i)) (.inl e)
      ⟨by simp,.inr true,by simp [wire,Sym2.mem_iff],by simp [wire,Sym2.mem_iff]⟩ he).elim

omit [Fintype E] in
theorem readback [Fintype A] {Q : Finset ℕ} {x : ℕ}
    (ge : g e = s(v,w)) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (keep : (L e).erase x ⊆ Q) (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) :
    ∃ a, Proper g a ∧ ∀ j, a j ∈ L j := by
  have one (j : E) (ne : j ≠ e) (u : V) (he : u ∈ g e) (hj : u ∈ g j) :
      f (.inl e) ≠ f (.inl j) := by
    rw [ge,Sym2.mem_iff] at he
    have hj' : Sum.inl u ∈ wire (A := A) g e v w (.inl j) := by simpa [old,ne]
    rcases he with rfl | rfl
    · intro eq
      by_cases hx : f (.inl e) = x
      · exact ne (only j hj (by rw [← hx,eq]; exact ins (.inl j)))
      have forced := transmit count ok ins (keep (mem_erase.mpr ⟨hx,ins (.inl e)⟩))
      exact ok (.inr none) (.inl j) ⟨by simp,_,by simp [wire,Sym2.mem_iff],hj'⟩
        (forced.symm.trans eq)
    · exact ok _ _ ⟨by simp [ne.symm],_,by simp [old],hj'⟩
  refine ⟨fun j => f (.inl j),?_,fun j => ins (.inl j)⟩
  rintro i j ⟨ne,u,hi,hj⟩
  by_cases ie : i = e
  · subst i
    exact one j ne.symm u hi hj
  by_cases je : j = e
  · subst j
    exact (one i ne u hj hi).symm
  exact ok _ _ ⟨by simp [ne],.inl u,by simpa [old,ie],by simpa [old,je]⟩

/-- A finite set covering every incidence (vertex, colour) at stars
above budget, even if the ambient vertex type is infinite. -/
def Covers (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) (S : Finset (V × ℕ)) : Prop :=
  ∀ u, b < (pal g L u).card → ∀ z ∈ pal g L u, (u,z) ∈ S

theorem start (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) :
    ∃ S, Covers g L b S := by
  have split : ∀ j, ∃ u w, g j = s(u,w) := by
    intro j
    generalize g j = t
    induction t using Sym2.inductionOn
    exact ⟨_,_,rfl⟩
  choose l r hr using split
  refine ⟨univ.biUnion (fun j => ({l j, r j} : Finset V) ×ˢ L j), ?_⟩
  intro u _ z hz
  obtain ⟨j,hj,lj⟩ := memPal.mp hz
  rw [hr,Sym2.mem_iff] at hj
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨by simpa using hj, lj⟩⟩

theorem decrease [Fintype A] {b x y : ℕ} {S : Finset (V × ℕ)}
    (cov : Covers g L b S) (large : b < (pal g L v).card)
    (ge : g e = s(v,w)) (vw : v ≠ w)
    (xe : x ∈ L e) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (yp : y ∈ pal g L v) (yn : y ∉ L e)
    (small : (L e).card + 1 ≤ b) :
    ∃ S', Covers (wire (A := A) g e v w) (tables L (insert y ((L e).erase x))) b S' ∧
      S'.card < S.card := by
  let Q := insert y ((L e).erase x)
  let G := wire (A := A) g e v w
  let M := tables (A := A) L Q
  have hv : v ∈ g e := by rw [ge]; exact Sym2.mem_mk_left _ _
  have xy : y ≠ x := fun h => yn (h.symm ▸ xe)
  have bd (a : Bool) : pal G M (.inr a) ⊆ insert y (L e) := by
    intro z hz
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have je : j = e := ((new _ _).mp hj).1
      subst j
      exact mem_insert_of_mem (show z ∈ L e from lj)
    | inr i =>
      change z ∈ Q at lj
      rcases mem_insert.mp lj with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mp h).2
  have stay (u : V) (z : ℕ) (hz : z ∈ pal G M (.inl u)) :
      z ∈ pal g L u ∧ (u,z) ≠ (v,x) := by
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have hi := (old _ _).mp hj
      change z ∈ L j at lj
      split at hi
      · subst j
        subst u
        exact ⟨memPal.mpr ⟨e,by rw [ge]; exact Sym2.mem_mk_right _ _,lj⟩,
          fun eq => vw (congrArg Prod.fst eq).symm⟩
      · rename_i ne
        refine ⟨memPal.mpr ⟨j,hi,lj⟩,?_⟩
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ne (only j hi lj)
    | inr i =>
      cases i with
      | some a => simp [G,wire,Sym2.mem_iff] at hj
      | none =>
        simp [G,wire,Sym2.mem_iff] at hj
        subst u
        change z ∈ Q at lj
        rcases mem_insert.mp lj with eq | h
        · subst z
          exact ⟨yp,fun eq => xy (congrArg Prod.snd eq)⟩
        · obtain ⟨ne,ze⟩ := mem_erase.mp h
          exact ⟨memPal.mpr ⟨e,hv,ze⟩,fun eq => ne (congrArg Prod.snd eq)⟩
  let lift (p : V × ℕ) : (V ⊕ Bool) × ℕ := (.inl p.1, p.2)
  refine ⟨(S.erase (v,x)).image lift,?_,?_⟩
  · rintro (u | a) h z hz
    · have sub : pal G M (.inl u) ⊆ pal g L u := fun _ hp => (stay u _ hp).1
      have big := lt_of_lt_of_le h (card_le_card sub)
      have hs := stay u z hz
      exact mem_image.mpr ⟨(u,z),mem_erase.mpr ⟨hs.2,cov u big z hs.1⟩,rfl⟩
    · exact (Nat.not_le_of_gt h (((card_le_card (bd a)).trans
        (card_insert_le y (L e))).trans small)).elim
  · have hmem := cov v large x (memPal.mpr ⟨e,hv,xe⟩)
    exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem hmem)

theorem reduce_bound {b : ℕ} (bk : k+1 ≤ b) (bt : k*k/2 ≤ b) (target : Bounded k b) :
    AtDegree k := by
  suffices aux : ∀ n : ℕ, ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
      (∀ e, ¬ (g e).IsDiag) → ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
      ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∀ S, Covers g L b S → S.card ≤ n → ∃ a, Proper g a ∧ ∀ j, a j ∈ L j by
    intro V E inst g hg c hc ck L lk
    obtain ⟨S,hS⟩ := start g L b
    exact aux _ V E g hg c hc ck L lk S hS le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E inst g hg c hc ck L lk S cov sn
    by_cases h : ∀ v, (pal g L v).card ≤ b
    · exact target V E g hg c hc ck L lk h
    obtain ⟨v,hv⟩ := not_forall.mp h
    have large := Nat.lt_of_not_ge hv
    obtain ⟨x,_,e,ve,xe,only⟩ := single hc ck lk v (lt_of_le_of_lt bt large)
    let w := Sym2.Mem.other ve
    have ge : g e = s(v,w) := (Sym2.other_spec ve).symm
    have vw : v ≠ w := fun eq => hg e (by rw [ge,Sym2.mk_isDiag_iff]; exact eq)
    obtain ⟨y,yp,yn⟩ := exists_mem_notMem_of_card_lt_card
      (show (L e).card < (pal g L v).card by rw [lk]; omega)
    let Q := insert y ((L e).erase x)
    let I := (range k).erase (c e)
    have qk : Q.card = k := by
      have hy : y ∉ (L e).erase x := fun H => yn (mem_erase.mp H).2
      exact (card_insert_of_notMem hy).trans ((card_erase_add_one xe).trans (lk e))
    have cnt : Q.card = Fintype.card ↥I + 1 := by
      rw [Fintype.card_coe, qk]
      exact ((card_erase_add_one (mem_range.mpr (ck e))).trans (card_range k)).symm
    obtain ⟨d,pd,dk⟩ := ordinary hc ck ge vw
    obtain ⟨T,ct,ts⟩ := decrease (A := ↥I) cov large ge vw xe only yp yn
      (by rw [lk]; exact bk)
    have tk : ∀ j, (tables (A := ↥I) L Q j).card = k := by
      rintro (j | i)
      · exact lk j
      · exact qk
    obtain ⟨f,pf,ff⟩ := ih _ (lt_of_lt_of_le ts sn) _ _ _ (loops hg) d pd dk _ tk T ct le_rfl
    exact readback ge only (subset_insert _ _) cnt pf ff

def cap (k : ℕ) := max (k+1) (k*k/2)

theorem degree_iff (k : ℕ) : AtDegree k ↔ Bounded k (cap k) :=
  ⟨fun h V E _ g hg c hc ck L lk _ => h V E g hg c hc ck L lk,
   reduce_bound (le_max_left _ _) (le_max_right _ _)⟩

theorem cubic : AtDegree 3 ↔ Bounded 3 4 := degree_iff 3

theorem target_iff_local : Target ↔ ∀ k, Bounded k (cap k) := by
  rw [target_iff_targetWithWitness]
  constructor
  · intro h k V E inst g hg c hc ck L lk _
    exact h V E g hg k ⟨c,hc,ck⟩ L (fun j => (lk j).ge)
  · rintro h V E inst g hg k ⟨c,hc,ck⟩ L big
    choose S sub eq using fun e => exists_subset_card_eq (big e)
    obtain ⟨a,ha,sa⟩ := (degree_iff k).mpr (h k) V E g hg c hc ck S eq
    exact ⟨a,ha,fun j => sub j (sa j)⟩

#print axioms cubic
#print axioms target_iff_local
end
end LECC.LocalStar
```

### HolePropagation.lean

```lean
import LocalStar

/-!
One empty edge. The two endpoint sets use the same actual colour names.
Nothing here assumes the list-edge-colouring conjecture.
-/
open LECC.General Finset
open scoped Classical
namespace LECC.HolePropagation
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {f h : E → ℕ} {i j : E} {v w : V} {k : ℕ}

def Done (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∃ f, Proper g f ∧ ∀ e, f e ∈ L e

structure Hole (g : E → Sym2 V) (L : E → Finset ℕ) (i : E) (f : E → ℕ) : Prop where
  inside : ∀ a, a ≠ i → f a ∈ L a
  distinct : ∀ a, a ≠ i → ∀ b, b ≠ i → Adj g a b → f a ≠ f b

def Offers (g : E → Sym2 V) (L : E → Finset ℕ) (i : E) (f : E → ℕ) (j : E) : Prop :=
  Adj g i j ∧ f j ∈ L i ∧ ∀ b, Adj g i b → f b = f j → b = j

theorem fill (hf : Hole g L i f) {x : ℕ} (xl : x ∈ L i)
    (free : ∀ b, Adj g i b → f b ≠ x) : Done g L := by
  refine ⟨fun a => if a = i then x else f a,?_,?_⟩
  · intro a b ab
    by_cases ha : a = i
    · subst a
      simpa [ab.1.symm] using (free b ab).symm
    by_cases hb : b = i
    · subst b
      obtain ⟨ne,u,au,bu⟩ := ab
      simpa [ha] using free a ⟨ne.symm,u,bu,au⟩
    simpa [ha,hb] using hf.distinct a ha b hb ab
  · intro a
    by_cases ha : a = i
    · simpa [ha] using xl
    simpa [ha] using hf.inside a ha

theorem slide (hf : Hole g L i f) (give : Offers g L i f j) :
    Hole g L j (fun a => if a = i then f j else f a) := by
  constructor
  · intro a _
    by_cases ha : a = i
    · simpa [ha] using give.2.1
    simpa [ha] using hf.inside a ha
  · intro a aj b bj ab
    by_cases ai : a = i
    · subst a
      simpa [ab.1.symm] using (show f j ≠ f b from fun eq =>
        bj (give.2.2 b ab eq.symm))
    by_cases bi : b = i
    · subst b
      obtain ⟨ne,u,au,iu⟩ := ab
      simpa [ai] using (show f a ≠ f j from fun eq =>
        aj (give.2.2 a ⟨ne.symm,u,iu,au⟩ eq))
    simpa [ai,bi] using hf.distinct a ai b bi ab

theorem reverseOffer (hf : Hole g L i f) (give : Offers g L i f j) :
    Offers g L j (fun a => if a = i then f j else f a) i := by
  obtain ⟨⟨ne,u,iu,ju⟩,_,_⟩ := give
  refine ⟨⟨ne.symm,u,ju,iu⟩,by simpa using hf.inside j ne.symm,?_⟩
  intro a ja eq
  by_contra ai
  exact hf.distinct j ne.symm a ai ja (by simpa [ai] using eq.symm)

/-- Only j, among neighbours of the current hole, need have changed. -/
theorem crossFill (hh : Hole g L i h) (give : Offers g L i f j)
    (change : h j ≠ f j)
    (agree : ∀ b, Adj g i b → b ≠ j → h b = f b) : Done g L := by
  apply fill hh give.2.1
  intro b ib eq
  by_cases bj : b = j
  · exact change (bj ▸ eq)
  exact bj (give.2.2 b ib ((agree b ib bj).symm.trans eq))

section
variable [Fintype E]

def used (g : E → Sym2 V) (i : E) (f : E → ℕ) (v : V) : Finset ℕ :=
  ((univ.erase i).filter fun j => v ∈ g j).image f

theorem mem_used {x : ℕ} : x ∈ used g i f v ↔
    ∃ j, j ≠ i ∧ v ∈ g j ∧ f j = x := by
  simp [used,and_assoc]

theorem used_lt {c : E → ℕ} (hc : Proper g c) (ck : ∀ a, c a < k)
    (vi : v ∈ g i) : (used g i f v).card < k := by
  let S := (univ.erase i).filter fun a => v ∈ g a
  have inj : Set.InjOn c (↑S) := by
    intro a ha b hb eq
    by_contra ne
    exact hc a b ⟨ne,v,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩ eq
  have sub : S.image c ⊆ (range k).erase (c i) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,va⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨hc a i ⟨(mem_erase.mp hi).1,v,va,vi⟩,mem_range.mpr (ck a)⟩
  have bound := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_range.mpr (ck i)))
  rw [card_image_of_injOn inj,card_range] at bound
  exact lt_of_le_of_lt (card_image_le (f := f) (s := S)) bound

/-- At either endpoint there is a donor avoiding the other endpoint.
Parallel edges are allowed, but cannot be these donors. -/
theorem exitAt {c : E → ℕ} (hc : Proper g c) (ck : ∀ a, c a < k)
    (hf : Hole g L i f) (bad : ¬ Done g L) (size : (L i).card = k)
    (ends : g i = s(v,w)) :
    ∃ j, v ∈ g j ∧ w ∉ g j ∧ Offers g L i f j := by
  have small : (used g i f w).card < (L i).card := by
    rw [size]
    exact used_lt hc ck (by rw [ends]; simp)
  obtain ⟨x,xl,xw⟩ := exists_mem_notMem_of_card_lt_card small
  have atV (a : E) (ia : Adj g i a) (eq : f a = x) : v ∈ g a ∧ w ∉ g a := by
    have aw : w ∉ g a := fun z => xw (mem_used.mpr ⟨a,ia.1.symm,z,eq⟩)
    obtain ⟨_,u,iu,au⟩ := ia
    rw [ends,Sym2.mem_iff] at iu
    rcases iu with rfl | rfl
    · exact ⟨au,aw⟩
    · exact (aw au).elim
  have witness : ∃ j, Adj g i j ∧ f j = x := by
    by_contra no
    exact bad (fill hf xl (fun a ha eq => no ⟨a,ha,eq⟩))
  obtain ⟨j,ij,jx⟩ := witness
  obtain ⟨vj,wj⟩ := atV j ij jx
  refine ⟨j,vj,wj,ij,by simpa [jx] using xl,?_⟩
  intro b ib eq
  by_contra bj
  exact hf.distinct b ib.1.symm j ij.1.symm
    ⟨bj,v,(atV b ib (eq.trans jx)).1,vj⟩ eq

end

/-- The same two edge identities carry the same two names, in reverse order. -/
structure SwapAt (b d : E) (f h : E → ℕ) : Prop where
  left : h b = f d
  right : h d = f b
  different : f b ≠ f d
  rest : ∀ a, a ≠ b → a ≠ d → h a = f a

variable {b d : E}

theorem through (s : SwapAt b d f h) (give : Offers g L i f j)
    (same : Adj g i b ↔ Adj g i d) (jb : j ≠ b) (jd : j ≠ d) :
    Offers g L i h j := by
  have eq := s.rest j jb jd
  refine ⟨give.1,eq.symm ▸ give.2.1,?_⟩
  intro a ia e
  rw [eq] at e
  by_cases ab : a = b
  · subst a
    exact (jd (give.2.2 d (same.mp ia) (s.left.symm.trans e)).symm).elim
  by_cases ad : a = d
  · subst a
    exact (jb (give.2.2 b (same.mpr ia) (s.right.symm.trans e)).symm).elim
  exact give.2.2 a ia ((s.rest a ab ad).symm.trans e)

/-- A trace of real slides with the two changed edges held aside.
Only the receiving hole before each slide must see both of them or neither. -/
inductive Trace (g : E → Sym2 V) (L : E → Finset ℕ) (b d : E) :
    E → (E → ℕ) → E → (E → ℕ) → Prop
  | stay {i : E} {f : E → ℕ} : Trace g L b d i f i f
  | step {i : E} {f : E → ℕ} {j a : E} {t : E → ℕ} (give : Offers g L i f j)
      (ib : i ≠ b) (id' : i ≠ d) (jb : j ≠ b) (jd : j ≠ d)
      (same : Adj g i b ↔ Adj g i d)
      (tail : Trace g L b d j (fun x => if x = i then f j else f x) a t) :
      Trace g L b d i f a t

theorem paired {a : E} {t : E → ℕ} (tr : Trace g L b d i f a t)
    (hf : Hole g L i f) (hh : Hole g L i h) (s : SwapAt b d f h) :
    Hole g L a t ∧ ∃ z, Hole g L a z ∧ SwapAt b d t z := by
  induction tr generalizing h with
  | stay => exact ⟨hf,h,hh,s⟩
  | @step i f j a t give ib id' jb jd same _ ih =>
    have give' := through s give same jb jd
    refine ih (slide hf give) (slide hh give') ?_
    constructor
    · simpa [ib.symm,id'.symm] using s.left
    · simpa [ib.symm,id'.symm] using s.right
    · simpa [ib.symm,id'.symm] using s.different
    · intro x xb xd
      simp only [s.rest j jb jd,s.rest x xb xd]

theorem traceRescue {a : E} {t : E → ℕ} (tr : Trace g L b d i f a t)
    (hf : Hole g L i f) (hh : Hole g L i h) (s : SwapAt b d f h)
    (touch : (Offers g L a t b ∧ ¬ Adj g a d) ∨ (Offers g L a t d ∧ ¬ Adj g a b)) :
    Done g L := by
  obtain ⟨_,z,hz,sw⟩ := paired tr hf hh s
  rcases touch with ⟨yes,no⟩ | ⟨yes,no⟩
  · exact crossFill hz yes (by rw [sw.left]; exact sw.different.symm)
      (fun q aq qb => sw.rest q qb (fun eq => no (eq ▸ aq)))
  · exact crossFill hz yes (by rw [sw.right]; exact sw.different)
      (fun q aq qd => sw.rest q (fun eq => no (eq ▸ aq)) qd)

#print axioms through
#print axioms paired
#print axioms traceRescue

#print axioms fill
#print axioms slide
#print axioms reverseOffer
#print axioms crossFill
#print axioms exitAt
end
end LECC.HolePropagation
```
