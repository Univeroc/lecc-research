# 概率博弈反证组续稿｜任意五个危险结构的共同匹配

2026-12-27　列表边染色猜想项目　跨匹配反证原任务

陈冯鹏宇提出用极小失败族的博弈值、同时失败补偿和临时车位作反证。下文由 AI 在项目既有工作的基础上推导、编程和自查。**候选 B / V1**。五项结论含计算机辅助证明，手证归约与程序均待独立审查。没有 Lean 验收、同行评议或首创性认定。

[配套压缩包](../evidence/LECC_MATCHING_FIVE)内含六组证明记录、可运行程序和回放日志。单独阅读本文可获得完整数学归约和内嵌源代码。

## 先看能用在哪里

**定理一（§§1–6）。** 有限无自环多重图有普通三边染色，每条边给定恰含三种不同真色的静态列表，全图真色至多四种。固定一种真色 $a$，从各表中删掉它。任取至多五个按边包含极小的不可染子图，有一份由原表允许 $a$ 的边组成的匹配，和这几个子图各有至少一条公共边。**不限制候选数、候选重叠、三角形或平行边。** 这里普通三边染色指用至多三行合法着色，并不要求每点三度。

- 上一轮无三角形分支的数值判据留下 98 种大小组合。这次五项结论统一覆盖它们，证明不逐个枚举大小组合。已有四项证书和五个小成员的手证提供了方法，本轮推导不把这两份结论作为黑箱。
- 若有一族无法共同击中，其任何按成员包含极小的失败子族至少有六项。这没有证明六项能失败。一张图即使每五项都能解决，也可能需要对不同五项用不同匹配。若全部要求能由至多五个候选集代表，原表可染。
- **概率（§7）。** 对任意给定五项，同一次均匀随机顺序贪心全中概率至少 $1/243$。独立做 391 次，输出其中漏项最少的整份匹配，每项漏率都严格小于 $1/5$。这是五项存在性证明之后的定量推论。证明存在性的关键是换边责任、双色路与有限排除。
- **不限项数（§§8–9）。** 先满足任选的五项。若余下每个非空子族 $S$ 的不同候选边合计至少 $6|S|+5$ 条，则全族可同时击中。另给出按实际损失和分数宽度判定的加强版、允许任意度的换边法，以及用共同阻挡边给实际同时漏项计算补偿的方法。这些是充分条件。
- 全局四色三列表的任意多项、只在各点看见至多四色的更大分支，以及一般静态 LECC 都没有解决。本文没有证明项目当前所需的不交坏块数的低阶界。

**在线检查**　先读取完整静态列表和危险结构，允许撤销旧代表。在线承诺不具备这些条件。  
**核定向检查**　证明用匹配、拓扑独立横截、双色交换和可复核的有限逻辑推导，没有预设核完美定向。  
**DP 检查**　全局色名、跨边比较缺色和统一换名不可省略，没有推到任意扭转对应。

## 1　危险结构、失败族和单漏见证

令 $G$ 为有限无自环多重图，平行边保留各自身份。先用一般的 $k\ge\Delta(G)$、每条边恰有 $k$ 个表色的记号。一般 LECC 取 $k=\chi'(G)$，更长列表可缩短。写

$$
 A=\{e:a\in L(e)\},\qquad T(e)=L(e)\setminus\{a\},\qquad P_K=A\cap E(K).
$$

危险结构 $K$ 是按边包含极小的 $T$ 不可染子图，忽略孤点后连通。$P_K$ 叫候选集。$M\subseteq A$ 必须为匹配。$M\cap P_K=\varnothing$ 时称漏掉了 $K$。若击中全部，$G-M$ 可按 $T$ 染，否则它仍包含一个危险结构。给 $M$ 染 $a$ 即完成。反之原表解中的 $a$ 色类击中全部。证明子族全中时，若每个未列候选集都包含至少一个已列集，结论也覆盖全部。

反设有无共同匹配的子族，取按成员包含极小的一族 $\mathcal F$，大小为 $m$，候选集记 $P_i$。它们两两不可包含。对每项 $i$ 都有只漏该项的见证 $M_i$。保留其中对每个其余成员各选的一条代表即可。保留后的见证属于候选并集，而且每条 $x\in P_i$ 都有一条见证邻边，否则直接追加。

设 $N(x)$ 为与 $x$ 共端点的其他边，按身份去重。若 $x=uv\in P_i$，由极小性，给 $K_i-x$ 按 $T$ 染后，$x$ 的 $k-1$ 种余色都须被挡住。设 $\mu(u,v)$ 是包含 $x$ 在内的平行重数，则

$$
 |N(x)\setminus E(K_i)|\le d(u)+d(v)-\mu(u,v)-k\le k-1. \tag{1}
$$

$A$ 中不在 $P_i$ 的邻边必在 $K_i$ 外。往 $M_i$ 换入 $x$，删掉与它相邻的代表。仍会有某项 $j$ 失去原代表并且 $x\notin P_j$。固定该项在原见证中的代表 $y_j$，能使它承担这种损失的 $x$ 至多 $k-1$ 条，由式 (1) 应用于 $y_j$ 得到。特别地

$$
 |P_i|\le(k-1)(m-1). \tag{2}
$$

这是项目《一次换边能被谁挡住》和《离线匹配博弈》的换边计数。见证失去一个代表、但由新边接替时，不能记作漏项。

下文至 §6 取定理一的条件。已有三行普通染色，三行编号和列表真色分开。真色域写成 $\{a,1,2,3\}$，允许未使用的色名。非候选的 $T$ 表是 $123$，候选的二元表缺其中一色。若指定色从未出现，普通行直接可染。

## 2　换行、推迟与两种互相冲突的要求

### 2.1　三候选和可推迟匹配

将三行统一换名到 $1,2,3$ 有六个排列。每条候选只禁其中两个。故每项至少三条候选。恰三条时，三对禁排列必须两两不交。两种指定行到指定色的要求互斥，恰在同行异色或异行同色。因此只有两型。

1. 同行型的三条边同行，分别缺三种不同真色。
2. 异行型三条边分属三行，缺同一种真色。

这种分类在结构内部换成另一份普通三边染色时仍成立，而且类型由缺色确定。外边不可能邻接完整三候选的全部三条。同行时每端至多碰一条，异行时有一条与外边同行。

在一个结构中，若一条候选的所有内部邻边只占同一普通行，就称它可推迟。若它有两个同行的外邻，两个外邻必分居两端。内部邻边只可能用第三行，所以可以推迟。平行边也遵守这一判断。事实上有两个外邻时式 (1) 强迫这条候选自身没有平行伴边。

若 $W$ 是由可推迟候选组成的匹配，先把它们拿走。余图能统一换名就能补回 $W$，因为每条待补边至多看到一种已用色，彼此又不相邻。于是

$$
 |P_i\setminus W|\ge3,\qquad
 |P_i\setminus W|=3\ \Longrightarrow\ \text{余下三条同行或分属三行}. \tag{3}
$$

该检验只有在 $P_i$ 已列全时使用。它同时处理从四条推迟一两条、从五条推迟两三条以及更大的情形。只看 $W$ 能否一起推迟，不允许忽略 $W$ 内的冲突。

### 2.2　沿同一双色路读候选

沿用《一次换边能被谁挡住》§3。普通染色任意两行的分量是路或偶圈，允许平行边构成二圈。在一个结构内部可单独翻转任一分量。同行三候选全处在 $p$ 行时，对每个别的行 $q$，三条必须在该结构同一 $p,q$ 分量。否则翻转一部分会违背类型。外部 $q$ 行与这三条合计至多接触两次，只能在路端。异行三候选中，$p,q$ 两条也必在同一个 $p,q$ 分量，否则翻转可让它们同行。

若 $p$ 行候选 $x$ 有一条结构外的 $q$ 行支持边相邻，留在结构内的双色路只能从另一端走。若这条外邻与 $x$ 平行，两端都无法延续，直接与所需连通性矛盾。否则沿母图相同的双色路继续，遇到的每条 $A$ 边在结构内都必须算候选。同行型首先遇到另外两条 $p$ 行候选，异行型首先遇到对应的 $q$ 行候选。这里另一端的延续由三边染色唯一确定。

在极小失败族中，一个同行三候选不能与另一个三候选共享 $x$。若二者均同行，取单漏见证提供的一条外邻，它在两者之外，从另一端读到的两条相同，违反不可包含。若另一项异行，取异行项单漏见证提供的外邻，它也在同行项之外。此时第一条其他支持边被要求分属两个不同行，矛盾。

### 2.3　四候选与异行三候选共用一边时的新限制

**引理。** 完整四候选 $P$ 恰占 $p,r$ 两行，各两条。设 $x\in P$ 属 $p$ 行，并且还属于一个异行三候选 $B$。令 $q$ 是 $P$ 没有用到的行。则 $x$ 不可能有一条在 $B$ 之外的 $q$ 行支持邻边。

**证明。** 先看四候选结构。每行允许的换名集合等于三种真色去掉该行候选出现过的缺色。三集合没有不同代表。空行允许全体，另两行各至少有一个许可色，故只能是这两行都仅允许同一种色。于是四条的缺色次数是 $2,2$，两行各有两种相同的缺色。若两条 $p$ 行边不在结构同一 $p,q$ 分量，翻转其中一条所在分量，候选行数变成 $1,1,2$。此时每行非空，两行不能同时被逼成单选，且没有真色在三行都被禁止，Hall 条件成立，矛盾。

若有所述外邻，它也在四候选结构外。沿 $x$ 的另一端走 $p,q$ 路，四候选结构要求遇到的第一条其他支持边是 $p$ 行，异行三候选要求为 $q$ 行，矛盾。证毕。

此引理不限制全族大小。五项搜索中两组完整标签 $(26,25,22,21,14,13)$ 及 $(26,25,22,13,6,5,8,16)$ 曾通过较弱约束。加上引理即可排除，两组均为 $3,3,4,4,4$。这也避免把五个小成员的已有结论直接编进程序。

## 3　平行边与三角形的检查

### 3.1　公共邻边和只漏一项的边

一条边至多四个邻居。它的邻居里不能有三条两两不相邻的边，因为只有两个端点。两条相邻边至多有两个公共邻居。平行时两端合计至多再接两条，非平行时共端点至多再有一条，两外端间至多一条。若有两条，就出现三角形的一侧加倍，四条边两两相邻，不可能普通三边可染。

两条不相邻的边若有四条公共邻边，后者都连接两对端点，每个端点都恰接两条。连接重数矩阵各行列和为二。故四点形成一个三正则分量，形状只有 $K_4$ 或四圈的一对对边各加倍。两种分量原表都可染。$K_4$ 中任取一对对边，后者中从两条加倍的对边各取一条，给这一对同一个公共表色。四色域内两张三表必有公共色。余下四圈每张表至少二色，缩成二表后，同表交替，异表则从相邻异表处先选对方没有的色，沿另一方向贪心。故可由原表解的 $a$ 色类一起满足该分量全部要求。危险结构连通，不同分量可独立处理。排除此情形后，任意两条不同边至多有三条公共邻边。

在任何无共同匹配的族中，若 $x$ 只漏一项 $i$，所有 $P_i$ 都得与 $x$ 相邻。用 §2.1 排掉三条，得 $P_i=N(x)$，恰四条。因而同一项不能被两条这样的边单独漏掉。每条这样的边自身无平行伴边。

整个族中这种边至多两条。若有三条 $x,y,z$，各漏不同项，故两两相邻，否则两边已全中。下面沿用《所有极大匹配都失败时，危险结构怎样重叠》§5.1 的两种情形。

- 若共用一点，写成 $ou,ov,ow$。对 $x$ 漏的结构，$y$ 属于其候选集 $N(x)$，$y$ 的四个邻居又都在 $A$。依式 (1)，至少两个也在 $N(x)$。除 $z$ 外还须有 $uv$。三对同理形成已排除的 $K_4$。
- 若成三角形 $uvw$，三条外臂都存在且在 $A$。取 $x=uv$。它漏的结构候选恰为 $uw,wv$ 和 $u,v$ 的外臂。$x$ 和 $w$ 的外臂都不在结构中。三角形的三条外臂普通行互异。$u,v$ 的外臂二表允许至少两个有序异色对，每对都能给出一次统一换名，染去掉 $uw,wv$ 后的结构。待补二边路两表相同时，不同输入不能把两条逼成相同单色。两表不同时，只有各去掉本侧非公共色的一个有序输入会失败。因此至少有一种可补，矛盾。

### 3.2　完整四候选与五候选的两种强阻挡

设 $P$ 是一个结构的完整候选集，外邻仅需数候选并集里不属于 $P$ 的边。记 $h_f=|N(f)\cap P|$。若每条候选都有两个外邻，式 (1) 强迫它没有平行伴边，且恰有两个结构内部邻边。下列两个图形都不可能。它们把上一轮无三角形时的补路论证扩到本轮图类。

**四候选，有一个 $h_x=4$。** $x$ 的两端各接两条候选，在结构内均为二度点。由每条候选有两个内部邻边，四臂的另一端也都在结构内度二。同侧两臂不能有相同外端。两侧外端有重合时，四条组成一条四边路或一个四圈。四圈是孤立的可染分量。对一条路，先用普通行染掉候选以外的边，将一端非候选接边换名到首条二表以外，从另一端往回贪心即可。

若四个外端互异，得到两条分开的二边路。在删去候选后，四个路端都是叶。先普通三边染色，再考虑换名。异表路只有一个有序且异色的端输入会失败，至多排除一个排列。同表路只在两端输入相等且落在该表中时失败。若两端相等，就要求把该输入换到首表之外。有至多一个这种要求时可以满足，有要求时剩两个排列，另一异表路至多挡一个。

若两路各有一个要求，输入色的相等关系与所求缺色的相等关系一致就可换名。否则从第一路的一端翻一个双色分量。两路输入本来不同就用这两色，相同就用输入色和另一色。分量从叶出发，至多再碰一个指定叶。若碰第一路另一端，第一对整体变色，两对输入的相等关系正好改过来。否则第一路两端变为不同，至多还剩一个要求。故可补色。

**五候选，三个外邻的接触数为 $4,3,3$。** 记为 $x,y,z$，十次接触已用完。$x$ 占四臂，两端无处再接 $y,z$。第五条同时邻接 $y,z$。每条臂的外端接 $y,z$ 中恰一条，二者各接两臂。四臂的所有端点在结构内均为二度点。

若 $y,z$ 共端点，该端点不接任何臂，否则该臂已有三个外邻。两者不能平行，因为有臂只接其中之一。各自在另一端接两臂，且来自 $x$ 的不同端点，否则臂有平行伴边。因此四臂形成一个在结构内孤立的四圈，与结构连通且还有第五条候选矛盾。

若 $y,z$ 不相邻，三个外邻有六个不同端点。五条候选全部落在这六点上，第五条连接 $y,z$ 的端点。它的两端在结构内度至多二，合计恰有两个内部邻边，因此也各为二度。若候选内有圈，则圈在结构内孤立。若圈用完五条，五条必须恰成五圈。然而四臂已经分接 $y,z$ 各两次，第五条又在两侧各接一次，所以 $y,z$ 每侧的两个端点上共有三次候选关联，每点最多两次，两点均出现。加上 $x$ 的两端共有六点，排除了五圈。所以只能为六点五边的路，和四边路一样补完。

以上论证只需看见列出的正接触。外邻数已饱和，未观察到的图边也无从增加外部接触。不能对任意截取的四条、五条套用这两个结论。

## 4　从一到五，为什么只用一份五项程序

### 4.1　分开的候选块总计允许两次损失

这是前稿重叠定理中所用的独立横截论证。为确认平行边情形，重写如下。若一批 $P_i$ 两两不交，删去总计至多两条候选得到 $Q_i$，仍可从各块各选一条组成匹配。

以保留的候选为点，只有不同块的候选在母图共端点时才连边，得简单冲突图，最大度至多二，由式 (1)。对非空块子族 $S$，取相应诱导图 $C_S$，记 $b$ 为其中长模三余一的圈分量数。这样的圈必有某点的两个圈邻居同行，否则沿圈每三步重复且圈长被三整除。这个点对应一条有两个同行外邻的可推迟候选。每圈选一条。同一块从不同圈选出的边互不相邻，否则共端点还接了第一条所选边的一个圈邻居，后者也与第二条跨块相邻，会把两个圈连起来。该理由对平行边一样成立。由式 (3) 得 $b\le\sum_{i\in S}(|P_i|-3)$。

用 Haxell–Wdowinski 文中的定理 7、引理 12、定理 13。独立复形连通度加二记 $\eta$，空图取零，有孤点时为无穷，不交并至少相加。Meshulam 不等式给出

$$
 \eta(C)\ge\min\{\eta(C-uv),\,1+\eta(C-(N[u]\cup N[v]))\}.
$$

在路上取端边，删边给出孤点，删两个闭邻域至多去三点。圈删一边成路，删两个闭邻域至多去四点。归纳得 $n$ 点路至少贡献 $\lceil n/3\rceil$，圈至少贡献 $\lceil(n-1)/3\rceil$。故

$$
 3\eta(C_S)\ge\sum_{i\in S}|Q_i|-b\ge 3|S|-2.
$$

取整后 $\eta(C_S)\ge |S|$。拓扑横截定理给出所需独立横截。应用时每个块确为冲突图顶点分划的一部分。

### 4.2　至多四项的处理和复制

在极小失败族里，$m\le2$ 由式 (2) 与每项至少三条排除。$m=3$ 若无重叠用 §4.1，否则选一条同时击中甲乙的边 $x$。它漏丙，故四个邻居恰是丙的候选。由式 (1)，其中至少两个也在甲，至少两个也在乙。这两组不能相交，否则单边全中。于是有两条边均只漏乙，违反 §3.1。

$m=4$ 且全为三候选时，若同行型全用同一行或根本没有同行型，取该行的支持边即可击中全部，没有同行型时任取一行。否则至少两个同行型，至多两个异行型。由 §2.2，同行型不与其他项重叠。若两异行型有共用候选，先选这一条，剩余同行块合计至多损失两条，由式 (1) 和 §4.1 完成。没有重叠则直接用 §4.1。

$m=4$ 且有一项至少四候选时，**把这项记两次**，得到五个检查标签。此操作只在反证归约中使用。记录的五个标签未必组成极小失败族。程序只用以下继承的事实：

- 没有一份匹配覆盖全部标签。每项候选数至多八，实际四项时至多六。若一项恰三条，不能被另一项包含。没有复制三候选项。
- 每条候选对于它所属的每个标签，在并集内至少有一个该标签外的邻居。沿用原极小族的单漏见证即可，复制项的两份标签可以同时漏掉。
- 同行三候选的禁重叠、普通行、换色、外邻和推迟限制均保持。§3.1 关于只漏一项的边仅使用无共同匹配，允许重复标签。

因此后面只需排除一个满足这些必要条件的五标签系统。程序没有对复制标签假设各有单独的单漏见证。

## 5　有限归约，怎样确认没有漏掉真反例

### 5.1　抽样和去重

将五标签编号为 $0,\ldots,4$，先列恰三候选的 $t$ 项。目标数前 $t$ 项为三，其他为四。每条候选 $x$ 有一个非空归属掩码 $s_x=\sum_{i:x\in P_i}2^i$。在候选并集中选**基数最小**的一批边，使每项达到目标。只删边，完整保留每条留下边的全部归属。样本中各块记作 $p_i$。若 $|p_i|=3$ 就已列全。每条样本边至少属于一个恰达标的块，否则可删。

可把样本大小限制到 $18-t$。若有一条边归属至少三项，先取这条再逐项填满，省至少两个位置。若有两条不同边各归属至少两项，先取这两条也可省至少两个位置，因为目标都至少三。这步只在抽样，允许两边相邻。否则至多一条共用边。没有共用边时 §4.1 已完成，有一条就预选它，剩余各块相互分开且与已击中的各块没有共用候选，合计至多损失两条，仍由 §4.1 完成。因此可排除过长的样本。此证明没有假设原来的某两对共享关系在抽样后仍存在。

程序的 samples 先枚举归属数至少二的边，按归属数降序、同数值按掩码降序，允许同掩码重复。最后补上各块缺的单归属条数，若已达标就不补。掩码 31 自身全中。四归属掩码不能重复，总计至多两个，由 §3.1。递推中如新边所属的各块都已达标，或旧边所属各块已经全超标，该边最终可删。三候选标签不能超过三。以上舍弃不可消去一个真反例的最小样本。

只在保持目标数的标签置换中取多归属序列字典序最大者。若某个前缀经重命名重新排序后严格变大，则完整序列在此重命名下的同长前缀至少一样大，完整序列也会变大。所以规范序列的每个前缀都能通过检验。边身份按其在序列中的位置区分。

### 5.2　快速筛选

possible 先检查八条上限和三条的不可包含。再对归属至少三项的 $x$ 预选它。最多剩两个样本块。若某个剩余块整个被 $x$ 阻挡，就以该块为必须邻接的集合 $W$。必要条件为 $|W|\le4$，对每个含 $x$ 的标签 $i$ 有 $|W\setminus p_i|\le2$，且 $W$ 不包含完整三候选。

若没有整块被阻挡且只剩一个块，可以完成。若还剩两个块 $D,E$，则不受阻的两部分必须不相交且跨两边完全相邻，否则添一两条边即可。两部分各至多两条，因为另一部分任取一条，对它用式 (1) 即得。故 $|D\cup E|\le8$。程序试遍 $D\cup E$ 内含 $D\cap E$ 的所有大小至多四的可能受阻集 $W$，检查前述必要条件及两部分的上限。这里允许放宽检验，只要真反例的邻接情形没有被删。

### 5.3　每一条布尔约束的含义

布尔变量 $c_{xy}$ 表示两条不同真实边共端点，$r_{xj}$ 表示普通行。只证明真反例能给出一个满足赋值。未要求每份满足赋值都能还原成图。

| 子句来源 | 数学理由 |
|---|---|
| 每一个覆盖五标签的代表组中，至少有一对不同边相邻 | 否则就是匹配。递归每次取第一项未覆盖标签再选其代表。若新边包含某条旧边的全部归属可跳过，因为每个按包含极小的覆盖均无此情况。重复代表只用一条边 |
| 块内每条候选至多两个块外邻居，三候选不能被一条外边全挡 | 式 (1)、§2.1。样本保留真实归属 |
| 每条边恰占一行，邻边行不同，第一条边取第一行 | 固定普通三边染色及行号对称 |
| 三候选的同行或异行、同行接触上限、三候选间共享时禁止同行型 | §§2.1–2.2 |
| 至多四邻居，不存在三个两两不邻接的邻居，公共邻居至多三，已相邻时至多二 | §3.1，已排除可单独完成的四点分量 |
| 每条候选对其每个标签都有并集中的外邻 | §1 和 §4.2。仅在确认全部标签都已完整时要求 |
| 两个同行外邻触发推迟及余下三条的行限制，四候选与异行三候选的双色路限制 | 式 (3) 与 §2.3，仅用已确认完整的相应块 |
| 排除两类接触已饱和的四、五候选 | §3.2，要求相应候选块已列全 |

Formula 的初始子句和 refine 产生的补充子句都据此生成。例如两条边不能同时推迟且不相邻，就加入“至少有一个同行外邻的前提不成立，或这两条边相邻”。对于接触已饱和的禁止图形，只需否定构成图形的所有正接触的合取，因为外邻上限二已经保证没有其余接触。记录中的赋值仅用于建议检查哪些图形。即使它本身不满足原公式，每条补充子句也仍须由独立的图论理由保证。检查程序重新生成这些子句。

### 5.4　补回样本之外的边

对给定样本序列和一组确认已完整的标签，excluded 只在快速条件矛盾或有可验证的不可满足证明时返回真。否则其记录为 null，含义仅为继续分支，没有声称能实现。

1. 根样本仅确认三候选块完整。若不能排除，先在所有块均完整的假设下检验当前序列。这个分支须有排除证明。
2. 若尚有未抽的边，尝试给当前序列加一条边，遍历所有尚允许的非空归属，不能属于完整块，也不能让任一块超过八条。新增边仍保留所有真实归属。每种掩码在这步单独检验。真扩充中实际出现的每种掩码都必须通过，因为可以任取那条边作为新增边。
3. 对所有尚存掩码都未触及的标签，现在可以确认完整。用新增的完整信息再查当前序列及各单边扩充，直至无路可走或信息稳定。
4. 若还未排除，按可用掩码非降序递归补一条，下一层仍允许相同掩码。任何有限扩充都能排序，已排除的单边扩充不可能靠更大扩充复活。总归属数至多四十，递归有限。子层即使少沿用某些已知完整标记，也只会放宽条件。

因此从根样本到完整候选并集始终保留所有真实失败情形。特别要避免在只看见某项的四条边时误认为它只有四条。

## 6　证书、数字和复算

同名 ZIP 中有本文、附录的 Python 源码、六个压缩证书、可选加速器源码、重放日志和校验清单。不包含二进制求解器或动态库。下表是允许三角形和平行边版本的最终记录，不叠加早期无三角形版的统计。

| 三候选标签数 $t$ | 根样本 | 长度排除 | 需继续扩充检查的根 | 快筛排除调用 | null 调用 | RUP 证书 | 非空推导子句 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 65,780 | 2 | 288 | 67,330 | 720 | 6,737 | 198,009 |
| 1 | 91,677 | 3 | 169 | 81,010 | 267 | 13,165 | 358,941 |
| 2 | 58,174 | 4 | 89 | 46,394 | 120 | 12,391 | 473,030 |
| 3 | 21,203 | 4 | 0 | 15,618 | 0 | 5,581 | 342,843 |
| 4 | 4,697 | 3 | 0 | 3,108 | 0 | 1,586 | 119,699 |
| 5 | 565 | 2 | 0 | 276 | 0 | 287 | 16,357 |
| **合计** | **242,096** | **18** | **546** | **213,736** | **1,107** | **39,747** | **1,508,879** |

根是候选归属的多重集合，和母图数量无关。后四列计调用或推导，包含扩充过程。$t=0$ 时还有 33 次在深度一、5 次在深度二调用完整性递归，其余组未进入更深层。最终没有悬而未决的完整分支。

**怎样检查。** 解压后在脚本目录执行。需要 CPython 3.10 以上，不要关闭断言。

~~~text
python -I check_matching_five.py
python -I check_matching_five.py --part 2
~~~

第一行全检，第二行是只查一组的可选命令。程序从头生成掩码、约束与递归分支，按顺序读取每份证书。每条非空学习子句暂取反，在既有子句中做单元传播，必须出现矛盾才能加入。忽略求解器的删句，最后还须能推出空子句。最初已有空子句时直接成立。每组结束必须恰好读完，需见到六个 OK。默认方式只用标准库。本机已对全部六组做纯 Python 回放，也用本组编写的 C++ 单元传播实现回放。两种方式共享同一套样本和子句生成逻辑，不算独立复现。

若希望加速，可在本地从随附的 rup_five.cpp 编译。Windows 的 MinGW 示例为

~~~text
g++ -std=c++17 -O3 -shared -static -o fast_five.dll rup_five.cpp
python -I check_matching_five.py --fast
~~~

Linux 可改用带 -fPIC 的共享库 fast_five.so。若要从零另造证书，把脚本单独放入空目录，安装 python-sat，运行下列命令。生成曾用 Glucose4，重放不依赖它。单独生成时为避免 Windows 长时间持有证明文件句柄，分批更换工作进程。证书中间记录可因求解顺序和补充子句的加入时机而不同，不以字节一致为要求。

~~~text
python -I check_matching_five.py --make
~~~

**结论的逻辑层次。** §§1–5 把任意大小的真反例送进一个有限树，§6 的回放在给定编码下排空整棵树。所以得到定理一的计算机辅助证明稿。复核最有价值的环节是手证对应的子句是否均必要、样本规范代表的覆盖、复制标签与分支完整性的使用。程序通过不能替代这些数学审查。

## 7　博弈值和一份明确的随机策略

给每个成员记实际漏项事件 $F_i$，写 $X=\sum_i\mathbf1_{F_i}$。检查方选择一项，染色方选择一份匹配，收益为该项是否漏掉。若全族无解，检查方均匀分配使收益至少 $1/m$。极小失败族有 $m$ 份单漏见证，等概率抽取使每项恰以 $1/m$ 漏掉。所以值恰是 $1/m$。任意非均匀检查权重都会被只漏最轻项的见证压到严格低于 $1/m$。只改这些见证的配比不能产生全中匹配。定理一表明在它的条件下，若有极小失败族，必有 $m\ge6$，所以其值至多 $1/6$。

### 7.1　任意可行子族的贪心成功率

回到一般 $k$。给 $A$ 的每条边一枚独立连续均匀时钟，从小到大扫描，与先前接受的边均不相邻就接受。**若指定的 $s$ 项可以同时击中，这个无需预知解的算法一次全中概率至少 $k^{-s}$。**

从某一份可行匹配里给每项指定一个见证 $y_i$，只用于分析。令 $E_i$ 为 $y_i$ 早于它在 $A\setminus P_i$ 中的全部邻边。式 (1) 给 $\Pr(E_i)\ge1/k$。若 $E_i$ 发生，则要么选到 $y_i$，要么已有同项候选入选。各项可以使用同一个 $y_i$。由于不同的见证互不相邻，任意见证都不可能是另一事件的外部竞争边。

因此所有 $E_i$ 对见证时钟变早、其他时钟变晚同向单调。独立坐标上的正关联给

$$
 \Pr(X=0)\ge\Pr\Big(\bigcap_i E_i\Big)\ge\prod_i\Pr(E_i)\ge k^{-s}. \tag{4}
$$

可用一个变量与其独立副本的两个同向函数之差的乘积非负证明一维情形，再逐坐标条件化归纳。多个事件逐次将交集视为新的单调事件即可。没有断言实际漏项独立。

定理一先保证存在见证，故五项有 $1/243$。做 $r$ 次独立完整扫描，只输出实际漏项最少的整份匹配，平局按试验顺序打破。每项的最终漏率至多 $(242/243)^r$。整数比较 $5\cdot242^{391}<243^{391}$ 给出严格过线，最终 $\mathbb E X<1$。也可以一直试到全中，所需扫描次数期望至多 243。只需检查给定五项，不保证未列出的要求。式 (4) 依赖已知可行性，不能反过来拿它证明定理一。

### 7.2　从局部结果走到全族的第一种方法

在成员上画有向边 $i\to j$，当某条 $x\in P_i\setminus P_j$ 邻接某条 $y\in P_j$。方向表示选 $x$ 可能阻挡 $j$ 又不能接替。若每个强连通分量都能各自击中，则全族可共同击中。

按缩点图从汇点开始处理。每个分量的局部解只保留必要代表。新分量中若某代表与已经选中的边相邻，那么它所负责的每个成员都已经被击中，否则会有从已处理分量指向当前分量的弧，与处理次序矛盾。丢弃这些相撞的代表，保留其他代表即可。反向必要性显然。故在定理一的条件下，每个强连通分量至多五项就已足够，总项数任意。任何极小失败族自己的有向图必须强连通。

## 8　允许接替的换边和不限项数的充分条件

### 8.1　先停放，再移交责任

取一批已经能一起满足的项 $H$，大小 $h$。在其匹配中为各项各留一个代表 $y_j$，得到匹配 $Y$，同一条边能服务多项。暂时留在外面的是其余项 $B$。令

$$
 D=\bigcup_{j\in H}\bigl((A\cap N(y_j))\setminus P_j\bigr),\quad
 Q_i=P_i\setminus D\quad(i\in B),\qquad U=\bigcup_{i\in B}Q_i .
$$

$D$ 只禁止会挤掉代表且不能接任它的边。由式 (1) 有 $|D|\le(k-1)h$。这个上界对不同边的总数成立，一条边被许多代表同时禁止只数一次。给任一匹配 $R\subseteq U$，输出

$$
 M(R)=R\cup\{y\in Y:N(y)\cap R=\varnothing\}. \tag{5}
$$

这是合法匹配。若旧代表被挤走，挤走它的任一条新边都属于它所负责的每个被挤掉的要求，否则这条新边已经在 $D$ 中。所以 $H$ 始终全中。若 $R$ 击中各 $Q_i$ 就全中。此运算可以多次使用，每次把已保住的责任交给当前匹配里的代表。它不引入任何新色。一次不能满足全部 $Q_i$ 时，只能说明这套保护限制未必够用。

### 8.2　任意度的分数条件

对非空边集 $F$ 写 $V(e)$ 为边的两个端点，并定义分数宽度

$$
 w^*(F)=\min\left\{\sum_{f\in F} z_f:
 z_f\ge0,\ 
 \sum_{f\in F}|V(e)\cap V(f)|z_f\ge1\quad(e\in F)\right\}.
$$

空集取零。对任意非空 $S\subseteq B$ 置 $F_S=\bigcup_{i\in S}Q_i$。**若所有这样的 $S$ 都满足**

$$
 w^*(F_S)>|S|-1, \tag{6}
$$

**则式 (5) 能完成。** 这是 Aharoni、Berger 和 Meshulam 原文定理 1.5 对余下这些二元边族的应用。它给出两两顶点不交的代表，每个 $Q_i$ 一条。原文 §5 用各族的不交拷贝构造线图。重复的同一边或平行边具有完全相同的端点向量，分数宽度中可合并重复的约束并汇总相同列的权重，取值不变。代表映回时仍两两不交。该定理要求的不同代表比本题允许一边多用更强，所以这里仅是充分条件。

把宽度约束对所有 $e\in F_S$ 相加，一列 $f=uv$ 的系数和是 $d_{F_S}(u)+d_{F_S}(v)\le2k$，其中真实平行边按身份计数，共用候选在并集里仅算一次。于是 $w^*(F_S)\ge |F_S|/(2k)$。得到不用先选定见证的版本

$$
 \boxed{\quad\left|\bigcup_{i\in S}P_i\right|
 \ge (k-1)h+2k(|S|-1)+1
 \quad(\varnothing\ne S\subseteq B).\quad} \tag{7}
$$

实际使用时可用真实的 $|D\cap\bigcup_{i\in S}P_i|$ 代替 $(k-1)h$。对某个 $S$，只有向 $H$ 发弧的成员才会为 $D$ 提供候选。还可用至多 $k-1$ 乘上从 $S$ 可一步到达的 $H$ 中成员数。

**定理二。** 在定理一条件下，任选五项作 $H$，若余下任意 $s\ge1$ 项的候选并集至少 $6s+5$ 条，全族有共同匹配。因为 $h=5,k=3$，式 (7) 立即给出结论。比如余下每项至少十一条，每项还分别有至少六条不属于其他余项的边时，任取其中一项先数十一条，其他项各加六条就够。允许五个难项任意重叠，也允许它们和余项重叠。

**反面证书。** 极小失败族的每一种五项选择、每一份保护见证，都必须在余项中出现非空 $S$，使 $w^*(F_S)\le |S|-1$，从而 $|\bigcup_{i\in S}P_i|\le6|S|+4$。分数宽度规划的一组小总重可行解即是局部证据。它只表明这一步需要新办法，不证明该族真失败。

### 8.3　两个待补成员的更小门槛

若只剩两项 $i,j$，共同候选还在就直接选它。若两余集不交、非空而无法一起补，则两边完全相邻，对任一侧代表用式 (1) 得另一侧至多 $k-1$ 条。这里利用了 $D$ 统一删除，所以 $Q_i$ 中不在 $Q_j$ 的边也不在原 $P_j$。故写 $d=(k-1)h$，以下条件足够

$$
 |P_i|,|P_j|\ge d+1,\qquad |P_i\cup P_j|\ge d+2(k-1)+1.
$$

特别地，六项中任意四项先解决，余两项各至少九条、合计不同边至少十三条就能全中。七项中任意五项先解决，余两项各至少十一条、合计不同边至少十五条也够。这里无须无三角形。没有推到任意六项。

## 9　实际同时漏项怎样提供补偿

沿用 §8.1 的 $H,Y,D,Q_i,U$，也允许 $H$ 为空。现在只用**一份**随机顺序，在 $U$ 内做贪心得 $R$，最后按式 (5) 恢复代表。下列 $F_i^{\rm miss}$ 始终指最终 $M(R)$ 的实际漏项，$X$ 为实际漏项数。$H$ 必中。

**单项上界。** 对 $i\in B$ 固定外边全集 $U\setminus Q_i$。令 $b_i(S)$ 是 $S\subseteq Q_i$ 内每条边都至少有一条更早外邻的概率。实际漏项必满足这个条件，反之未必。对 $S\ne\varnothing$ 取有接触的外边集 $D_i(S)$，按相关边中最早的一条分解，得

$$
 b_i(\varnothing)=1,\qquad
 b_i(S)=\frac{\sum_{f\in D_i(S)}b_i(S\setminus N(f))}
 {|S|+|D_i(S)|}.
$$

使用的是项目《用随机顺序同时击中危险结构》的递推。因 $U\cap P_i=Q_i$，外邻仍至多 $k-1$。可取 $b_i=b_i(Q_i)$。对 $k\ge2$ 也可用 $b_i=3^{-|Q_i|/(2k-2)}$。为验证后式，若 $n=|S|$，某一外边碰 $l$ 条，归纳代入时增加因子 $3^{l/(2k-2)}\le1+l/(k-1)$，这是指数函数在端点间的弦界。各 $l$ 合计至多 $(k-1)n$，代回即得。

**实际双漏下界。** 对想同时漏掉的 $i,j$，在 $U\setminus(P_i\cup P_j)$ 内寻找一份匹配 $Z_{ij}$，使

$$
 Q_i\cup Q_j\cup\bigl(Y\cap(P_i\cup P_j)\bigr)
 \subseteq \bigcup_{z\in Z_{ij}} N(z).
$$

要求覆盖旧代表，是为了防止式 (5) 把漏项补回来。若每个 $z$ 比它在 $U$ 内所有邻边都早，贪心必接受全部 $Z_{ij}$，两项同时真的漏掉。由式 (4) 所用的同向单调性，

$$
 \Pr(F_i^{\rm miss}\cap F_j^{\rm miss})\ge
 c_{ij}:=\prod_{z\in Z_{ij}}\frac1{1+|N(z)\cap U|}.
$$

找不到证据取零。不同对的 $Z_{ij}$ 可以不同，随机策略始终相同。不同对的证据可以互斥，下面只用期望的线性性。若一条阻挡边能管两项，只需一次最早事件。

**合计。** 对余项编号上的任意森林 $T_0$，某个样本中失败点诱导的森林有至多 $(X-1)_+$ 条边。于是逐样本恒等式和 Hunter 型森林界给

$$
 \Pr(X=0)=1-\mathbb E X+\mathbb E(X-1)_+
 \ge 1-\sum_{i\in B} b_i+\sum_{ij\in E(T_0)} c_{ij}. \tag{8}
$$

所以当上界之和恰为一时，找到一份正概率的双漏匹配证据就够。超过一时，补偿总额严格大于超出量也够。最大权生成森林是这一类下界的最佳选择。只让两项的替代阻塞同时发生不能作为上述 $c_{ij}$ 的证据。

若右端算出下界 $\epsilon>0$，每轮独立执行同一试验，保留漏项最少的一整份匹配。当前最优漏项数为 $x>0$ 时，下一步条件期望至多 $(1-\epsilon)x$，因为至少以 $\epsilon$ 直接降到零，其他时候不会变坏。故最终释放全部临时位的期望轮数至多 $1/\epsilon$。固定做 $r$ 轮使 $(1-\epsilon)^r<1/m$，每项最终漏率都严格过线。没有断言在每个失败族上都能找出这样的 $\epsilon$。

## 10　临时位有多少，能否接到项目的低阶目标

给出一个不要求全局四色、也不限制 $m$ 的上界。继续用 §8.1 的记号，允许 $H$ 为空。把 $B$ 取成除 $H$ 以外的全部危险结构，或先忽略所有经过某个顶点集 $W$ 的余项，再将剩下的记为 $B$。对空族取并集为空。令

$$
 \delta=\max_{S\subseteq B}\bigl(|S|-w^*(F_S)\bigr),\qquad d=\lfloor\delta\rfloor .
$$

**临时位引理。** 存在一份真实匹配满足 $H$ 且在 $B$ 里至多漏 $d$ 项。对按包含极大扩充后的匹配 $M$，记 $\nu_a(M)$ 为余图中两两顶点不交的极小不可染子图的最大个数。则

$$
 \min_{M\ \text{极大}}\nu_a(M)\le |W|+\lfloor\delta\rfloor . \tag{9}
$$

**证明。** 在辅助超图里增加 $d$ 个与母图无关的不同符号 $u_1,\ldots,u_d$。每个 $Q_i$ 都允许暂取其中任何一个单元素集合 $\{u_j\}$。对任一非空 $S$，这些单元素与所有原边、其他单元素都不交。宽度规划中每个单元素恰贡献一，重复列合并后仍只贡献一。因此新宽度是 $w^*(F_S)+d>|S|-1$。这里必须使用允许不同边大小的 Aharoni–Berger–Meshulam 定理 1.5。把临时位换成普通二元边会把每个贡献降到 $1/2$。

所得不交代表至多用 $d$ 个临时符号。删除全部临时代表，只把真实边传给式 (5)。原表没有增加颜色。临时代表对应的项可能依然漏掉，也可能由同一真实边顺带命中。扩充到极大只会增加命中。余图中的任何极小坏结构也是原来删色问题中的极小坏结构，因为它及其真子集上的表没有变化。顶点不交的一批中，经过 $W$ 的至多 $|W|$ 个，其余至多 $d$ 个，证毕。

$W=\varnothing$ 且 $d=0$ 时得到全中。若 $d>0$，式 (9) 只给余量上界，没有把一份带临时符号的方案当作合法全染。式 (9) 也可用易算的逐族下界 $|F_S|/(2k)$ 替换 $w^*(F_S)$，代价是上界可能变差。最大化仍要考虑所有子族。

**通向全局证明的条件。** 沿用项目《跨匹配反证与全称目标》§§1、7 所述序列和分母 $s$，在一般度数版本取同岸匹配边数，在三列表另一版本取异表点数。若在相应序列上总能选到一个色、一个例外顶点集和可满足的 $H$ 及其代表，使 $|W|+\lfloor\delta\rfloor=o(s)$，则由式 (9) 及该稿的归约得到相应结论。这一句以该归约成立为前提，本文没有独立复核该稿，更没有证明所需估计。也可用空的 $H$，或只取通过 §7.2 确认可行的部分。全图色域超过四时，不能仅凭每个点看到至多四色套定理一。

**为什么这个上界仍可能太大。** 宽度定理追求不同的代表。真实匹配的一条边可以同时满足很多项。比如在抽象候选系统中，许多项共享一个位置时，可能只需一个真实代表，互不相同的代表却严重不足。即使先删去包含冗余，仍会出现共享。例取一条公共边 $e$ 与一批彼此共端的私有边 $f_i$，各集为 $\{e,f_i\}$，$e$ 和私有边不相交。一条 $e$ 就能全中，而不同代表至多两条。这个说明用的集合系统没有声称可实现为三列表危险结构。

**下一道问题。** 当式 (6) 失败时，能否直接从同一份小宽度证据找出一个能同时接替多项的真候选，或在全部单漏见证之间搬动责任，迫使这批失败项经过很少的顶点？需要控制的是接替后新损失的项和最后剩下的互不相交坏块。固定五项的程序没有给出这种规模估计。

## 11　资料、用到的范围和复核次序

本轮推进前检索了 [arXiv 两种拼写](https://arxiv.org/search/?query=%22list+edge+colouring%22+OR+%22list+edge+coloring%22&searchtype=all&order=-announced_date_first&size=50)、Palomar 修订 4680 的 [colouring](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 与 [coloring](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、GitHub、彩虹匹配、独立横截、部分横截与极小不可满足性资料。未检出直接解决一般静态问题或本文五项情形的既有证明。检索不穷尽，不作为新颖性证明。

- [Aharoni、Berger、Meshulam 的论文](https://doi.org/10.1007/s00039-005-0516-9)已发表于 2005 年。核对[作者稿定理 1.5 及 §5 的证明](https://arxiv.org/abs/math/0312482)，使用按交集大小加权的分数宽度、允许重边及不等大小超边。§§8、10 直接用该版本。§10 的临时单元素是辅助超图对象。
- [Haxell–Wdowinski](https://arxiv.org/abs/2305.10595) 定理 7、引理 12、定理 13 给 §4.1 的拓扑工具。[Haxell–Mittal–Zhao](https://arxiv.org/abs/2506.09515) 定理 1.1 研究有界度分部图的部分独立横截，其块大小和分划要求不能直接套给共用边的候选族。[Wdowinski](https://arxiv.org/abs/2401.06029) 定理 1、2、14 和 §2.2 提供彩虹匹配的充分条件及边界，复制边后不能继续把副本图的最大度当作原图最大度。
- [Hunter 森林界的文献来源](https://doi.org/10.1017/S0021900200104164)。本文的式 (8) 已逐样本证明。没有把经典 Janson 不等式、独立事件公式或未经验证的重抽假设用在贪心漏项上。
- [一般题面源码](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位。[在线 G8 的固定版本源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)区分静态三与在线四。部分原始下载入口返回 503，改由 jsDelivr 核对文件内容，未独立编译外部 Lean。
- 项目依赖与启发来自 A53 目录内 LECC_KELSHI_OVERLAP.md §§2–5、LECC_KELSHI_TRIPLES.md §§1–3、LECC_KELSHI_GAPS.md §2、LECC_PROBABILITY_MATCHING.md §§1–3、LECC_MATCHING_GAME.md §§1–5、LECC_MATCHING_PARKING.md 和 LECC_MATCHING_COMPENSATION.md §§2–4。本文重述所需局部论证并处理多重图情况。低阶目标对接另见 LECC_KELSHI_PACKING.md §§1、7。
- 复核可先查 §3 的平行边与完整四、五候选，接着查 §4.2 的复制及 §5.4 的完整标志。再把代码中的每条剪枝与手证对照，最后重放 ZIP。此前无三角形计算及早期草稿中的不完整记录均未作为最终证明输入。

## 附录　标准库重放程序及证书生成器

下方附完整 Python 代码，便于只拿到本文时审读或重新生成证书。保存为 check_matching_five.py。直接回放需配套 ZIP 中的六个压缩文件。可选的 C++ 加速器不参与默认检查。

~~~python
"""Five obstructions in a loopless subcubic multigraph. CPython >= 3.10.
Default: regenerate all cases and verify the compressed RUP records, no solver.
--make: produce the records in a fresh directory with python-sat installed.
--part K: handle only the cases with exactly K blocks of size three.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse, gzip, json, time

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

I = range(5)
R = range(3)
bits = [tuple(i for i in I if m & (1<<i)) for m in range(32)]
order = [32*len(bits[m])+m for m in range(32)]
renames = [tuple(sum(1<<p[i] for i in bits[m]) for m in range(32))
           for p in permutations(I)]
labels = sorted((m for m in range(1,31) if len(bits[m])>=2),
                key=order.__getitem__, reverse=True)

def blocks(s):
    return [{x for x,m in enumerate(s) if m & (1<<i)} for i in I]

def samples(k):
    # The first k blocks have size 3. Preserve ALL memberships in the sample.
    target = [3]*k + [4]*(5-k)
    perms = [q for q in renames if all(target[bits[q[1<<i]][0]]==target[i] for i in I)]
    def grow(lo, pre, ct):
        singles = [1<<i for i in I for _ in range(target[i]-ct[i])]
        yield tuple(pre+singles)
        for j in range(lo,len(labels)):
            m = labels[j]
            if not any(ct[i]<target[i] for i in bits[m]):
                continue
            if any(i<k and ct[i]==3 for i in bits[m]):
                continue
            if len(bits[m])==4 and (m in pre or sum(len(bits[a])==4 for a in pre)>=2):
                continue
            counts = ct.copy()
            for i in bits[m]:
                counts[i] += 1
            if any(all(counts[i]>target[i] for i in bits[a]) for a in pre):
                continue
            new = pre+[m]
            key = [order[a] for a in new]
            if any(sorted([order[q[a]] for a in new],reverse=True)>key for q in perms):
                continue
            yield from grow(j,new,counts)
    yield from grow(0,[],[0]*5)

def possible(s,P):
    if any(len(p)>8 for p in P):
        return False
    if any(len(p)==3 and p<=q for i,p in enumerate(P) for j,q in enumerate(P) if i!=j):
        return False
    for x,m in enumerate(s):
        if len(bits[m])<3:
            continue
        rest = [P[i] for i in bits[31^m]]
        def ok(W):
            return (len(W)<=4 and all(len(W-P[i])<=2 for i in bits[m])
                    and not any(len(p)==3 and p<=W for p in P))
        if any(ok(p) for p in rest):
            continue
        if len(rest)<2:
            return False
        D,E = rest
        # If both blocks survive, they must be disjoint and completely
        # adjacent. Any surviving representative has <=2 external neighbours.
        if len(D|E)>8:
            return False
        common = D&E
        if not any(ok(common.union(w)) and len(D-common-set(w))<=2
                   and len(E-common-set(w))<=2
                   for j in range(5-len(common)) for w in combinations(D^E,j)):
            return False
    return True

class Formula:
    def __init__(self,s,P,full):
        self.s,self.P,self.full = s,P,full
        self.V = V = range(len(s))
        self.edges = list(combinations(V,2))
        a = self.adj = [[0]*len(s) for _ in V]
        for k,(x,y) in enumerate(self.edges,1):
            a[x][y] = a[y][x] = k
        self.nvars = len(self.edges)+3*len(s)
        C = self.C = []
        def cover(t,covered):
            if covered==31:
                C.append([a[x][y] for x,y in combinations(t,2)])
                return
            i = bits[31^covered][0]
            for z in sorted(P[i]):
                if any(s[x] & ~s[z] == 0 for x in t):
                    continue
                cover(t+[z],covered|s[z])
        cover([],0)
        for p in P:
            out = [x for x in V if x not in p]
            if len(p)==3:
                C.extend([-a[x][y] for y in sorted(p)] for x in out)
            triples = list(combinations(out,3))
            for x in sorted(p):
                C.extend([-a[x][y],-a[x][z],-a[x][w]] for y,z,w in triples)
        r = self.row
        C.append([r(0,0)])
        for x in V:
            C.append([r(x,i) for i in R])
            for i,j in combinations(R,2):
                C.append([-r(x,i),-r(x,j)])
        for x,y in self.edges:
            for i in R:
                C.append([-a[x][y],-r(x,i),-r(y,i)])
        for idx,p in enumerate(P):
            if len(p)==3:
                for x,y,z in permutations(sorted(p)):
                    for i in R:
                        C.append([-r(x,i),-r(y,i),r(z,i)])
                if any(j!=idx and len(q)==3 and p&q for j,q in enumerate(P)):
                    x,y,z = sorted(p)
                    for i in R:
                        C.append([-r(x,i),-r(y,i)])
    def row(self,x,i):
        return len(self.edges)+3*x+i+1
    def refine(self,model):
        # Positive variable numbers, only a device to propose valid clauses.
        # The checker regenerates each clause from scratch.
        V,P,a,r = self.V,self.P,self.adj,self.row
        assert all(type(v) is int and 1<=v<=self.nvars for v in model)
        m = set(model)
        nbr = [{y for y in V if a[x][y] in m} for x in V]
        row = []
        for x in V:
            i, = [i for i in R if r(x,i) in m]
            row.append(i)
        for x in V:
            if len(nbr[x])>4:
                yield [-a[x][z] for z in sorted(nbr[x])[:5]]
            for y,z,w in combinations(sorted(nbr[x]),3):
                if z not in nbr[y] and w not in nbr[y] and w not in nbr[z]:
                    yield [-a[x][y],-a[x][z],-a[x][w],a[y][z],a[y][w],a[z][w]]
        for x,y in self.edges:
            f = sorted(nbr[x]&nbr[y])
            if len(f)>=4:
                yield [-a[k][h] for k in (x,y) for h in f[:4]]
            if len(f)>=3 and y in nbr[x]:
                yield [-a[x][y]]+[-a[k][h] for k in (x,y) for h in f[:3]]
        for i,p in enumerate(P):
            out = {x:nbr[x]-p for x in p}
            if self.full==31:
                for x in sorted(p):
                    if not out[x]:
                        yield [a[x][y] for y in V if y not in p]
            if len(p)!=3 and not (self.full & (1<<i)):
                continue
            if len(p)==3:
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            yield [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                if len({row[x] for x in p})==1:
                    for j in R:
                        touches = [(x,y) for x in sorted(p) for y in sorted(out[x]) if row[y]==j]
                        if len(touches)>2:
                            yield ([-r(x,row[x]) for x in sorted(p)]+[-a[x][y] for x,y in touches[:3]]
                                   +[-r(y,j) for x,y in touches[:3]])
            if len(p)==4:
                # A complete 2+2 block omits row j. A rainbow triple
                # through x in this block cannot have an external j-neighbour
                # at x: the two alternating continuations would disagree.
                rr = {row[x] for x in p}
                if len(rr)==2 and all(sum(row[x]==h for x in p)==2 for h in rr):
                    j, = set(R)-rr
                    for t in P:
                        if len(t)!=3 or len({row[z] for z in t})!=3:
                            continue
                        for x in sorted(p&t):
                            for y in sorted(out[x]-t):
                                if row[y]==j:
                                    yield [-a[x][y],-r(y,j)]+[-r(z,row[z]) for z in sorted(p|t)]
                delayed = {}
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            delayed[x] = [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                for x,d in delayed.items():
                    q = p-{x}
                    if len({row[y] for y in q})==2:
                        yield d+[-r(y,row[y]) for y in sorted(q)]
                    for y,e in delayed.items():
                        if x<y and y not in nbr[x]:
                            yield d+e+[a[x][y]]
            if len(p)>=5:
                later = {}
                for x in sorted(p):
                    for y,z in combinations(sorted(out[x]),2):
                        if row[y]==row[z]:
                            later[x] = [-a[x][y],-a[x][z],-r(y,row[y]),-r(z,row[z])]
                for size in (len(p)-3,len(p)-2):
                    for t in combinations(later,size):
                        if any(y in nbr[x] for x,y in combinations(t,2)):
                            continue
                        d = [v for x in t for v in later[x]]+[a[x][y] for x,y in combinations(t,2)]
                        q = p-set(t)
                        if len(q)==2:
                            yield d
                        elif len({row[x] for x in q})==2:
                            yield d+[-r(x,row[x]) for x in sorted(q)]
            if len(p) in (4,5) and all(len(out[x])==2 for x in p):
                # If p=4, one external edge sees all four. If p=5, the
                # outer contact sizes are 4,3,3. Only forbid the certified
                # contacts. The degree bound forces all remaining contacts absent.
                h = sorted((len(nbr[y]&p) for y in V if y not in p),reverse=True)
                if (len(p)==4 and 4 in h) or (len(p)==5 and h[:3]==[4,3,3]):
                    yield [-a[x][y] for x in sorted(p) for y in sorted(out[x])]

def make_record(F):
    from pysat.solvers import Glucose4
    with Glucose4(bootstrap_with=F.C,with_proof=True) as solver:
        cuts = []
        while solver.solve():
            model = [v for v in solver.get_model() if v>0]
            extra = list(F.refine(model))
            if not extra:
                return None
            cuts.append(model)
            solver.append_formula(extra)
        proof = []
        for line in solver.get_proof():
            if line and not line.startswith('d'):
                c = list(map(int,line.split()))
                assert c.pop()==0
                if c:
                    proof.append(c)
        return [cuts,proof]

def rup(n,clauses,proof):
    # Watch two literals per clause. Falsify the next proposed clause,
    # propagate all units, and require conflict. Ignore proof deletions.
    watch = [[] for _ in range(2*n+1)]
    units = []
    def add(c):
        if len(c)==1:
            units.append(c[0])
        elif c:
            watch[c[0]].append(c)
            watch[c[1]].append(c)
    for c in clauses:
        if not c:
            return
        add(list(dict.fromkeys(c)))
    def conflict(c):
        value = [0]*(2*n+1)
        queue = units+[-v for v in c]
        for v in queue:
            if value[v]:
                if value[v]<0:
                    return True
                continue
            value[v]=1
            value[-v]=-1
            w = watch[-v]
            j = 0
            while j<len(w):
                d = w[j]
                if d[0]==-v:
                    d[0],d[1] = d[1],d[0]
                assert d[1]==-v
                if value[d[0]]>0:
                    j+=1
                    continue
                for k in range(2,len(d)):
                    if value[d[k]]>=0:
                        d[1],d[k]=d[k],d[1]
                        watch[d[1]].append(d)
                        w[j]=w[-1]
                        w.pop()
                        break
                else:
                    if value[d[0]]<0:
                        return True
                    queue.append(d[0])
                    j+=1
        return False
    for c in proof:
        assert all(type(x) is int and 1<=abs(x)<=n for x in c)
        assert conflict(c), ('not RUP',c)
        add(list(dict.fromkeys(c)))
    assert conflict([]), 'no final contradiction'

def accelerate():
    import ctypes as ct
    from array import array
    import sys
    name = 'fast_five.dll' if sys.platform=='win32' else 'fast_five.so'
    check = ct.CDLL(str(Path(__file__).resolve().with_name(name))).verify
    check.argtypes = [ct.c_int,ct.c_int,ct.POINTER(ct.c_int),ct.c_int]
    check.restype = ct.c_int
    def fast(n,clauses,proof):
        data = array('i')
        assert data.itemsize==ct.sizeof(ct.c_int)
        for c in clauses:
            data.extend(c)
            data.append(0)
        for c in proof:
            assert all(type(v) is int and 1<=abs(v)<=n for v in c)
            data.extend(c)
            data.append(0)
        data.append(0)
        assert len(data)<2**31
        rc = check(n,len(data),(ct.c_int*len(data)).from_buffer(data),len(clauses))
        assert rc==1, ('RUP verification failed',rc)
    return fast

def propose(s,full):
    return make_record(Formula(s,blocks(s),full))

def run(k,create,pool):
    path = Path(__file__).with_name('matching_five_%d.jsonl.gz'%k)
    stats = Counter()
    start = time.time()
    with gzip.open(path, 'xt' if create else 'rt',encoding='ascii',compresslevel=4) as file:
        def excluded(s,full):
            P = blocks(s)
            if not possible(s,P):
                stats['fast']+=1
                return True
            if create:
                rec = pool.apply(propose,(s,full))
                file.write(json.dumps(rec,separators=(',',':'))+'\n')
            else:
                rec = json.loads(next(file))
            if rec is None:
                stats['open']+=1
                return False
            if not create:
                F = Formula(s,P,full)
                cuts,proof = rec
                for model in cuts:
                    F.C.extend(F.refine(model))
                try:
                    rup(F.nvars,F.C,proof)
                except AssertionError:
                    print('failed',s,full,stats,flush=True)
                    raise
            stats['rup']+=1
            stats['added']+=len(rec[1])
            return True

        def close(s,available,depth):
            stats['depth'+str(depth)]+=1
            if excluded(s,31):
                pass
            else:
                raise RuntimeError(('unresolved complete pattern',s))
            possible_masks = [m for m in available
                              if all(sum(a>>i&1 for a in s)<8 for i in bits[m])]
            full = (1<<k)-1
            while possible_masks:
                live = [m for m in possible_masks if not excluded(s+(m,),full)]
                newfull = 31
                for m in live:
                    newfull &= ~m
                if not live or excluded(s,newfull):
                    return
                possible_masks = live
                if full==newfull:
                    break
                assert (newfull|full)==newfull
                full = newfull
            for j,m in enumerate(possible_masks):
                close(s+(m,),possible_masks[j:],depth+1)

        for s in samples(k):
            stats['root']+=1
            # Save two positions via one label of size at least three,
            # or via two distinct edges with non-singleton labels.
            if len(s)>18-k:
                stats['size']+=1
                continue
            if not excluded(s,(1<<k)-1):
                stats['refine']+=1
                close(s,[m for m in range(1,31) if not m & ((1<<k)-1)],0)
            if stats['root']%20000==0:
                print(k,stats,round(time.time()-start,1),flush=True)
        if not create:
            assert file.readline()==''
    print('OK',k,stats,round(time.time()-start,1),flush=True)
    return stats

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--make',action='store_true')
    parser.add_argument('--part',type=int,choices=range(6))
    parser.add_argument('--fast',action='store_true',help='use locally compiled RUP verifier')
    args=parser.parse_args()
    if args.fast:
        rup=accelerate()
    for part in ([args.part] if args.part is not None else range(5,-1,-1)):
        if args.make:
            import multiprocessing
            with multiprocessing.Pool(1,maxtasksperchild=220) as pool:
                run(part,True,pool)
        else:
            run(part,False,None)
~~~
