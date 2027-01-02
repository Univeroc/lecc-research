# 固定空边，换一份删边解

2026-12-26 · 空边传播续作 · 基线 4eea86e · AI 辅助内部稿，尚无独立外审或 Lean 验收

**主要结果。** 沿用[三口稿 §1 结论甲](LECC_THREE_CONTACTS.md)的原极小类 $\mathcal C_4$，固定缺度点旁的一条边 $e_0$。在所有 $G-e_0$ 的列表解里，选一份使空边能到达的**边数最多**的解。若可达区域同表，它就至少有四个外侧接触点。无需允许五色星，也没有换一张极小图。

理由很具体。三接触例外只有 14 条内边。若它出现，能保持同一张图、同一套列表、同一条初始空边，另选一份删边解，使空边至少能到达 15 条边。新区域还一定是异表区域。两份删边解不要求彼此可由空边移动抵达。

| 问题 | 本稿答案 | 未覆盖的量词 |
|---|---|---|
| 旧 13 点与 27 点起点修复时，最少改多少条外边 | 分别为 2 和 1，后者覆盖原稿指定的六个起点 | 以最终颜色计，不限制内部重染，不计算移动次数 |
| 能否总只改常数条外边 | 有 $27+18m$ 点的可染例，最小代价恰为 $6m+1$ | 这些图没有假设坏图极小性 |
| 在原局部四色极小类能否绕过 11 点例外 | 对同一条空边换起点即可。§3 给出外侧存在性、内部图分类与五条移动序列 | 没有证明任意起点都不存在这个例外 |
| 能否直接排除某些口表 | §4 给出原极小类内另一条充分条件 | 未排除全部口表，未解决异表可达区域和四处以上接触 |

**在线检查**　先读完整列表，再在全部删边解上取最大值，使用静态信息。

**核定向检查**　只用普通三分解、精确边界约束和极小性，不需要全局核完美定向。

**DP 检查**　同色传递、统一换名和唯一供色都要求同一真色在两端一致。扭转对应时不能照搬。

## 1　定义与两个起点的实际修复代价

沿用[空边传播 §2](LECC_HOLE_PROPAGATION.md)及[普通分解稿 §§1–3](LECC_HOLE_DECOMPOSITION.md)。$G$ 简单，每边给三元表。状态 $\sigma$ 恰有一条空边，其余边已从表中正常取色。若已染邻边 $j$ 的颜色在空边 $i$ 的表中，并且只在 $i$ 的已染邻边中出现一次，可把该色移给 $i$，擦去 $j$。这是可逆操作。用 $H_\sigma$ 表示仅靠这种移动能空过的边及其端点。外边为 $E(G)\setminus E(H_\sigma)$，包括可能两端都在区域内的弦。接触点是 $d_G(v)>d_{H_\sigma}(v)$ 的区域内顶点，记为 $X_\sigma$。

对有完整列表解的图，定义

$$
\rho(\sigma)=\min_{\psi\text{ 为完整列表解}}
\#\{h\notin E(H_\sigma):\psi(h)\ne\sigma(h)\}.
$$

无完整解时约定为 $+\infty$。这个量取决于外侧同时能实现什么。可达分量内的全部状态有相同外侧、相同 $H$，故代价相同。它允许最终解与起点位于完全不同的重染分量。

### 1.1　13 点，恰改两条外边

旧稿内部九点的十二条边和起点按下列顺序书写，0 表示空边。下文用 $xy$ 表示两个个位数点间的边。

~~~text
16 02 34 05 47 12 36 15 67 04 58 78
 1  1  1  2  2  2  2  3  3  3  0  1
~~~

外边顺序为 $(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)$，起点外色 $3,3,1,2,2,1$。所有表为 $123$。旧稿已给出六圈证明及 64 状态核对，$H$ 恰为上述内部十二边。

内部的 $2,3,8$ 是仅有的二度点。九为奇数，每个匹配所缺点数为奇数，缺口总数为三，所以三点必须各缺不同色。前两条外边不能仍同为 3。若只改其中一条，其外端 9 或 10 的另外两边仍占据 1 和 2，无法改色。故 $\rho\ge2$。取完整内部色串 $112212332313$ 和外色 $3,1,1,2,2,3$，逐点正常，恰改 $(3,10)$、$(12,10)$。因此 $\rho=2$。附录还列出全部四种最优外侧改法。

### 1.2　27 点，六个指定起点都恰改一条外边

复制上述九点内部三份 $H_i$，下标模三。$g_i$ 连接第 $i$ 份的 2 和下一份的 3。令 $(d_0,d_1,d_2)=(2,4,3)$，各 $g_i$ 表为 $234$，第 $i$ 份内部表统一为 $P_i=\{1,d_{i-1},d_i\}$。正常全图解可令 $g_i=d_i$，再把各份内部完整解统一换名。普通行另取三个不同行分给三条连接边，同样可扩张。

对目标份 $i$，把 $g_{i-1}$ 改为 $d_i$，故目标份两口均用 $d_i$。沿用原稿附录的首个字典序可行内部换名，并选择空 $58$ 或 $78$。旧稿证明可达区域正好是目标份。保留两口同色无内部解，所以 $\rho\ge1$。现把 $g_i$ 改为 $d_{i-1}$。这在 $234$ 中，却不在 $P_{i+1}$ 中，所以下一份一条边也不用改。目标份两端所需缺色不同，可以完整换名。由此 $\rho=1$。这个改法也适用于上述外口配法下其余两份的任意合法内部选择。附录对原稿六个指定起点穷尽了一条外边的改法。

## 2　外侧代价可以线性增长

**定理。** 对每个 $m\ge0$，有连通、简单、无三角形、给定普通三色分解且有实际列表解的图，顶点数 $27+18m$、边数 $39+27m$。保留三处缺度点、全局四色、四种三表及不可等量二分。每个缺度点旁的两条边均可各选到一份删边解，使可达区域仍只有十二边，而

$$
\rho=6m+1=\frac{|V(G)|}{3}-8 .
$$

**构造。** 将 §1.2 的每条连接边换成一条由 $m$ 个 $K_{3,3}-00$ 串成的链。两岸编号均为 $0,1,2$，从所删边的两个端点各接一条接线，相邻件共用一条接线，链上一切边都给 $234$。链含 $8m$ 条内部边和 $m+1$ 条接线。$m=0$ 时就是原连接边。各链内部全为新点，外部旧点度数不变，简单性、无三角形性和规模从构造直接得出。

在任一完整件的六点中，每色使用六个端点，内部边各占两个端点，故两个接线必同色。反过来任意同色都可延拓，只须把 $00$ 临时补回，使用三阶拉丁方。普通三行也按同样办法穿过。按 §1.2 的起点给每条链赋对应接线色，内部任意扩张。原区域的边只能看见两条相邻接线，颜色与原例完全相同，任何第一次移到接线的动作在原图也合法。因此没有第一次越界，$H$ 不变。四种三表仍出现，每表同样项数会强制四色同侧。

**单件精确代价。** 将两个接线色一起由 $a$ 改为 $b\ne a$。补回 $00$，得到两个三阶拉丁方。任一变化的行或列至少变两格。若总变化格数小于六，则变化落在至多两行两列中，只能恰是一个交替双色 $2\times2$ 方块。三阶拉丁方无此方块，因为两行剩下的第三格会相同。因此至少六格不同，扣掉虚格 $00$，至少改五条内边。交换整个方阵中的 $a,b$ 恰改六格，故五条可达。这个论证适用于起始件的任意填法。

**合计。** 两条目标接线至少一条要改。改一端就必须改全链 $m+1$ 条接线和每件至少五条内边，共至少 $6m+1$。照 §1.2 改 $g_i$ 所在的整条链，逐件交换这两个色，重填目标份，不碰外侧其他边，即达下界。这里求的是同一份完整解的代价。它排除普遍常数上界，也排除对任意可染起点的次线性最坏情形保证。若先把同表传色链精确压回单边，代价会降回一，故不能推出不可压缩图也有此下界。

<a id="maximal"></a>
## 3　对同一条空边换起点，绕过原极小类的十一点例外

### 3.1　量词和依赖

设 $\mathcal C_4$ 非空。它由连通、简单、无三角形、普通三边可染、有缺度点、每点关联表的并集至多四色、静态三列表无解的图表对组成。先最小化点数，再最小化边数。此处与[三口稿 §1](LECC_THREE_CONTACTS.md)完全相同。所有下述推导均在这一个极小类内进行。

**定理。** 在上述极小图 $G$ 中，任取缺度点 $p$ 和一条关联边 $e_0$。在所有 $G-e_0$ 的列表解里，选择 $|E(H_\sigma)|$ 最大者。那么

$$
H_\sigma\text{ 中的表不全相同}\quad\text{或}\quad |X_\sigma|\ge4 .
$$

删边解存在由原稿的极小性论证保证。最大值在有限集合上取得。这里最大化的是可空过的边数，不是状态数，也不要求能从给定起点移动到最大者。

本节使用同日提交 4eea86e 的[结论甲及其 §6 有限检查](LECC_THREE_CONTACTS.md)，未重新证明全部前置归约。若同表且接触点少于四，则必是三处接触。记内部表为 $P$。$H=H_\sigma$ 有十一点，五个二度点，其余六个三度点，故有十四条边。三接触点在 $H$ 内构成二边路，另两个二度点为 $G$ 中的缺度点，且均只邻接 $H$ 的三度点。三条口边通往三个互异外端，所有普通分解在三口缺行互异。记口表 $Q_j$、外端 $r_j$。对任意不相邻外端对，有

$$
|P\cup Q_i\cup Q_j|=5. \tag{2}
$$

所以至少两张口表不同于 $P$。下文证明，只要有这样的起点，就有同一 $e_0$ 的另一份起点能到达至少十五条边，而且其中包含异表。

### 3.2　为何可以只检查一种带标记的内部图

把接触点路记作 $x-y-z$，在两端接向其余八点的边为 $xa,zb$。它们通向 $H$ 内三度点，因为所有非接触二度点只邻三度点，且 $xz$ 会造三角形。删去 $x,y,z$ 留下 $K$。

**关键事实。** 在 $K$ 的任意普通三染中，$xa,zb$ 若能接回而在 $a,b$ 处合法，就不能取不同色。否则设这两条边取 $A,B$，令 $xy=B,yz=A$，就使三口同时缺第三色，违反缺行必须互异。这个论证允许 $a=b$。若 $a=b$，由 $H$ 原有普通染色这两边必异色，立即矛盾。所以 $a\ne b$。若 $K$ 不连通，每个分量都须接到 $a$ 或 $b$，分别换名就能令两边异色，亦矛盾。

故 $K$ 是连通简单无三角形八点图，四个二度点为 $a,b$ 和两个缺度点，另四点三度。它可普通三染，且在**每份**普通三染中 $a,b$ 缺色相同。附录用固定度序列 $2,2,2,2,3,3,3,3$ 枚举带标号图。前两点固定为接入处，后两个二度点为缺度点。每一步只决定当前点与编号较大者的边，按剩余度选子集，拒绝三角形，最后检查连通。每张满足条件的带标号图恰有一条生成路径。对每图只固定第一条边的色，穷尽其余色，遇到缺色不同的见证即可排除。2,052 张图中保留 24 张，恰等于下图删去接触点后，在分别保持三组点身份的 $2!\,2!\,4!$ 种置换下产生的不同标号集合。程序比较集合相等，不靠计数猜同构。

由此可统一编号 $y=0,x=4,z=7$，$a=10,b=3$，缺度点为 1、6。内部十四条边如下，编号从零起。

~~~text
编号   0  1  2  3  4  5    6    7  8  9    10    11   12    13
边    04 07 15 18 26 28 (2,10) 37 38 39 (4,10)  59 (5,10) 69
~~~

### 3.3　用一份真实外部解改变两个端口的关系

关键是只要求 $x,z$ 这两个**路端**不被同一个 $P$ 内色同时占据。先不管中口。删去 $H$ 全部十一点及中口边，保留外部和路端两条口边的外端与原表。将路端两口接到[原稿 §3 七点异色件](LECC_THREE_CONTACTS.md)。具体取 $K_{3,3}$ 删一边，从所删边一个端点接第一口，另一个端点接一条新边到新点 $w$，在 $w$ 接第二口。八条内边和通向 $w$ 的新边均用 $P$。

- 原普通分解在两口不同行。把第一口的行传到 $w$，与第二口不同，就能扩张。新图简单无三角形，各点表并集至多四，因旧口表各自与 $P$ 合并至多四。
- 新图小了四点。含七点件的分量在 $w$ 缺度。若另有分量，必接触已删的中口外端，该点失去一边，仍缺度。每个分量都可用原极小性，故取得完整列表解。
- 若两口都取 $P$ 内色，六点件按奇偶性将第一口色传到 $w$，强制第二口异色。在中口外端从原表任选一个未用色补上，已有颜色至多两个。此时得到原图**同一份**外部着色，包括三条口边，暂不要求内部已填。

若三口中属于 $P$ 的那些颜色两两不同，把它们补成三个不同的缺色，再统一换名 $H$ 的普通分解，便得到全图解，矛盾。因此有一对口重复使用 $P$ 内色。路端之间已经排除这种重复，故恰好是中口与某一路端重复。交换左右命名，令重复者为 $0,4$。内部图上置换 $(2\,9)(3\,10)(4\,7)(5\,8)$ 交换左右，保持两个缺度点不动，此处只是选编号，不给外边换名。

将 $P$ 的三个真实名字依次记作 $1,2,3$，重复者为 1。若第三口取 $P$ 内色，则称它为 2，否则记为 $*$。于是口色按 $0,4,7$ 的顺序为 $(1,1,2)$ 或 $(1,1,*)$。两个情况都用同一组内部移动。

### 3.4　五条可以直接检查的移动路线

先在内部边 2 即 $(1,5)$ 留空。按 §3.2 的边序填

~~~text
2 3 0 3 3 1 2 1 2 3 3 2 1 1
~~~

它与刚才的外部解相容，点 7 的两条内部边用 3 和 1。三条口边按 $0,4,7$ 分别编号 14、15、16。每一行都从同一起点独立出发，数字表示依次要擦去的供色边编号。

~~~text
3 8
11 9
12 10 15
3 5 4 6
3 5 4 13 9 7 1 14
~~~

逐步检查，供色均在接收边的表内且只在一条已染邻边出现。以第三行为例，边 12 的 1 移到 2，边 10 的 3 移到 12，口边 15 的 1 移到 10。两条用到口边的路线都在第一次擦去口边时停止，不需要知道外端其他边的颜色。第三口若取 $*$，外色不在 $P$，不会给任何一次内部移动制造新冲突。

把初始空边 2 和五行中的编号取并，得到 $1,\ldots,15$，共十五条边。特别地，缺度点 1、6 的四条关联边 $2,3,4,13$ 都在其中。移动可逆，因此可先走到原来指定的 $e_0$，把此刻当成 $G-e_0$ 的新起点，再沿逆路回到边 2。到达这四条关联边都可选用尚未碰外口的前缀，故可以共用原先那一份新外侧解。

原来的可达边数为十四，现在至少十五，严格增大。口边 14、15 中至少有一张表不同于 $P$，由式 (2) 和每个 $Q_i$ 与 $P$ 合并至多四可知。故新区域是异表区域。至此证明定理。

**这里依赖的量词。** 新旧起点属于不同的移动分量，因为同一分量的可达区域必相同。没有构造从旧起点到新起点的单空边路径。若只给某个可染图上的任意起点，七点替换不能无条件调用极小性。新区域不一定包含全部十四条旧边，所以必须最大化边数，不能换成按集合包含极大。

## 4　若仍坚持处理任意起点，一条额外的口表限制

这节不用于 §3 的换起点证明。沿用十一点例外，固定一对不相邻外端 $r_i,r_j$，余口记为 $h$。写 $U=Q_i\cup Q_j$，由式 (2) 知 $|U|=4$ 或 5。因为两张口表各见至多一个 $P$ 外色，式 (2) 保证它们分别见到不同的表外色。

**附加判据。** 若 $|U|=4$ 且 $|U\cap Q_h|\ge2$，则这组口表不可能出现在原极小图的十一点例外中。也就是说，当两直连口漏掉同一个 $P$ 内色时，还必须检查第三口与它们并集的交，不能省去第二个条件。

**证明。** 选三元表 $R\subseteq U$，使 $Q_h\cap U\subseteq R$。因 $|Q_h\cap U|\ge2$，有 $|R\cup Q_h|\le4$。采用[三口稿 §6 的九点替换](LECC_THREE_CONTACTS.md)，直连口 $i,j$ 在一个新中心相会，第三口穿过该稿 §3 的八点传色件再到中心。保持三条口边原表。八点件内边和输出边全部给 $R$。新中心所见表并为 $U$，入口至多见四种色，另有缺度点。三个普通口色不同，普通着色可延拓。直连外端不相邻保证不造三角形。图由十一点换九点，原极小性给出实际解。

直连口色互异。若第三口色等于任一直接口色，则该色属于 $Q_h\cap U$，故属于 $R$。传色件会把这个色传到中心，与直连口冲突。故三口色彼此不同。限制到 $P$ 中的那些口色可以补成三个不同的缺色，统一换名读回原图，矛盾。

**为什么条件不能在本证明中省略。** 例如 $P=123,Q_i=124,Q_j=125,Q_h=136$。前两口合见四种色，却只与第三口共见 1。任何 $R\subseteq U$ 都使 $|R\cup Q_h|\ge5$。这仅是该判据达不到的表型，不是一张坏图。

## 5　对当前证明方向的影响

1. 若沿用原极小类，先固定需要研究的缺度点和关联边，再最大化可达边数。这样可以直接进入“异表或至少四接触”的分支。若将来需要**所有**删边解上的统一结论，仍须保留原十一点例外或使用另外的极小类。
2. 任意可染起点的外侧改动数没有常数上界。§2 的例子由可精确约掉的传色件产生，不能据此断言约去这些件后仍然需要线性改动。衡量一般论证时应区分实际边数与压缩后的约束数。
3. §3 证明的是换一份删边解之后可达区域变大。没有从新区域求出完整解，也没有证明可以无条件连续迭代。下一处缺口是当最优起点本来就异表，或同表且至少四处接触时，如何强制扩张或完成染色。未解决三列表全称命题和一般 LECC，未构造反例。

### 本轮查新和方法来源

2026-12-26 重新检索 list edge coloring / colouring、list chromatic index、edge choosability、edge recoloring / recolouring、recourse、augmenting subgraphs、multipoles、Tait coloring、fixable subgraphs、4-poles。查了 arXiv、Crossref、Zenodo、Palomar 及公开代码。未找到覆盖上述静态任意三表问题的通解，未查到直接给出本稿两个代价或换起点结论的资料。检索非穷尽，未断言首创。

- [Fiol–Vilaltella，期刊论文](https://doi.org/10.37236/3629)和[作者稿](https://arxiv.org/abs/1308.0480)给出多极子的状态、奇偶性及可约性。这里用逐色端点计数证明传色，并核对缩图是否仍有普通解、缺度及静态表解读回。
- [Cranston–Rabern，定义 1](https://arxiv.org/abs/1507.05600)允许对外部普通双色分量做交换。真实异表会阻断整条交换，本稿用较小图的实际列表解取得新外侧。[Sadeh–Kaplan v3](https://arxiv.org/abs/2602.09497v3)的动态改色代价针对 $\Delta+C$ 且 $C\ge1$，本稿只统计最终完整解在原可达区域之外改了多少条边。两种代价和可用色数均有差别。
- [Palomar 英式检索](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)与[改色检索](https://data.palomar-registry.org/api/v1/results?q=edge+recoloring)、[公开 LECC 题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)及[邻接和复扇 Lean 原始声明](https://raw.githubusercontent.com/jtraverso/vizing-adjacency-lemmas/ef2c05cff377f965f9274b578b96133bf42b52af/VizingAdjChallenge.lean)。题面仍有占位，复扇声明的普通图假设不能直接移到这里。没有重编外部项目。
- 探索时使用 nauty geng 和 NetworkX 检验小区域，发现十一点例外。同期 4eea86e 的三口稿已对三接触候选作出分类，本稿调用该结果。附录只复核后续所需的八点带标记分类及局部移动，避免把共用的前置结论算作独立验证。

## 附录　标准库复核

保存以下一个 Python 代码块即可执行。使用 Python 3.10 以上，开启断言。附录不依赖项目内模块。13 点、27 点可达区域的已知范围取自前稿，程序不重跑旧遍历。先固定这些区域，枚举外部改动不超过两条或一条时的全部选择，对内部作精确回溯。链的任意长度结论用 §2 手证，另抽查四个长度的全部六个指定起点。八点部分直接核对保留图与所有允许重标的集合相等。最后两条移出口的路径以接收边为准，终点外部的其他边无需输入。

~~~python
"""Python >=3.10. No third-party packages. Do not run with -O."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
P=(1,2,3)
def adj(E):
    return [{j for j,f in enumerate(E) if i!=j and set(e)&set(f)}
            for i,e in enumerate(E)]
def valid(E,L,t,holes=0):
    return (t.count(0)==holes and
            all((not x or x in B) for x,B in zip(t,L)) and
            len(E)==len(t)==len(L) and
            all(not t[i] or t[i]!=t[j] for i,S in enumerate(adj(E)) for j in S))
def move(t,N,L,i,j):
    assert t[i]==0 and j in N[i] and t[j] in L[i]
    assert sum(t[h]==t[j] for h in N[i])==1
    q=list(t)
    q[i],q[j]=q[j],q[i]
    return tuple(q)
def outside_cost(E,L,t,inside,lim):
    # All external changes up to lim. Recolour any number of inside edges.
    N=adj(E)
    O=sorted(set(range(len(E)))-inside)
    def fill(q,free):
        if not free:return tuple(q)
        def opt(i):return sorted(set(L[i])-{q[j] for j in N[i]})
        i=min(free,key=lambda i:(len(opt(i)),i))
        for c in opt(i):
            q[i]=c
            w=fill(q,free-{i})
            q[i]=0
            if w:return w
    for d in range(lim+1):
        good=[]
        for T in combinations(O,d):
            for colors in product(*(sorted(set(L[h])-{t[h]}) for h in T)):
                q=[0 if h in inside else t[h] for h in range(len(E))]
                for h,c in zip(T,colors):q[h]=c
                if not valid(E,L,q,len(inside)):continue
                w=fill(q,inside)
                if w:
                    assert valid(E,L,w)
                    good.append((T,colors))
        if good:return d,good
    raise AssertionError("no solution within limit")
core=[(1,6),(0,2),(3,4),(0,5),(4,7),(1,2),(3,6),(1,5),(6,7),(0,4),(5,8),(7,8)]
start=[1,1,1,2,2,2,2,3,3,3,0,1]
full=[1,1,2,2,1,2,3,3,2,3,1,3]
E=core+[(2,9),(3,10),(9,11),(11,10),(9,12),(12,10)]
L=[P]*18
t=start+[3,3,1,2,2,1]
assert valid(E,L,t,1) and valid(E,L,full+[3,1,1,2,2,3])
d,good=outside_cost(E,L,t,set(range(12)),2)
assert d==2
print('13:',d,good)
b=[2,4,3]
pal=[{1,b[i-1],b[i]} for i in range(3)]
E=[(x+9*i,y+9*i) for i in range(3) for x,y in core]
E+=[(9*i+2,9*((i+1)%3)+3) for i in range(3)]
L=[B for B in pal for _ in core]+[{2,3,4}]*3
def make(i,flip):
    colors=b.copy()
    if i!=None: colors[i-1]=colors[i]
    q=[]
    for j in range(3):
        for x,y,z in permutations(sorted(pal[j])):
            if j==i:
                if z!=colors[j]:continue
            elif (colors[j] in pal[j] and z!=colors[j]) or (
                  colors[j-1] in pal[j] and x!=colors[j-1]):continue
            q.extend([0,x,y,z][h] for h in (start if j==i else full))
            break
        else:raise AssertionError
    if flip:
        k=12*i+10
        q[k],q[k+1]=q[k+1],q[k]
    return q+colors
assert valid(E,L,make(None,0))
for i in range(3):
    for flip in (0,1):
        t=make(i,flip)
        S=set(range(12*i,12*i+12))
        assert valid(E,L,t,1)
        d,G=outside_cost(E,L,t,S,1)
        assert d==1 and ((36+(i-1)%3,),(b[i-1],)) in G
        print('27:',i,flip,d,G)
# Unit cost at a K3,3 with 00 distinguished as the virtual edge.
rows=list(permutations(P))
sq=[sum(M,()) for M in product(rows,repeat=3)
    if all(len(set(col))==3 for col in zip(*M))]
costs={min(sum(a!=b for a,b in zip(x[1:],y[1:])) for y in sq if y[0]==c)
       for x in sq for c in P if x[0]!=c}
assert len(sq)==12 and costs=={5}
print('squares:',len(sq),costs)
# A sharp witness for every length in the chain construction.
# Check small and longer samples. Edges on the two sides of a block are links.
def make_chain(m,i,flip):
    old=make(i,flip)
    new=make(None,0)
    # Keep other copies exactly as in old. The target alone takes the full assignment.
    new[:36]=[new[j] if j//12==i else old[j] for j in range(36)]
    A=E[:36];B=L[:36];s=old[:36];t=new[:36]
    for j in range(3):
        x,y=E[36+j]
        a,b0=old[36+j],new[36+j]
        for h in range(m):
            n=27+6*(m*j+h)
            A.append((x,n));B.append({2,3,4});s.append(a);t.append(b0)
            X=next(r for r in sq if r[0]==a-1)
            Y=min((r for r in sq if r[0]==b0-1),key=lambda r:sum(u!=v for u,v in zip(r,X)))
            for l in range(1,9):
                A.append((n+l//3,n+3+l%3));B.append({2,3,4})
                s.append(X[l]+1);t.append(Y[l]+1)
            x=n+3
        A.append((x,y));B.append({2,3,4});s.append(a);t.append(b0)
    assert len(A)==39+27*m and valid(A,B,s,1) and valid(A,B,t)
    assert sum(s[j]!=t[j] for j in range(len(A)) if j//12!=i)==6*m+1
for z in [0,1,3,8]:
    for i in range(3):
        for flip in range(2):make_chain(z,i,flip)
print('chain witnesses OK')
# 11 vertex boundary: remove the path 4--0--7.
H=[(0,4),(0,7),(1,5),(1,8),(2,6),(2,8),(2,10),(3,7),
   (3,8),(3,9),(4,10),(5,9),(5,10),(6,9)]
K=[e for e in H if set(e).isdisjoint({0,4,7})]
def norm(E):return frozenset(tuple(sorted(e)) for e in E)
# Relabel K so the two attachment sites are 0,1 and the two defects are 2,3.
target=(10,3,1,6,2,5,8,9)
K0=norm([(target.index(x),target.index(y)) for x,y in K])
def maps():
    for A,B,C in product(permutations((0,1)),permutations((2,3)),
                         permutations((4,5,6,7))):
        yield A+B+C
copies={norm([(perm[x],perm[y]) for x,y in K0]) for perm in maps()}
def cores8():
    D=[2]*4+[3]*4
    F=[set() for _ in D]
    def gen(i):
        if i==8:
            V={0}
            for _ in range(7):V=V.union(*(F[v] for v in V))
            if len(V)==8:
                yield tuple((x,y) for x in range(8) for y in sorted(F[x]) if x<y)
            return
        pool=[j for j in range(i+1,8) if len(F[j])<D[j]]
        for W in combinations(pool,D[i]-len(F[i])):
            if any(F[j]&F[i] for j in W):continue
            if any(y in F[x] for x,y in combinations(W,2)):continue
            for j in W:F[i].add(j);F[j].add(i)
            yield from gen(i+1)
            for j in W:F[i].remove(j);F[j].remove(i)
    yield from gen(0)
def same(E):
    U=[set() for i in range(8)]
    ans=set()
    def go(i):
        if False in ans:return
        if i==len(E):
            ans.add(U[0]==U[1])
            return
        x,y=E[i]
        for c in (P if i else (1,)):
            if c not in U[x] and c not in U[y]:
                U[x].add(c);U[y].add(c)
                go(i+1)
                U[x].remove(c);U[y].remove(c)
    go(0)
    return ans=={True}
all8=list(cores8())
kept={norm(E) for E in all8 if same(E)}
print('8-core:',len(all8),len(kept),len(copies))
assert kept==copies and kept
# Port order is 0 (middle), 4 (left), 7 (right).
E=H+[(0,11),(4,12),(7,13)]
N=adj(E)
L=[P]*len(E)
t=tuple(map(int,'23033121233211'))+(1,1,2)
assert valid(E,L,t,1)
reached={2}
for path in [(3,8),(11,9),(12,10,15),(3,5,4,6),(3,5,4,13,9,7,1,14)]:
    s=t
    for j in path:
        s=move(s,N,L,s.index(0),j)
        reached.add(j)
assert reached==set(range(16))-{0}
print('reachable at least',len(reached),sorted(reached))
# Reflection interchanges the two ends of the port path without changing 1.
flip={2:9,9:2,3:10,10:3,4:7,7:4,5:8,8:5}
assert norm((flip.get(x,x),flip.get(y,y)) for x,y in H)==norm(H)
assert {E[i] for i in reached if 1 in E[i] or 6 in E[i]}=={(1,5),(1,8),(2,6),(6,9)}
# If the third port uses a colour outside P, keep the very same moves.
L[16]=(1,3,4)
t=t[:-1]+(4,)
assert valid(E,L,t,1)
out=set()
for path in [(3,8),(11,9),(12,10,15),(3,5,4,6),(3,5,4,13,9,7,1,14)]:
    s=t
    for j in path:
        s=move(s,N,L,s.index(0),j)
        out.add(j)
assert out|{2}==reached
print('boundary witnesses OK')
~~~

本机 Python 3.11.1 的输出如下。最优外边编号从 0 起算，第二组数字是改后的颜色。

~~~text
13: 2 [((12, 14), (1, 3)), ((12, 16), (2, 3)), ((13, 15), (2, 3)), ((13, 17), (1, 3))]
27: 0 0 1 [((36,), (3,)), ((38,), (3,))]
27: 0 1 1 [((36,), (3,)), ((38,), (3,))]
27: 1 0 1 [((36,), (2,)), ((37,), (2,))]
27: 1 1 1 [((36,), (2,)), ((37,), (2,))]
27: 2 0 1 [((37,), (4,)), ((38,), (4,))]
27: 2 1 1 [((37,), (4,)), ((38,), (4,))]
squares: 12 {5}
chain witnesses OK
8-core: 2052 24 24
reachable at least 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
boundary witnesses OK
~~~
