# P1 混合可达性｜全部起点的有限排除与指定起点的任意长延迟

2026-12-22 · 项目内部研究稿 · 附源码、输入、输出及两个真实图例

## 1　判定

**主反例未找到，全称命题未证。** 本轮只检验 P1 的可达性问题。没有得到全部 212 起点仅用 Kempe 交换都被困的次级见证。以下各项不调用缩点归纳假设。

|条件|本轮结果|证据|
|---|---|---|
|全部 212 起点，岸至多 9 点，任意调色板|只要存在起点，就有一个能直接拼接或经一次列表合法 Kempe 交换拼接|计算机辅助排除，外色数无上限|
|全部 212 起点，岸至多 11 点，总色数至多 4|同一结论，包括平行边|计算机辅助排除|
|三种串各给一批指定起点|首次成功所需轮数没有常数上界，即使每轮允许所有混合|显式六色构造和证明，**不满足全部起点条件**|
|任意规模的真实反例|每对 212 解与闭包内非 212 解之间都存在至少两个必须同步变化的端口。若有反例，则任意指定围长下界的简单母图中也有反例|第 4、5 节的条件命题|

依本轮计算，真反例的岸至少 11 点。若恰有 11 点，调色板至少五色。若只有四色，岸至少 13 点。这里的点数指 $W$，母图 $H$ 多一个点。有限排除也适用于“本来就无法拼接但存在 212 的岸”，因为筛选无需预设有成功解或有彩虹起点。一般可达性猜想、A1 拼接及离线 LECC 仍未解决。

## 2　查新与三行屏障

2026-12-22 在线检索了 list edge coloring / colouring conjecture、edge choosability、list Kempe equivalence、edge-coloring reconfiguration、cubic multipoles、frozen colorings、solution mixing、implication digraph 与 strongly connected 等。查阅 arXiv、期刊与会议记录，抽查 Crossref 参考文献、Semantic Scholar 被引、作者页和博士论文。未检得处理本题两个生成操作、全部起点与指定禁集的现成定理。没有据此认定首创。

- [Cranston–Mahmoud，Combinatorica](https://doi.org/10.1007/s00493-023-00063-2) 的[作者稿](https://arxiv.org/abs/2112.07439)给出列表合法交换定义。[Cranston 的平面图列表边染色结果](https://doi.org/10.1016/j.disc.2022.113180)有高最大度要求。[Wang 预印本](https://arxiv.org/abs/2610.35701)要求逐点列表长度至少为度，线图可能有四度点。本文使用交换定义，不借用不满足条件的连通性结论。
- [Osawa 等的 WALCOM 论文](https://doi.org/10.1007/978-3-319-53925-6_27)及[期刊版](https://doi.org/10.1587/transfun.E101.A.232)每步改一边。[普通三色交换类](https://arxiv.org/abs/2105.01363)和[多极点状态](https://arxiv.org/abs/1308.0480)没有本题的任意静态三列表与混合规则。第 5 节只在表确实统一的部件内使用普通三色奇偶性。
- [冻结染色](https://arxiv.org/abs/1811.12650)、[Bonamy 作者页](https://www.labri.fr/perso/mbonamy/)、[Legrand-Duchesne 博士论文](https://johnlepoulpe.github.io/phdthesis.pdf)为重构背景。[Jafari 预印本](https://arxiv.org/abs/2608.22895)主张特定完全图族的结果。
- [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 和 [G₈ 的 Main.lean 固定提交](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 的 `G8_separation` 已读，离线 3、在线 4。本轮未重编 Lean。OpenAlex 返回 429，GitHub 仓库搜索接口出现证书错误，原始源码可读。DBLP 验证页及个别检索接口限制了覆盖。

在线检查。先给定整套静态表和解集，再选择有利的解，没有在线策略。  
核定向检查。依赖弧由两个给定解产生，不假设满足 Galvin 出度界的核完美定向。  
DP 检查。所有冲突、奇偶计数和路径交换都使用同一全局色名，任意扭转对应下没有这些保证。

## 3　模型与第一层排除

母图 $H$ 连通、三正则、无环，给定三个普通完美匹配，平行边逐条编号。删去根 $s$ 得岸 $W$，三个不同邻点依次作端口。正文数学下标用 $1,2,3$，代码中的端口顶点为 $0,1,2$，边序从 0 起。令 $P=\{1,2,3\}$，$q$ 为 $P$ 和所有内部列表之并的大小，不计对面三角形专用色。内边各有三元表。解 $\phi$ 在第 $i$ 端用色集为 $F_i(\phi)$，其全部可补串为 $Q(\phi)=\prod_i(P\setminus F_i(\phi))$。

三角形三边按 12、23、31 用表 124、124、134。对每个边界串遍历三条内边的 $3^3$ 种选择，检查互异并避开两端割边色。恰有 18 个可扩张串，禁集为

$$
F=\{113,121,123,212,223,311,321,322,323\}.
$$

若 $Q(\phi)$ 有任何一个串在 $F$ 外就算成功。$A$ 是支持 212 的全部解，$D$ 是支持 123 或 321 的全部解。每轮保留已有解，加入任一解的完整双色分量合法交换结果及任意两个已有解逐边二选一的全部合法结果。原题从 $A\cup D$ 出发，两个集合都须非空。反例还须有闭包外的成功解。

**单步检验对纯换色是充要的。** 212 的六个单坐标邻居都可拼。任何尚未成功的 212 解，端口用色必为 13、23、13，称为紧解。交换一个完整双色分量时，只有路的度一端点能改变用色集。若端口引入外色，仍支持 212 并可单独改变一个坐标。只交换 $P$ 内颜色，若改变一个端口就成功。若改变两个端口，12 路只能给出 122、111、221，23 路给出 313，13 路只有一个端口可能是端点。全部可拼。故从全部 $A$ 开始，纯换色能成功当且仅当某个 $A$ 解直接成功或换一次成功。否则每一步都仍在 $A$。此处沿用项目中对 212 的交换观察，量词只用到起点集。

**首尾端口相邻可直接排除。** 共边在紧解上为 1 或 3，另一色在两端已经占用。共边表有三色，必能改成 2 或某个外色。该单边是完整双色分量。三点岸也被覆盖。所有有限排除只须找出一次成功操作，不必以全体解做混合，且不采用针对无法拼接岸的 $B$ 下界。

## 4　任何被困闭包都必须有的同步约束

取 $\alpha\in A$ 与闭包中的 $\beta\notin A$。写 $a=(2,1,2)$。在 $\beta$ 中，若端口 $i$ 有边着 $a_i$，记这条唯一的边为 $b_i$，称端口 $i$ 已占用目标色。$b_i$ 一定是差异边。假定闭包全部失败。

在差异边上放弧 $e\to f$，条件为两边相邻且 $\beta(e)=\alpha(f)$。改取 $\beta$ 的集合恰须后继封闭，因为新冲突只能出现在一条已替换边与一条未替换边之间。混合解在端口 $i$ 占用 $a_i$ 当且仅当取了 $b_i$。

**结论。** 任取两个解如上，至少两个 $b_i$ 同在一个强连通分量。若还有第三个占用目标色的端口，其边可沿弧到达这一组。

**证明。** 一个失败解不能恰在一个端口占用目标色，否则其余两端填原值，该端填任意空闲色，就得到单坐标邻居。故 $\beta$ 至少占用两处。在缩点有向无环图中，选含标记 $b_i$ 的分量中沿弧不再能到达其他标记分量的一个，并取它的全部后继连同自身。该混合恰好占用这个分量中的标记，故至少两个。至多三个标记使这样的末端分量唯一，其他标记都能到达它。

**有方向的细化。** 若 $\beta$ 支持 123，则它必占用第三端口的 2，否则也支持 122。若上述同步分量不含 $b_3$，它就同时含 $b_1,b_2$。取该分量及其后继得到的混合解在末位可填 2，首位不能填 2，中位不能填 1。在 $F$ 中满足这三条的只有 322。由于末位能固定为 2，首位与中位都只能填相应单值。末位也可能另有选项。因此第一端口必须用 1 和 2。这里 2 来自 $\beta$，1 只能来自 $\alpha$，故 $b_1$ 在 $\alpha$ 必着 3。若 $\beta$ 支持 321，反转首末位即可。这个条件约束全部解对，不能只验证一对最近解。

## 5　真反例可逐轮转移到任意大围长的简单图

**替换引理。** 取一条岸内边 $uv$，表为 $L$。另取与岸不相交的连通三正则 Class-1 图 $J$，删其一边 $xy$，用 $ux,yv$ 接回。整块新边，包括两条接边，都给同一张 $L$。以两接边共同的颜色投影回 $uv$。对于原题全部起点，逐轮投影所得解集恰是替换前该轮的解集。对任意指定起点集，取任意投影满射到该集合的提升起点集，也有同一结论。

1. $J$ 的顶点数偶。块内各顶点恰用满 $L$，每色在两接边的出现次数均为偶数，所以接边同色。反过来，对 $J$ 的普通三边染色全局换名即可提升每个旧解。普通三匹配同理保留。接回后端口用色不变。
2. 对两个已有解逐边混合，投影显然是旧解的合法混合。反向可选定两个已有提升，对替换边需要哪一方就整块取哪一方，其余边按原混合取。
3. 若交换对都在 $L$ 中而且含接边当前色，块内双色部分是一条连接两接边的路及若干偶圈。路不可能在块内停止，因为每个块内顶点都各有这两色。缩路恰得旧图的完整双色分量。内部独立圈的交换投影不动。交换对缺少接边当前色时不会经过接边。含接边当前色但另一色不在 $L$ 时，经过接边的交换在两图都不合法。因此每个新交换投影为旧交换或不动，每个合法旧交换从任一提升都能实现。
4. 起点投影满射，按轮归纳即得结论。这里不要求某一轮包含某个旧解的全部提升。

**围长任意。** 以下给出无需存在性引用的供图方法。从 $K_{3,3}$ 出发，令当前图的每条边 $e$ 对应一个独立的二元坐标。在各顶点上方取所有 0–1 向量，沿边 $e$ 连接到只翻转第 $e$ 个坐标的邻点，取任一连通分支。三正则性、简单性、普通三匹配都保留。若旧围长为 $g$，新图的简单圈投影是循环不立即回头的闭游走。长度小于 $2g$ 时它必须是简单圈，否则从重复点拆出的两个非空闭段各含圈，长度各至少 $g$。简单圈又把每个所经坐标恰翻一次，不可能闭合。故每次至少把围长翻倍。

每条岸内边各用一份高围长图替换。完全在一块内的圈足够长，穿块的圈必须经过两接边，块中连接 $x,y$ 的路长至少 $g-1$。只用根星没有圈。新母图简单，端口次序不变。于是任意规模主反例存在性等价于限制在任意给定围长下界的简单母图中存在反例。该归约会产生二边割，不能据此加上高边连通性。

## 6　指定起点的精确延迟

**定理。** 任取整数 $k\ge1$，有六色岸 $W_k$，点数 $21+32k$，边数 $30+48k$。在全部起点中仅额外固定八条指定内边的颜色，取满足该条件的**全部**起点。此时 212、123、321 三串各有 $2^{16k}$ 个起点。从它们出发，每轮同时允许全部合法交换和全部合法混合，首次成功恰在第 $2k+1$ 轮。若撤去八条限制，至少一个 212 起点换一次即可成功。依第 5 节，也可在简单大围长图中实现同样延迟，起点数量会随提升改变。

### 6.1　中心部分与固定颜色

顶点 0 至 20，端口 0、1、2。以下 22 边全给表 123。后一行组为 16 个连接位置，各写作（顶点，指定的第一条接边色），按序编号 0 至 15。

```text
(3,10) (10,11) (11,0) (3,12) (12,2) (3,13) (13,4) (4,14)
(14,15) (15,6) (4,16) (16,8) (5,17) (17,18) (18,0) (5,19)
(19,2) (5,20) (20,6) (6,7) (7,1) (7,9)

(1,3) (8,1) (8,4) (9,1) (9,4) (10,3) (11,3) (12,1)
(13,2) (14,3) (15,3) (16,1) (17,1) (18,1) (19,3) (20,2)
```

若 16 条接边取指定色，中心边按给定顺序逐条尝试 1、2、3，只剔除已与邻边冲突的分支。`family.py` 的 `core` 得到下表全部三解。反向按第 6.3 节做计数核对。

|唯一端口串|中心边着色|
|---|---|
|212|`1212331212323232113123`|
|123|`2123213121233232113213`|
|321|`1212331212322321231312`|

普通 Class-1 证书与列表着色分开。根到端口按序染 123，中心边用 `1232131212311323221312`，16 个位置按顺序用 `3231331323322113`。把相同普通色的位置配成八对

$$
(3,6),(13,14),(1,8),(11,12),(0,2),(4,5),(7,9),(10,15).
$$

### 6.2　每对位置之间的接法

每个位置向外接 $k$ 组新点对。第 $j$ 组的两点之间有两条平行边，$0\le j<k$。记连入该组的单边为 $e_j$，从该组连到下一组的是 $e_{j+1}$。最后两臂共用一条中间边 $e_k$，即两侧最后一组的末点相连。普通证书给这条链上所有单边取该对的共同普通色，每组平行边分取另两种普通色。全图连通，添根后每点三色各一次。

令 $d_j$ 为单边指定色，$L_j$ 为它的列表。$d_0$ 取该位置给定色，若为 4 则 $L_0=234$，否则 $L_0=123$。奇数 $j$ 用 $(d_j,L_j)=(5,456)$，正偶数 $j$ 用 $(1,123)$。写 $U_j=L_j\setminus\{d_j\}$，第 $j$ 组两条平行边均给表 $U_j\cup\{d_{j+1}\}$。直接检查有

$$
d_j\notin U_j\cup\{d_{j+1}\},\qquad U_j\cap L_{j+1}=\varnothing.
$$

只在**起点选取时**把八条中间边固定为 $d_k$。沿任一臂倒推，$e_{j+1}$ 取 $d_{j+1}$ 时，两平行边必须用满 $U_j$，$e_j$ 就只能取 $d_j$。反向所有这些选择均合法。共有 $16k$ 对平行边可独立交换顺序，故每个中心解各有 $2^{16k}$ 个指定起点。

### 6.3　下界、达到及全部起点的失守

称一组平行边首次不再用满 $U_j$ 为该组改变。混合不能首次产生一个两个父解都没有的边色。两平行边若一直只取 $U_j$ 内的色，混合后也只能用满这两色。

- $e_{j+1}$ 尚固定时，平行边要首次取 $d_{j+1}$，一次交换必须同时把 $e_{j+1}$ 换成 $U_j$ 中的旧色。这被 $U_j\cap L_{j+1}=\varnothing$ 排除。因此平行边改变至少比 $e_{j+1}$ 首次改变晚一轮。
- 第 $j$ 组尚用满 $U_j$ 时，$e_j$ 若要首次改色，完整交换必须同时把其中一条平行边换成 $d_j$，该色不在其表中。故 $e_j$ 又至少晚一轮。

中间边最早在第 1 轮改变，所以任何 $e_0$ 最早第 $2k+1$ 轮才可能改变。在此之前，中心的全部合法选择已经列尽，无论两种操作如何穿插都不能拼接。

取从位置 0 出发的臂与 212 中心解。把中间边改成表内另一色，两端都只见 $U_{k-1}$，合法。再从外向内，依次将上一组的一条平行边换成刚空出的 $d_j$，随后把上一条单边改为该平行边刚空出的色。每条非首单边的新色均不在更内侧相邻平行边的当前用色集中。末次在端口顶点 1，指定空出 1，将 $e_0$ 由 3 改成 1，另一条端口边为 2。这些操作都是单边完整双色分量。所得 232 由三角形取色 143 扩张。共 $2k+1$ 步，达到下界。

**原题为何立即解开这个构造。** 上述最后一步之前仍支持 212，所以那个解本就在原题的起点集里。$k=1$ 时三步为边 56 上 $5\to4$、边 51 上 $1\to5$、边 50 上 $3\to1$。只需最后一步。`verify.py` 对每个顶点建相异约束的 0–1 表，每次把含同一边变量的表相乘并对该变量求和，精确计数。末端边表均不含外色，故三串的起点互不重叠。此处的末端指三个端口的入射边。

|$k=1$|212|123|321|合计|
|---|---:|---:|---:|---:|
|限制八条中间边|65,536|65,536|65,536|196,608|
|全部起点|22,925,550,152,122,368|29,944,361,107,652,608|30,108,739,850,665,984|82,978,651,110,440,960|

`family1.json` 含完整逐边表、普通证书、三个指定起点、预备解、成功解和三角形色。没有假定整个闭包等于全部解。第 1 轮已有成功解，故无须计算该大图的最终闭包。

## 7　任意调色板的有限排除怎样实现

### 7.1　图的覆盖

三正则 Class-1 图无桥，因每条边属于两色交替圈。删根后的岸连通，否则有分支只连一条根边。将三个普通匹配按它们在根所接的端口编号 0、1、2，删根后 $N_i$ 恰好漏掉顶点 $i$。前两匹配之并是一条从 0 到 1 的偶长路及若干偶圈，允许二圈。`cases.py` 穷举路长、其余点的偶数分拆、顶点 2 在路内的每个位置或每种长度圈上的一个位置。圈上点的区别可由旋转消去，此时不需要保留前两匹配的具体编号。再枚举除 2 外所有点的完美匹配。重标内点不会改变列表的全称量词，所有可能的母图都被覆盖。

丢弃不连通图和已由第 3 节排除的首尾端口相邻情形。每个边实例引入独立细分点，图同构检验区分中间端口、两外侧端口、原内点与细分点。只允许首末端口反转。哈希仅用于分桶，最终合并需要精确图同构。`digest.py` 另查每个输入的度数、连通性及普通三匹配证书。用另一生成法对 5、7、9 点得到含首尾相邻时共 9、65、547 个代表，其中 3、15、95 个含首尾共边，扣除后与本表一致。

### 7.2　从最大外色见证出发

反设有起点但从全部 212 起点都不能直接或一步成功。取外色着边数最多的 212 解 $\alpha$，它必为紧解。精确四色搜索用变量记录每边列表和见证的真色。任意调色板搜索只保留

- $X_{ic}$ 表示 $c\in P$ 在第 $i$ 条边表内，$d_i=3-\sum_c X_{ic}$ 是该边的外色选项数，$U_{ik}$ 表示 $d_i\ge k$。
- $Y_i$ 记录见证在该边用 1、2、3 还是任一外色。$T$ 为其外色边集。要求 $P$ 部分正常、见证颜色在表内、端口紧。对相邻外色之间不加冲突，故是真实例的放宽。

任何 $i\notin T$ 必有 $d_i\le |N(i)\cap T|$，其中 $N(i)$ 为其他相邻边的集合。否则能给该边取未被占用的外色且保留 212，违反最大性。端口边表若有该端缺色，则其另一端必已用缺色，否则直接单边交换。精确四色程序还将外色按见证中首次出现的顺序编号，四色只有一个外色，编号不产生额外限制。

### 7.3　不必猜具体外色名的两种排除子句

第一种方法寻找一个可能不同的 212 起点。回溯决定哪些边用 $P$ 色、具体取哪色，余边集 $S$ 要用外色。所有边都按同一 212 边界避色。反复从 $S$ 中剥离一条满足 $d_i>\deg_{S}(i)$ 的边，这里的度是当前集合内相邻边数。若剩余部包含于 $T$，就直接继承见证在该部分的实际颜色，再按剥离的逆序贪心补全。每次已着外色邻边的数量小于可选外色数。全过程不假定不同外色选项相同或互异。

若重建的解在端口用了外色，它已经成功。若为紧解，从每个端口沿其缺色与一条端口边的当前色走完整交替路，合法时由第 3 节成功。程序只需测试 $P$ 内交换，因为外色改变紧端口后仍支持 212。生成阻塞子句时，只取以下条件合取的否定。

1. 已取 $P$ 色及需要换入的色均在相应表内。
2. 每条剥离边在其剥离时尚有 $j$ 个相邻边时，要求 $U_{i,j+1}$。
3. 继承的每条残留边属于见证的 $T$。

它们在其他任一具体列表和最大见证上仍足以重建同一类成功解。计算只是否定一组充分条件，不需要从抽象解恢复所有具体解。每轮对同一模型最多加入一定数量的有效子句，达到上限就继续求下一个模型。仅当求解器最终返回不可满足，才完成整张图的排除。若抽象模型幸存，仍须证明外色能实际赋值。

**第二种方法处理剥离停下的情形。** 若 $e\notin T$，试取 $R\subseteq T\cup\{e\}$ 且 $e\in R$，冻结 $T\setminus R$。设 $b_i$ 为 $i\in R$ 在冻结集中有几条邻边。希望把整个 $R$ 都染外色，从而增加一条外色边，仍支持 212。删除相邻已用外色后各边至少剩 $d_i-b_i$ 个选项。在 $R$ 的线图上，按边编号构造

$$
p_R=\prod_{i<j,\ i,j\in R,\ i\sim j}(x_i-x_j).
$$

若有非零系数的单项式 $\prod x_i^{a_i}$ 满足所有 $a_i<d_i-b_i$，则对任意具体列表都能补色。证明为各边任取 $a_i+1$ 个剩余色，把色名嵌入有理数。分别对各变量作拉格朗日取首项系数的求和。由于总次数是 $\sum a_i$，其他同次项至少一个指数偏小，该变量的加权和为零。若整个网格皆零，指定系数也应为零，矛盾。`extend.py` 用整数精确乘积，超过各自上限即截断，后续乘法不会减小指数。

该子句要求 $R\setminus\{e\}$ 仍着外色，$e$ 仍着 $P$ 色，$R$ 外本来未着外色的邻边仍不着外色，并要求 $d_i\ge b_i+a_i+1$。原来冻结的外色边若变成 $P$ 色只会减小 $b_i$。这些条件足以否定见证最大性。此处没有从多项式系数为零反推不可染。

### 7.4　实际结果

“轮次”是 SAT 给出候选模型的次数，不是不同真实列表数。“直接”和“交换”是排除子句数，同一模型允许有多条。“初始无解”指没有进入学习循环。

|岸点数与阶段|图数|初始无解|轮次|直接|交换|余下|
|---|---:|---:|---:|---:|---:|---:|
|5 任意色域|6|4|2|0|9|0|
|7 任意色域|50|6|892|13,477|5,032|0|
|9 任意色域，剥离|452|27|210,130|2,551,707|1,563,894|5|
|9 上行余下五图，另加系数检验|5|0|3,021|31,988|24,672|0|
|11 四色域|4,563|159|1,315,014|7,254,227|10,764,244|0|
|13 四色域，定向样本|144|5|350,654|1,034,211|2,464,552|26 未判定|

九点第二阶段的原图序号为 7、32、108、156、261，从零起。第二阶段是对这五张图重新建立模型，表中未单计多项式子句。11 点集合含 990 个简单图代表。13 点用种子 246802 分别在各匹配上随机配对、保留连通且首尾不邻接的不同带标号边表，未按同构去重。每图上限 3,500 轮，118 张返回不可满足，26 张触及上限。日志中的 `timeout` 表示轮次上限。未判定的编号见 `summary.out`。各阶段均未产生可提交验证的主候选。

另有独立的小图实现 `finite/search.py`，按一个匹配规范化并在标号细分类内穷举置换。它在 5、7 点的四、五色域和 9 点四色域完成排除，逐条断言成功解合法；9 点五色域只试了前八图。统计不与上表相加。以上 SAT 结论依赖程序和求解器，未提供独立校验的不可满足证明轨迹，也未作形式化验证。

## 8　真实样本、闭包和边界测试

另用种子 227011、227013，图种子分别再加 1，11 与 13 点各抽 1,200 个带标号岸，每个取 200 组列表。端口入射边固定为 123，其他边以随机概率 $p/16$ 选自 124、134、234，$p$ 在每组列表开始时从 2 至 12 等概率选一个。否则取 123。此限制仅用于抽样。因此所有起点均为单串盒子。挑选标准是无法一步拼接的 212 起点比例最大，同分优先起点少、成功交换少的实例。

|点数|图表抽样次数|有 212|至少一个 212 解一步不出|全部 212 解一步不出|
|---|---:|---:|---:|---:|
|11|240,000|213,306|1,752|0|
|13|240,000|223,916|6,121|0|

**13 点样本。** 顺序列出边、列表和普通三匹配色，根边依次补 123。两条 6–12 平行边分别编号。

```text
(0,1) (0,9) (1,11) (2,6) (2,7) (3,7) (3,10) (3,11) (4,8)
(4,9) (4,10) (5,8) (5,10) (5,11) (6,12) (6,12) (7,12) (8,9)
123 123 123 123 123 234 134 124 234 123 123 134 123 123 123 123 123 123
321123122131232313
```

固定边序独立枚举得 1,512 个解，44 个 212 起点、84 个彩虹起点。36 个 212 解一步可拼，8 个需两步。仅作 Kempe 交换的逐轮累计规模为 128、468、1,044、1,436、1,512，故加上混合后的最终闭包也恰为 1,512。失败点有两条可复现路线。

- 由 `312132144231232313` 在边 0、1、11、13、17 的完整 13 分量上换色，得 `132132144233212311`，边界 232，三角形 143。
- 直接混合 `123234122134211323` 与 `312132144231232313` 可得 `122132142131232313`，边界 332。三角形可用 214。

**11 点样本。** 固定边序得 1,153 个解，22 个 212 起点、141 个彩虹起点。其中 19 个 212 解一步成功、3 个需两步。纯交换累计规模为 163、587、1,029、1,147、1,153。精确边序、列表、普通匹配及两个成功见证收录于 `verify.out`。

**两项边界检查。** 全同表 123 的三角形岸有 6 解，$|A|=0$，$|D|=2$，不合起点条件。给定五点例按题设六边顺序取 124、124、234、124、234、234，得 56 解，$|A|=2$，$|D|=34$，其中 26 个起点已成功。`124123` 在末两条边交换 2、3 得 `124132`，可补 331，三角形 124。起点并集 36 个，一轮达到全部 56 个。小例的每一对混合同时用直接逐边二选一和全体解逐坐标筛选校验，完整起点盒子列于输出。

## 9　停止位置与复现

还缺能让所有 212 起点同时失去一步出口的真实列表。即使找到这种列表，还须排查所有彩虹起点与全部迭代混合，最后必须另有能拼接的外部解。第 6 节的失守表明，固定几条远处边再给大量起点不足以模拟主问题。未把抽样无命中、放宽模型的幸存、达到上限或指定起点的延迟算成主反例。

环境为 Windows x64，Python 3.11.1，NetworkX 3.6.1，python-sat 1.9.dev27，主计算使用 MiniSat 2.2，独立小图程序用 CaDiCaL 1.9.5，C 编译器 Clang 15.0.1。核心构造、起点计数、边界测试只用 Python 标准库。运行代码时不要关闭断言。以下 Markdown 同时嵌有全部源码及压缩的原始数据。若使用配套 ZIP，可直接解压并在源码目录运行。

### 复放命令

在解压后的目录运行。若编译器不在环境路径中，换成实际路径。安装依赖后，digest.py 读取随包的日志，verify.py 对文中算例做独立计数。下面其余命令用于重建计算，输出重定向仅在单独复现实验目录使用。运行时间列和搜索顺序可能因环境而异。

```powershell
python -m pip install networkx==3.6.1 python-sat==1.9.dev27
python digest.py large
python verify.py
python family.py 1
clang -march=native -O3 -shared oracle.c -o oracle.dll
clang -march=native -O3 -shared peel.c -o peel.dll
clang -march=native -O3 -shared near.c -o near.dll
foreach ($n in 5,7,9,11) { python cases.py $n > "n$n.in" }
python peel.py n5.in > p5.out
python peel.py n7.in > p7.out
python peel.py n9.in 0 452 1 0 21 > p9.out
python strong.py hard9.in 0 452 1 0 21 > hard9.out
foreach ($i in 0,1,2) { python attack.py n11.in 4 $i 4563 3 0 14 > "seq$i.out" }
foreach ($i in 0,1) { python more.py $i > "large$i.out" }
foreach ($n in 11,13) { python near.py $n 1200 200 "2270$n" > "near$n.out" }
python finite/search.py 5 4
python finite/search.py 5 5
python finite/search.py 7 4
python finite/search.py 7 5
python finite/search.py 9 4
python finite/search.py 9 5 8
python digest.py large
python verify.py
```

若只拿到 Markdown，保存为 `P1_MIX_RESULT.md`，在同目录用以下 Python 代码恢复项目文件。恢复脚本只读出数据，不执行其中的源码。正文之后还有源码的可读副本。

```python
import base64,io,hashlib,zipfile,pathlib,re
s=pathlib.Path('P1_MIX_RESULT.md').read_text(encoding='utf8')
z=base64.b64decode(s.rsplit('<!-- P1_DATA_START -->',1)[1].split('<!-- P1_DATA_END -->')[0].replace('`',''))
assert hashlib.sha256(z).hexdigest()==re.search(r'SHA256 = ([a-f0-9]{64})',s)[1]
p=pathlib.Path('p1_replay')
p.mkdir(exist_ok=False)
with zipfile.ZipFile(io.BytesIO(z)) as f:
    assert f.testzip() is None
    f.extractall(p)
```


## 附录 A　核对输出

### summary.out

```text
size 5 6 simple 2
peel 6 4 [2, 0, 3, 9] []
size 7 50 simple 14
peel 50 6 [892, 13477, 2976, 5032] []
size 9 452 simple 109
peel 452 27 [210130, 2551707, 1197148, 1563894] [7, 32, 108, 156, 261]
improve 5 0 [3021, 31988, 18165, 24672] []
size 11 4563 simple 990
four 4563 159 [1315014, 7254227, 6988376, 10764244] []
sample 11 [240000, 213306, 1752, 0]
sample 13 [240000, 223916, 6121, 0]
thirteen 144 5 [350654, 1034211, 1959166, 2464552] [16, 18, 27, 31, 42, 45, 52, 57, 65, 67, 71, 93, 96, 97, 99, 100, 105, 118, 121, 126, 127, 129, 137, 140, 142, 143]
closed 118

```

### family.out

```text
core [(3, 10), (10, 11), (11, 0), (3, 12), (12, 2), (3, 13), (13, 4), (4, 14), (14, 15), (15, 6), (4, 16), (16, 8), (5, 17), (17, 18), (18, 0), (5, 19), (19, 2), (5, 20), (20, 6), (6, 7), (7, 1), (7, 9)] guards [(1, 3), (8, 1), (8, 4), (9, 1), (9, 4), (10, 3), (11, 3), (12, 1), (13, 2), (14, 3), (15, 3), (16, 1), (17, 1), (18, 1), (19, 3), (20, 2)] T 1232131212311323221312 slots 3231331323322113 pairs [(3, 6), (13, 14), (1, 8), (11, 12), (0, 2), (4, 5), (7, 9), (10, 15)]
core states {'321': '1212331212322321231312', '212': '1212331212323232113123', '123': '2123213121233232113213'}
k, |W|, m, depth, starts per string 1 53 78 3 65536
T 123213121231132322131212312311231231213213221321323123123312312331231233123123
start 321 121233121232232123131212331251233125123213512312353124235423312512331253122135
start 212 121233121232323211312312331251233125123213512312353124235423312512331253122135
start 123 212321312123323211321312331251233125123213512312353124235423312512331253122135
walk [(56, 5, 4), (51, 1, 5), (50, 3, 1)] prepared 121233121232323211312312331251233125123213512312353524234423312512331253122135 escape 121233121232323211312312331251233125123213512312351524234423312512331253122135 triangle (1, 4, 3)
k, |W|, m, depth, starts per string 2 85 126 5 4294967296
k, |W|, m, depth, starts per string 3 117 174 7 281474976710656
k, |W|, m, depth, starts per string 8 277 414 17 340282366920938463463374607431768211456
k, |W|, m, depth, starts per string 25 821 1230 51 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376

```

### verify.out

```text
F ['113', '121', '123', '212', '223', '311', '321', '322', '323']
small 6 0 2 [2, 6] 0
boxes [('132', ['321']), ('312', ['123'])]
small 56 2 34 [36, 56] 26
boxes [('123123', ['321']), ('123124', ['321', '323', '331', '333']), ('123143', ['321', '322']), ('123423', ['311', '321']), ('124123', ['321']), ('124124', ['321', '323', '331', '333']), ('124134', ['321', '322', '331', '332']), ('142134', ['221', '222', '231', '232', '321', '322', '331', '332']), ('142143', ['221', '222', '321', '322']), ('143123', ['221', '321']), ('143124', ['221', '223', '231', '233', '321', '323', '331', '333']), ('143143', ['221', '222', '321', '322']), ('143243', ['211', '212', '311', '312']), ('143423', ['211', '221', '311', '321']), ('213123', ['321']), ('213124', ['321', '323', '331', '333']), ('213143', ['321', '322']), ('213423', ['311', '321']), ('214123', ['321']), ('214124', ['321', '323', '331', '333']), ('214134', ['321', '322', '331', '332']), ('243123', ['121', '321']), ('243124', ['121', '123', '131', '133', '321', '323', '331', '333']), ('243143', ['121', '122', '321', '322']), ('243423', ['111', '121', '311', '321']), ('412134', ['221', '222', '231', '232', '321', '322', '331', '332']), ('412143', ['221', '222', '321', '322']), ('413123', ['221', '321']), ('413124', ['221', '223', '231', '233', '321', '323', '331', '333']), ('413143', ['221', '222', '321', '322']), ('413243', ['211', '212', '311', '312']), ('413423', ['211', '221', '311', '321']), ('423123', ['121', '321']), ('423124', ['121', '123', '131', '133', '321', '323', '331', '333']), ('423143', ['121', '122', '321', '322']), ('423423', ['111', '121', '311', '321'])]
test swap (2, 3, [4, 5]) (1, 2, 4)
family 1 all 441509269089878016 starts [22925550152122368, 29944361107652608, 30108739850665984] 82978651110440960 restricted [65536, 65536, 65536]
full start exit (1, 3, [50])
family 2 all 188824808697297796646999949312 starts [13660441335131215140363436032, 16993161208319903612394274816, 17082099668913238183807811584] 47735702212364356936565522432 restricted [4294967296, 4294967296, 4294967296]
full start exit (1, 3, [74])
near 11 [[0, 8], [0, 9], [1, 6], [1, 10], [2, 5], [2, 7], [3, 4], [3, 5], [3, 7], [4, 5], [4, 8], [6, 9], [6, 10], [7, 10], [8, 9]] ['123', '123', '123', '123', '123', '123', '134', '123', '123', '234', '234', '134', '234', '134', '124'] 321312123323211
O A D blocked 1153 22 141 3 exit 132313132231414 (2, 3, [1]) 122313132231414 312 (2, 4, 1)
distances [(1, 19), (2, 3)] infinite 0
Kempe-only cumulative sizes [163, 587, 1029, 1147, 1153]
mixed escape ('121323132423214', '132313132231412', '122313132231414', ['312'])
near 13 [[0, 1], [0, 9], [1, 11], [2, 6], [2, 7], [3, 7], [3, 10], [3, 11], [4, 8], [4, 9], [4, 10], [5, 8], [5, 10], [5, 11], [6, 12], [6, 12], [7, 12], [8, 9]] ['123', '123', '123', '123', '123', '234', '134', '124', '234', '123', '123', '134', '123', '123', '123', '123', '123', '123'] 321123122131232313
O A D blocked 1512 44 84 8 exit 312132144231232313 (1, 3, [0, 1, 11, 13, 17]) 132132144233212311 232 (1, 4, 3)
distances [(1, 36), (2, 8)] infinite 0
Kempe-only cumulative sizes [128, 468, 1044, 1436, 1512]
mixed escape ('123234122134211323', '312132144231232313', '122132142131232313', ['332'])

```

## 附录 B　可运行源码

### cases.py

```python
"""Rooted cubic shores by matching decompositions. Terminals 0,1,2."""
import sys, itertools, random
def match(a):
    if not a:
        yield ()
        return
    for i in range(1,len(a)):
        for rest in match(a[1:i]+a[i+1:]):
            yield ((a[0],a[i]),)+rest
def part(t,lo=2):
    if not t: yield ()
    for u in range(lo,t+1,2):
        for p in part(t-u,u):yield (u,)+p
def connected(n,E):
    touch={0}
    while True:
        last=len(touch)
        for i,j in E:
            if i in touch or j in touch: touch.update((i,j))
        if len(touch)==last:return last==n
def gen(n):
    # N0 U N1 is an even-length path from 0 to 1, with even cycles.
    # Use label 2 for each possible internal position, up to cycle symmetry.
    for t in range(2,n,2):
        for cycles in part(n-1-t):
            base=[0]+list(range(2,t+1))+[1]
            path=list(zip(base,base[1:]))
            c=t+1
            positions=base[1:-1]
            block=[]
            for k in cycles:
                if k not in block:positions.append(c)
                block.append(k)
                path.extend((c+i,c+(i+1)%k) for i in range(k))
                c+=k
            for z in positions:
                tab=list(range(n))
                tab[2],tab[z]=tab[z],tab[2]
                a=[tuple(sorted((tab[u],tab[v]))) for u,v in path]
                for m in match(tuple(i for i in range(n) if i!=2)):
                    e=tuple(sorted(a+list(m)))
                    if (0,2) not in e and connected(n,e):yield e
def uniq(n):
    # Exact graph isomorphism via subdivision, grouping by an invariant.
    import networkx as nx
    from networkx.algorithms.isomorphism import categorical_node_match
    same=categorical_node_match('tag',0)
    groups={}
    for e in sorted(set(gen(n)),key=lambda a:(-len(set(a)),a)):
        a=nx.Graph()
        for k in range(n):
            a.add_node(k,tag=(1 if k==1 else 2 if k<3 else 3))
        for k,(u,v) in enumerate(e,n):
            a.add_node(k,tag=4)
            a.add_edge(u,k)
            a.add_edge(v,k)
        color=[a.nodes[v]['tag'] for v in a]
        for _ in range(n):
            color=[hash((color[v],tuple(sorted(color[w] for w in a[v])))) for v in a]
        g=groups.setdefault(tuple(sorted(color)),[])
        if any(nx.is_isomorphic(a,b,node_match=same) for b in g): continue
        g.append(a)
        yield e
def rand(n,k,seed):
    rng=random.Random(seed)
    seen=set()
    while len(seen)<k:
        E=[]
        for i in range(3):
            v=[u for u in range(n) if u!=i]
            rng.shuffle(v)
            E.extend(tuple(sorted(x)) for x in zip(v[::2],v[1::2]))
        E=tuple(sorted(E))
        if (0,2) not in E and connected(n,E) and E not in seen:
            seen.add(E)
            yield E
if __name__=='__main__':
    n=int(sys.argv[1])
    C=uniq(n) if len(sys.argv)==2 else rand(n,*map(int,sys.argv[2:]))
    for e in C:print(n,*itertools.chain.from_iterable(e),flush=True)

```

### attack.py

```python
"""Search for shores that trap every 212 starting solution. See report."""
import ctypes as ct
from itertools import combinations,chain
from pysat.solvers import Solver
from pathlib import Path
import sys,json,time
C=ct.CDLL(str(Path(__file__).resolve().with_name('oracle.dll')))
u=ct.c_uint
def seek(n,ends,q,cap=36,stop=0):
    m=len(ends)//2
    assert n<=31 and m==3*(n-1)//2 and 4<=q<=15
    C.init(n,(u*(2*m))(*ends))
    out=(u*(m*cap))()
    info=(u*2)()
    D=(u*m)()
    pf=(u*m)()
    colors=range(q)
    E=list(zip(ends[::2],ends[1::2]))
    inc=[[e for e,p in enumerate(E) if v in p] for v in range(n)]
    X=[[e*q+c+1 for c in colors] for e in range(m)]
    Y=[[e*q+c+1+m*q for c in colors] for e in range(m)]
    t=[1,0,1]
    trials=loose=tight=swaps=0
    with Solver(name='m22') as solver:
        add=solver.add_clause
        for e,(i,j) in enumerate(E):
            for s in combinations(X[e],q-2):add(list(s))
            for s in combinations(X[e],4):add([-a for a in s])
            add(Y[e])
            for r,s in combinations(Y[e],2):add([-r,-s])
            for c in colors:
                add([-Y[e][c],X[e][c]])
                if any(v<3 and (c>2 or c==t[v]) for v in (i,j)):add([-Y[e][c]])
                # Pick a 212 witness maximizing the number of external colors used.
                if c>=3:add([-X[e][c]]+Y[e][3:]+[Y[f][c] for f in inc[i]+inc[j] if f!=e])
                # External colors used on the witness appear first in index order.
                if c>3:add([-Y[e][c]]+[Y[f][c-1] for f in range(e)])
        for es in inc:
            for e,f in combinations(es,2):
                for c in colors:add([-Y[e][c],-Y[f][c]])
        # A port-path with no second edge cannot be swapped.
        for v in range(3):
            for e in inc[v]:
                w=sum(E[e])-v
                add([-X[e][t[v]]]+[Y[f][t[v]] for f in inc[w] if f!=e])
        lookup=[[[-X[e][c] for c in colors if z>>c&1] for z in range(1<<q)] for e in range(m)]
        while solver.solve():
            trials+=1
            mod=solver.get_model()
            for e in range(m):
                D[e]=sum(1<<c for c in colors if mod[X[e][c]-1]>0)
                pf[e]=next(1<<c for c in colors if mod[Y[e][c]-1]>0)
            rows=C.check(D,pf,out,cap,info)
            loose+=info[0];tight+=info[1];swaps+=rows-info[0]
            if not rows:
                return [trials,loose,tight,swaps],list(D)
            for k in range(rows):
                add(list(chain.from_iterable(lookup[e][out[k*m+e]] for e in range(m))))
            if stop and trials>=stop:
                return [trials,loose,tight,swaps],'timeout'
    return [trials,loose,tight,swaps],None
if __name__=='__main__':
    path,q,*rest=sys.argv[1:]
    start,end,step,stop,cap=map(int,(rest+['0','100000000','1','0','36'][len(rest):]))
    t0=time.perf_counter()
    for i,line in enumerate(open(path)):
        if i>=end:break
        if i<start or (i-start)%step:continue
        n,*ends=map(int,line.split())
        stats,w=seek(n,ends,int(q),cap,stop)
        print(json.dumps([i,stats,w,round(time.perf_counter()-t0,3)]),flush=True)
        if isinstance(w,list):break


```

### oracle.c

```c
/* Exact separation oracle. Color set = bits 0..q-1, q<=15.
   Input lists as masks, outputs sets of required (edge,color) entries.
   No compiler-specific headers needed. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int ui;
#define M 45
#define N 31
static int n,m,row,limit,loose,tight,fail,steps,ind,seed;
static ui a[M],b[M],domain[M],use[N],value[M],mask[M],*out,hit[M],pref[M];
static int deg[N],inc[N][3];
static const ui target[3]={2,1,2};
static inline void emit(void){
    for(int e=0;e<m;e++)out[row*m+e]=mask[e];
    row++;
}
static void leaf(void){
    int e,u,f,v;
    for(e=0;e<m;e++) mask[e]=value[e];
    for(v=0;v<3;v++) if(use[v]!=7){loose++;emit();return;}
    tight++;
    for(v=0;v<3 && row<limit;v++)for(int i=0;i<2 && row<limit;i++){
        e=inc[v][i]; u=v;
        ui c=target[v];
        int t=0;
        while(1){
            if(!(domain[e]&c))break;
            mask[e]|=c; hit[t++]=e;
            u=a[e]+b[e]-u;
            f=-1;
            for(int j=0;j<deg[u];j++)if(value[inc[u][j]]==c){f=inc[u][j];break;}
            if(f<0){if(u>v)emit();break;}
            c=value[e];e=f;
        }
        while(t){e=hit[--t];mask[e]=value[e];}
    }
}
static void dfs(int left){
    if(left==0){leaf();return;}
    int min=99,best=-1;
    ui choices=0;
    for(int e=0;e<m;e++)if(!value[e]){
        ui avail=domain[e]&~(use[a[e]]|use[b[e]]);
        if(!avail)return;
        int k=__builtin_popcount(avail);
        if(k<min){best=e;min=k;choices=avail;if(k==1)break;}
    }
    int i=a[best],j=b[best];
    while(choices && row<limit){
        ui c=choices&-choices;
        if(choices&pref[best])c=pref[best];
        choices^=c;value[best]=c;use[i]|=c;use[j]|=c;
        dfs(left-1);
        value[best]=0;use[i]^=c;use[j]^=c;
    }
}
EXPORT void init(int nn,ui *ends){
    n=nn;m=(n-1)*3/2;
    for(int v=0;v<n;v++){deg[v]=0;use[v]=(v<3)?target[v]:0;}
    for(int e=0;e<m;e++){
        int i=a[e]=ends[2*e], j=b[e]=ends[2*e+1];
        inc[i][deg[i]++]=e;inc[j][deg[j]++]=e;
    }
}
EXPORT int check(ui *ds,ui *pf,ui *res,int cap,ui *info){
    for(int e=0;e<m;e++){domain[e]=ds[e];pref[e]=pf[e];}
    loose=tight=row=0;limit=cap;out=res;
    dfs(m);
    info[0]=loose;info[1]=tight;
    return row;
}

```

### peel.c

```c
/* C99. Colors in P are 1,2,4. Bit 8 marks an edge using an external color.
   At a leaf, peel the external subgraph in reverse greedy order, until any
   residual can be inherited from the witness. No outer color names needed. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int ui;
#define M 30
#define N 21
static int n,m,row,limit,loose,tight;
static ui a[M],b[M],domain[M],use[N],value[M],mask[M],*out,hit[M],pref[M],ad[M],frozen;
static int deg[N],inc[N][3],d[M];
static const ui target[3]={2,1,2};
static inline void emit(void){
    for(int e=0;e<m;e++)out[row*m+e]=mask[e];
    row++;
}
static void leaf(ui S){
    ui rest=S;
    for(int e=0;e<m;e++)mask[e]=(value[e]==8?128:value[e]);
    while(rest){
        ui temp=rest;
        int e=-1, best=9;
        while(temp){
            int i=__builtin_ctz(temp);
            temp&=temp-1;
            int k=__builtin_popcount(rest&ad[i]);
            if(k<d[i] && k<best){e=i;best=k;if(k==0)break;}
        }
        if(e<0)break;
        mask[e]=8u<<best;rest^=1u<<e;
    }
    if(rest&~frozen)return;
    for(int v=0;v<3;v++) if(use[v]!=7){loose++;emit();return;}
    tight++;
    for(int v=0;v<3 && row<limit;v++)for(int i=0;i<2 && row<limit;i++){
        int e=inc[v][i],u=v,t=0;
        ui c=target[v];
        while(1){
            if(!(domain[e]&c))break;
            mask[e]|=c; hit[t++]=e;
            u=a[e]+b[e]-u;
            int f=-1;
            for(int j=0;j<deg[u];j++)if(value[inc[u][j]]==c){f=inc[u][j];break;}
            if(f<0){if(u>v)emit();break;}
            c=value[e];e=f;
        }
        while(t){e=hit[--t];mask[e]=value[e];}
    }
}
static void dfs(int left,ui S){
    if(left==0){leaf(S);return;}
    int min=99,best=-1;
    ui choices=0;
    for(int e=0;e<m;e++)if(!value[e]){
        ui avail=domain[e]&~(use[a[e]]|use[b[e]]);
        if(!avail)return;
        int k=__builtin_popcount(avail);
        if(k<min){best=e;min=k;choices=avail;if(k==1)break;}
    }
    int i=a[best],j=b[best];
    while(choices && row<limit){
        ui c=choices&-choices;
        if(choices&pref[best])c=pref[best];
        choices^=c;value[best]=c;
        if(c==8)dfs(left-1,S|(1u<<best));
        else {
            use[i]|=c; use[j]|=c;
            dfs(left-1,S);
            use[i]^=c; use[j]^=c;
        }
        value[best]=0;
    }
}
EXPORT void init(int nn,ui *ends){
    n=nn;m=(n-1)*3/2;
    for(int v=0;v<n;v++){deg[v]=0;use[v]=(v<3)?target[v]:0;}
    for(int e=0;e<m;e++){
        int i=a[e]=ends[2*e], j=b[e]=ends[2*e+1];
        inc[i][deg[i]++]=e;inc[j][deg[j]++]=e;
    }
    for(int e=0;e<m;e++){
        ad[e]=0;
        for(int f=0;f<m;f++)if(f!=e && (a[e]==a[f]||a[e]==b[f]||b[e]==a[f]||b[e]==b[f]))ad[e]|=1u<<f;
    }
}
EXPORT int check(ui *ds,ui *pf,ui *res,int cap,ui *info){
    frozen=0;
    for(int e=0;e<m;e++){
        d[e]=3-__builtin_popcount(ds[e]&7);
        domain[e]=ds[e]|(d[e]?8:0);pref[e]=pf[e];
        if(pf[e]==8)frozen|=1u<<e;
    }
    loose=tight=row=0;limit=cap;out=res;
    dfs(m,0);
    info[0]=loose;info[1]=tight;
    return row;
}

```

### peel.py

```python
"""Unbounded palette search, 212 starts, P-P swaps and outer greedy extension."""
import ctypes as ct
from itertools import combinations,chain
from pysat.solvers import Solver
from pathlib import Path
import sys,json,time
C=ct.CDLL(str(Path(__file__).resolve().with_name('peel.dll')))
u=ct.c_uint
def seek(n,ends,cap=30,stop=0):
    m=len(ends)//2
    assert n<=21 and m==3*(n-1)//2
    C.init(n,(u*(2*m))(*ends))
    out=(u*(m*cap))()
    info=(u*2)()
    D=(u*m)()
    pf=(u*m)()
    E=list(zip(ends[::2],ends[1::2]))
    inc=[[e for e,p in enumerate(E) if v in p] for v in range(n)]
    X=[[10*e+c+1 for c in range(3)] for e in range(m)]
    Y=[[10*e+c+4 for c in range(4)] for e in range(m)]
    U=[[10*e+c+8 for c in range(3)] for e in range(m)]
    t=[1,0,1]
    trials=loose=tight=swaps=0
    with Solver(name='m22') as solver:
        add=solver.add_clause
        lookup=[]
        for e,(i,j) in enumerate(E):
            add(Y[e])
            for r,s in combinations(Y[e],2):add([-r,-s])
            for c in range(4):
                add([-Y[e][c], X[e][c] if c<3 else U[e][0]])
                if any(v<3 and (c==3 or c==t[v]) for v in (i,j)):add([-Y[e][c]])
            neighbors=sorted(set(inc[i]+inc[j])-{e})
            for k in range(1,4):
                z=U[e][k-1]
                # z iff at least k of the three P colors are absent.
                for ss in combinations(X[e],k):add([z,*ss])
                for ss in combinations(X[e],4-k):add([-z]+[-r for r in ss])
                # If a P-colored witness edge could use a fresh external color, improve it.
                for ss in combinations(neighbors,max(0,len(neighbors)-k+1)):
                    add([-z,Y[e][3]]+[Y[f][3] for f in ss])
            lookup.append({**{z:[-X[e][c] for c in range(3) if z>>c&1] for z in range(1,8)},
                           8:[-U[e][0]],16:[-U[e][1]],32:[-U[e][2]],128:[-Y[e][3]]})
        for es in inc:
            for e,f in combinations(es,2):
                for c in range(3):add([-Y[e][c],-Y[f][c]])
        for v in range(3):
            for e in inc[v]:
                w=sum(E[e])-v
                add([-X[e][t[v]]]+[Y[f][t[v]] for f in inc[w] if f!=e])
        while solver.solve():
            trials+=1
            mod=solver.get_model()
            for e in range(m):
                D[e]=sum(1<<c for c in range(3) if mod[X[e][c]-1]>0)
                pf[e]=next(1<<c for c in range(4) if mod[Y[e][c]-1]>0)
            rows=C.check(D,pf,out,cap,info)
            loose+=info[0];tight+=info[1];swaps+=rows-info[0]
            if not rows:
                return [trials,loose,tight,swaps],[list(D),list(pf)]
            for k in range(rows):
                add(list(chain.from_iterable(lookup[e][out[k*m+e]] for e in range(m))))
            if stop and trials>=stop:
                return [trials,loose,tight,swaps],'timeout'
    return [trials,loose,tight,swaps],None
if __name__=='__main__':
    path,*rest=sys.argv[1:]
    start,end,step,stop,cap=map(int,(rest+['0','100000000','1','0','30'][len(rest):]))
    t0=time.perf_counter()
    for i,line in enumerate(open(path)):
        if i>=end:break
        if i<start or (i-start)%step:continue
        n,*ends=map(int,line.split())
        stats,w=seek(n,ends,cap,stop)
        print(json.dumps([i,stats,w,round(time.perf_counter()-t0,3)]),flush=True)

```

### extend.py

```python
"""When all greedy tests fail, try a list-independent extension of the witness."""
from itertools import combinations
def mono(S,d,adj):
    # Integer polynomial product over unordered adjacent pairs, truncated.
    # Base 4 is sufficient for exponents <=2.
    if sum(d[i]-1 for i in S)<sum(len(adj[i]&S) for i in S)//2:return
    D={0:1}
    for i,j in combinations(sorted(S),2):
        if i not in adj[j]:continue
        D2={}
        for z,v in D.items():
            for k,s in [(i,1),(j,-1)]:
                if ((z>>(2*k))&3)+1<d[k]:
                    w=z+(1<<(2*k))
                    D2[w]=D2.get(w,0)+s*v
        D={z:v for z,v in D2.items() if v}
        if not D:return
    return min(D)
def improve(E,D,pf,U,Y):
    m=len(E)
    adj=[{j for j in range(m) if j!=i and set(E[i])&set(E[j])} for i in range(m)]
    T={i for i in range(m) if pf[i]==8}
    d=[3-x.bit_count() for x in D]
    for e in range(m):
        if e in T or d[e]==0:continue
        # Keep T outside R frozen. Recolor R and add e. Witness size grows by one.
        for k in range(len(T)+1):
            for subset in combinations(sorted(T),k):
                R=set(subset)|{e}
                K=set().union(*(adj[i] for i in R))-R
                b={i:len(adj[i]&(T-R)) for i in R}
                h={i:d[i]-b[i] for i in R}
                if min(h.values())<1:continue
                z=mono(R,h,adj)
                if z is None:continue
                # Only require exterior-edge status on R and that other neighbors
                # not currently exterior stay non-exterior (preserves the bound).
                yield ([-U[i][b[i]+((z>>(2*i))&3)] for i in sorted(R)]+
                       [-Y[i][3] for i in sorted(R-{e})]+
                       [Y[i][3] for i in sorted((K-T)|{e})])
                break
            else:continue
            break

```

### strong.py

```python
"""Unbounded palette search, 212 starts, P-P swaps and outer greedy extension."""
import ctypes as ct
from itertools import combinations,chain
from pysat.solvers import Solver
from pathlib import Path
import sys,json,time
from extend import improve
C=ct.CDLL(str(Path(__file__).resolve().with_name('peel.dll')))
u=ct.c_uint
def seek(n,ends,cap=30,stop=0):
    m=len(ends)//2
    assert n<=21 and m==3*(n-1)//2
    C.init(n,(u*(2*m))(*ends))
    out=(u*(m*cap))()
    info=(u*2)()
    D=(u*m)()
    pf=(u*m)()
    E=list(zip(ends[::2],ends[1::2]))
    inc=[[e for e,p in enumerate(E) if v in p] for v in range(n)]
    X=[[10*e+c+1 for c in range(3)] for e in range(m)]
    Y=[[10*e+c+4 for c in range(4)] for e in range(m)]
    U=[[10*e+c+8 for c in range(3)] for e in range(m)]
    t=[1,0,1]
    trials=loose=tight=swaps=0
    with Solver(name='m22') as solver:
        add=solver.add_clause
        lookup=[]
        for e,(i,j) in enumerate(E):
            add(Y[e])
            for r,s in combinations(Y[e],2):add([-r,-s])
            for c in range(4):
                add([-Y[e][c], X[e][c] if c<3 else U[e][0]])
                if any(v<3 and (c==3 or c==t[v]) for v in (i,j)):add([-Y[e][c]])
            neighbors=sorted(set(inc[i]+inc[j])-{e})
            for k in range(1,4):
                z=U[e][k-1]
                # z iff at least k of the three P colors are absent.
                for ss in combinations(X[e],k):add([z,*ss])
                for ss in combinations(X[e],4-k):add([-z]+[-r for r in ss])
                # If a P-colored witness edge could use a fresh external color, improve it.
                for ss in combinations(neighbors,max(0,len(neighbors)-k+1)):
                    add([-z,Y[e][3]]+[Y[f][3] for f in ss])
            lookup.append({**{z:[-X[e][c] for c in range(3) if z>>c&1] for z in range(1,8)},
                           8:[-U[e][0]],16:[-U[e][1]],32:[-U[e][2]],128:[-Y[e][3]]})
        for es in inc:
            for e,f in combinations(es,2):
                for c in range(3):add([-Y[e][c],-Y[f][c]])
        for v in range(3):
            for e in inc[v]:
                w=sum(E[e])-v
                add([-X[e][t[v]]]+[Y[f][t[v]] for f in inc[w] if f!=e])
        while solver.solve():
            trials+=1
            mod=solver.get_model()
            for e in range(m):
                D[e]=sum(1<<c for c in range(3) if mod[X[e][c]-1]>0)
                pf[e]=next(1<<c for c in range(4) if mod[Y[e][c]-1]>0)
            rows=C.check(D,pf,out,cap,info)
            loose+=info[0];tight+=info[1];swaps+=rows-info[0]
            if not rows:
                improved=False
                for clause in improve(E,D,pf,U,Y):
                    assert all(mod[abs(z)-1]!=z for z in clause)
                    add(clause)
                    improved=True
                if improved:continue
                return [trials,loose,tight,swaps],[list(D),list(pf)]
            for k in range(rows):
                add(list(chain.from_iterable(lookup[e][out[k*m+e]] for e in range(m))))
            if stop and trials>=stop:
                return [trials,loose,tight,swaps],'timeout'
    return [trials,loose,tight,swaps],None
if __name__=='__main__':
    path,*rest=sys.argv[1:]
    start,end,step,stop,cap=map(int,(rest+['0','100000000','1','0','30'][len(rest):]))
    t0=time.perf_counter()
    for i,line in enumerate(open(path)):
        if i>=end:break
        if i<start or (i-start)%step:continue
        n,*ends=map(int,line.split())
        stats,w=seek(n,ends,cap,stop)
        print(json.dumps([i,stats,w,round(time.perf_counter()-t0,3)]),flush=True)

```

### more.py

```python
from cases import rand
from itertools import chain
from attack import seek
import json,sys,time
seed=246802
w=int(sys.argv[1])
start=time.perf_counter()
for i,E in enumerate(rand(13,144,seed)):
    if i%2!=w:continue
    ends=list(chain.from_iterable(E))
    r,y=seek(13,ends,4,10,3500)
    print(json.dumps([i,r,y,round(time.perf_counter()-start,3),ends]),flush=True)
    if isinstance(y,list):break

```

### near.py

```python
"""Use the same 212 enumerator in the real list search; count A with no first exit."""
import ctypes as ct,sys,json,random,time
from pathlib import Path
from itertools import chain
from cases import rand
C=ct.CDLL(str(Path(__file__).resolve().with_name("near.dll")))
u=ct.c_uint
def samples(n,N,H,seed):
    rng=random.Random(seed)
    m=(n-1)*3//2
    bit=(u*m)()
    info=(u*4)()
    score=-1
    stats=[0,0,0,0,0,0]
    t0=time.perf_counter()
    for i,E in enumerate(rand(n,N,seed+1)):
        C.init(n,(u*(m*2))(*chain.from_iterable(E)))
        for j in range(H):
            p=rng.randrange(2,13)
            for k,(a,b) in enumerate(E):
                bit[k]=7 if a<3 or rng.randrange(16)>=p else rng.choice((11,13,14))
            C.evaluate(bit,info)
            a,b,c,h=info
            stats[0]+=1
            if not a:continue
            stats[1]+=1
            if not b:continue
            stats[2]+=1
            if a==b:stats[3]+=1
            level=(b/a,-a,-c)
            if score==-1 or level>score:
                score=level
                print(json.dumps(dict(i=i,j=j,E=E,L=list(bit),A=a,blocked=b,escapes=c,one=h)),flush=True)
            if a==b:return
        if (i+1)%100==0:print(json.dumps([i+1,stats,time.perf_counter()-t0]),flush=True)
    print(json.dumps([N,stats,time.perf_counter()-t0]),flush=True)
if __name__=='__main__':samples(*map(int,sys.argv[1:]))

```

### near.c

```c
/* Exact separation oracle. Color set = bits 0..q-1, q<=15.
   Input lists as masks, outputs sets of required (edge,color) entries.
   No compiler-specific headers needed. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int ui;
#define M 45
#define N 31
static int n,m,row,limit,loose,tight,fail,steps,ind,seed;
static ui a[M],b[M],domain[M],use[N],value[M],mask[M],*out,hit[M],pref[M];
static int deg[N],inc[N][3];
static const ui target[3]={2,1,2};
static inline void emit(void){

    row++;
}
static void leaf(void){
    int e,u,f,v;
    for(e=0;e<m;e++) mask[e]=value[e];
    for(v=0;v<3;v++) if(use[v]!=7){loose++;emit();return;}
    tight++; int before=row;
    for(v=0;v<3 && row<limit;v++)for(int i=0;i<2 && row<limit;i++){
        e=inc[v][i]; u=v;
        ui c=target[v];
        int t=0;
        while(1){
            if(!(domain[e]&c))break;
            mask[e]|=c; hit[t++]=e;
            u=a[e]+b[e]-u;
            f=-1;
            for(int j=0;j<deg[u];j++)if(value[inc[u][j]]==c){f=inc[u][j];break;}
            if(f<0){if(u>v)emit();break;}
            c=value[e];e=f;
        }
        while(t){e=hit[--t];mask[e]=value[e];}
    }
    if(row==before)fail++; if(row==before+1)steps++;
}
static void dfs(int left){
    if(left==0){leaf();return;}
    int min=99,best=-1;
    ui choices=0;
    for(int e=0;e<m;e++)if(!value[e]){
        ui avail=domain[e]&~(use[a[e]]|use[b[e]]);
        if(!avail)return;
        int k=__builtin_popcount(avail);
        if(k<min){best=e;min=k;choices=avail;if(k==1)break;}
    }
    int i=a[best],j=b[best];
    while(choices && row<limit){
        ui c=choices&-choices;
        if(choices&pref[best])c=pref[best];
        choices^=c;value[best]=c;use[i]|=c;use[j]|=c;
        dfs(left-1);
        value[best]=0;use[i]^=c;use[j]^=c;
    }
}
EXPORT void init(int nn,ui *ends){
    n=nn;m=(n-1)*3/2;
    for(int v=0;v<n;v++){deg[v]=0;use[v]=(v<3)?target[v]:0;}
    for(int e=0;e<m;e++){
        int i=a[e]=ends[2*e], j=b[e]=ends[2*e+1];
        inc[i][deg[i]++]=e;inc[j][deg[j]++]=e;
    }
}

EXPORT void evaluate(ui *ds,ui *info){
    for(int e=0;e<m;e++){domain[e]=ds[e];pref[e]=0;}
    loose=tight=fail=steps=row=0;limit=2000000000;
    dfs(m);
    info[0]=tight;info[1]=fail;info[2]=row;info[3]=steps;
}

```

### family.py

```python
"""A three-state core with six-color arms. Ports 0,1,2. Edge IDs start at 0."""
from itertools import product,combinations
import sys,json
P=(1,2,3)
def legal(E,L,A):
    used=set()
    for (a,b),l,c in zip(E,L,A,strict=True):
        assert a!=b and c in l and len(set(l))==3
        for v in a,b:
            assert (v,c) not in used
            used.add((v,c))
def boxes(E,A):
    return {''.join(map(str,w)) for w in product(*(set(P)-{c for e,c in zip(E,A) if v in e} for v in range(3)))}
def triangle(w):
    for a,b,c in product((1,2,4),(1,2,4),(1,3,4)):
        if len({a,b,c})==3 and all(int(x) not in F for x,F in zip(w,((a,c),(a,b),(b,c)))):return (a,b,c)
def solutions(E,L,n,init=()):
    A=[0]*len(E)
    used=[set() for i in range(n)]
    for i,c in init:used[i].add(c)
    def rec(k):
        if k==len(E):
            yield tuple(A)
            return
        a,b=E[k]
        for c in L[k]:
            if c in used[a] or c in used[b]:continue
            used[a].add(c);used[b].add(c);A[k]=c
            yield from rec(k+1)
            used[a].remove(c);used[b].remove(c)
    yield from rec(0)
def core():
    E=[]
    G=[(1,3),(8,1),(8,4),(9,1),(9,4)]
    n=10
    for a,b,l,missing in [(3,0,3,3),(3,2,2,1),(3,4,2,2),(4,6,3,3),(4,8,2,1),
                           (5,0,3,1),(5,2,2,3),(5,6,2,2),(6,7,1,0),(7,1,1,3),(7,9,1,1)]:
        path=[a]+list(range(n,n+l-1))+[b]
        E.extend(zip(path,path[1:]))
        G.extend((i,missing) for i in path[1:-1])
        n+=l-1
    assert n==21 and len(E)==22 and len(G)==16
    A=list(solutions(E,[P]*len(E),n,G))
    assert len(A)==3
    S={next(iter(boxes(E+[(v,21+i) for i,(v,c) in enumerate(G)],z+tuple(c for v,c in G)))):z for z in A}
    assert set(S)=={'212','123','321'}
    return E,G,S
def matching(E,G):
    # Append the three root edges, labeled 1,2,3. Pair the vacant slots by color.
    T=next(solutions(E,[P]*len(E),21,enumerate(P)))
    free=[set(P) for v in range(21)]
    for v,c in enumerate(P):free[v].remove(c)
    for (a,b),c in zip(E,T):
        free[a].remove(c);free[b].remove(c)
    slots=[min(free[v]) if len(free[v])==1 else None for v,c in G]
    for i,(v,c) in enumerate(G):
        slots[i]=min(free[v]);free[v].remove(slots[i])
    pairs=[]
    for c in P:
        I=[i for i,z in enumerate(slots) if z==c]
        assert len(I)%2==0
        pairs.extend(zip(I[::2],I[1::2]))
    return T,slots,pairs
def wire(j,guard):
    if j==0:return guard,(1,2,3) if guard!=4 else (2,3,4)
    if j%2:return 5,(4,5,6)
    return 1,P
def build(k):
    assert k>=1
    E,G,S=core()
    T,slots,pairs=matching(E,G)
    E=E.copy(); L=[P]*len(E);T=list(T); S={t:list(z) for t,z in S.items()}
    n=21;chains={}
    def add(a,b,l,d,t):
        i=len(E)
        E.append((a,b));L.append(tuple(l));T.append(t)
        for z in S.values():z.append(d)
        return i
    for i,h in pairs:
        c=slots[i]
        assert c==slots[h]
        ends=[]
        for r in i,h:
            v,guard=G[r]
            chain=[]
            for j in range(k):
                d,l=wire(j,guard); other=sorted(set(l)-{d})
                u,w=n,n+1;n+=2
                e=add(v,u,l,d,c)
                par=other+[wire(j+1,guard)[0]]
                F=[add(u,w,par,x,y) for x,y in zip(other,sorted(set(P)-{c}))]
                chain.append((e,*F))
                v=w
            ends.append(v);chains[r]=chain
        d,l=wire(k,G[i][1]);z=add(*ends,l,d,c)
        chains[i].append((z,));chains[h].append((z,))
    assert n==21+32*k and len(E)==30+48*k
    H=E+[(a,n) for a in range(3)]
    legal(H,[P]*len(H),T+list(P))
    assert all(sum(v in e for e in H)==3 for v in range(n+1))
    for name,A in S.items():
        legal(E,L,A);assert boxes(E,A)=={name}
    # Free a 1 for the guard at port 1. Only single-edge components are used.
    Z=S["212"].copy()
    ch=chains[0]
    walk=[]
    def change(e,c):
        old=Z[e]
        assert old!=c and all(Z[f] not in (old,c) for f,F in enumerate(E) if f!=e and set(E[e])&set(F))
        Z[e]=c
        legal(E,L,Z)
        walk.append((e,old,c))
    for j in range(k,0,-1):
        e=ch[j][0]
        old=Z[e]
        change(e,min(set(L[e])-{old}))
        change(ch[j-1][1],old)
    assert boxes(E,Z)=={'212'}
    prepared=Z.copy()
    change(ch[0][0],1)
    assert boxes(E,Z)=={'232'} and triangle('232')
    return dict(k=k,n=n,E=E,L=L,T=T,starts=S,walk=walk,prepared=prepared,escape=Z,triangle=triangle('232'))
def show(z):
    return ''.join(map(str,z))
if __name__=='__main__':
    E,G,S=core();T,slots,pairs=matching(E,G)
    print('core',E,'guards',G,'T',show(T),'slots',show(slots),'pairs',pairs)
    print('core states',{s:show(z) for s,z in S.items()})
    for k in [1,2,3,8,25]:
        d=build(k)
        print('k, |W|, m, depth, starts per string',k,d['n'],len(d['E']),len(d['walk']),2**(16*k))
        if k==1:
            print('T',show(d['T']))
            for s,z in d['starts'].items():print('start',s,show(z))
            print('walk',d['walk'],'prepared',show(d['prepared']),'escape',show(d['escape']),'triangle',d['triangle'])
    if len(sys.argv)>1:
        k=int(sys.argv[1])
        with open(f'family{k}.json','w') as f:json.dump(build(k),f,indent=1)

```

### verify.py

```python
"""Independent small-state closure and exact counting on the delay family."""
from family import P,build,boxes,legal,show,solutions,triangle
from itertools import product,combinations
from collections import Counter
from math import prod
import json
F={show(t) for t in product(P,repeat=3) if not triangle(show(t))}
assert F==set("113 121 123 212 223 311 321 322 323".split())
def kempe(E,L,A):
    colors=sorted(set().union(*map(set,L)))
    for a,b in combinations(colors,2):
        remaining={e for e,c in enumerate(A) if c in (a,b)}
        while remaining:
            part={min(remaining)}
            while True:
                used=set().union(*(E[e] for e in part))
                more={e for e in remaining-part if set(E[e])&used}
                if not more:break
                part|=more
            remaining-=part
            if all(a+b-A[e] in L[e] for e in part):
                B=tuple(a+b-c if e in part else c for e,c in enumerate(A))
                legal(E,L,B)
                yield B,(a,b,sorted(part))
def mix(E,A,B,n):
    # Direct 2-choice backtracking, independent of implication graphs.
    return solutions(E,[sorted({a,b}) for a,b in zip(A,B)],n)
def small(E,L,n):
    O=set(solutions(E,L,n))
    Q={c:boxes(E,c) for c in O}
    A={c for c in O if '212' in Q[c]}
    D={c for c in O if Q[c]&{'123','321'}}
    prev=A|D
    history=[len(prev)]
    while True:
        new=prev.copy()
        for a in prev:
            new.update(z for z,t in kempe(E,L,a))
        for a,b in combinations(prev,2):
            got=set(mix(E,a,b,n))
            assert got=={c for c in O if all(z in (x,y) for x,y,z in zip(a,b,c))}
            new.update(got)
        assert new<=O
        if prev==new:break
        prev=new
        history.append(len(prev))
    print('small',len(O),len(A),len(D),history,sum(bool(Q[c]-F) for c in A|D))
    print('boxes',sorted((show(c),sorted(Q[c])) for c in A|D))
    return O,Q
def tests():
    print('F',sorted(F))
    small([(0,1),(1,2),(2,0)],[P]*3,3)
    E=[(0,3),(0,3),(3,4),(4,1),(4,2),(1,2)]
    L=[tuple(map(int,l)) for l in ['124','124','234','124','234','234']]
    O,Q=small(E,L,5)
    a=(1,2,4,1,2,3); b=(1,2,4,1,3,2)
    assert '321' in Q[a] and '331' in Q[b] and b in dict(kempe(E,L,a))
    print('test swap',dict(kempe(E,L,a))[b],triangle('331'))
def count(E,L,n,target='',fixed=None):
    # Vertex tables on incident edge indices. Sum out one edge variable at a time.
    import functools
    fixed=fixed or {}
    domains=[(fixed[e],) if e in fixed else l for e,l in enumerate(L)]
    fs=[]
    for i in range(n):
        S=tuple(e for e,p in enumerate(E) if i in p)
        h=int(target[i]) if i<len(target) else 0
        fs.append((S,{t:1 for t in product(*(domains[e] for e in S)) if h not in t and len(set(t))==len(t)}))
    rem=set(range(len(E)))
    while rem:
        hood={e:set() for e in rem}
        for S,f in fs:
            for e in S:hood[e].update(S)
        e=min(rem,key=lambda e:(len(hood[e]),e))
        rem.remove(e)
        T=tuple(sorted(hood[e]-{e}))
        R=T+(e,)
        here=[([R.index(x) for x in S],f) for S,f in fs if e in S]
        fs=[(S,f) for S,f in fs if e not in S]
        new=Counter()
        for t in product(*(domains[j] for j in R)):
            val=1
            for idx,f in here:
                val*=f.get(tuple(t[j] for j in idx),0)
                if not val:break
            if val:new[t[:-1]]+=val
        fs.append((T,new))
    return prod(f.get((),0) for s,f in fs)
def family_test(k):
    r=build(k)
    E,L,n=r['E'],r['L'],r['n']
    W=['212','123','321']
    frozen={22+(6*k+1)*i+6*k:(5 if k%2 else 1) for i in range(8)}
    cnt=[count(E,L,n,w,frozen) for w in W]
    assert cnt==[2**(16*k)]*3
    assert count(E,L,n,'',frozen)==sum(cnt)
    full=[count(E,L,n,w) for w in W]
    print('family',k,'all',count(E,L,n),'starts',full,sum(full),'restricted',cnt)
    for s,A in r['starts'].items():
        assert all(not (boxes(E,B)-F) for B,_ in kempe(E,L,A))
    z=tuple(r['prepared']); q=tuple(r['escape'])
    assert q in dict(kempe(E,L,z))
    print('full start exit',dict(kempe(E,L,z))[q])
def near(n):
    R=[json.loads(l) for l in open(f'near{n}.out') if l.startswith('{')][-1]
    E=R['E'];L=[tuple(i+1 for i in range(4) if mask>>i&1) for mask in R['L']]
    O=set(solutions(E,L,n));Q={z:boxes(E,z) for z in O}
    A=[z for z in sorted(O) if '212' in Q[z]]
    D=[z for z in O if {'123','321'}&Q[z]]
    assert D and all(not (Q[z]-F) for z in A+D)
    T=next(solutions(E,[P]*len(E),n,enumerate(P)))
    K={a:dict(kempe(E,L,a)) for a in A}
    direct={a:sorted(z for z in K[a] if Q[z]-F) for a in A}
    B=[a for a in A if not direct[a]]
    assert len(B)==R['blocked'] and len(A)==R['A'] and sum(map(len,direct.values()))==R['escapes']
    aa=next(a for a in A if direct[a]);b=direct[aa][0];w=next(iter(Q[b]))
    print('near',n,E,list(map(show,L)),show(T))
    print('O A D blocked',len(O),len(A),len(D),len(B),'exit',show(aa),K[aa][b],show(b),w,triangle(w))
    # All Kempe distances from A to first escape.
    dist={a:1 for a in A if direct[a]}
    for i in range(2,len(A)+1):
        more={a:i for a in A if a not in dist and any(b in dist for b in K[a])}
        if not more:break
        dist.update(more)
    print('distances',sorted(Counter(dist.values()).items()),'infinite',len(A)-len(dist))
    C=set(A+D)
    fr=C.copy();sizes=[len(C)]
    while fr:
        fr={y for z in fr for y,t in kempe(E,L,z)}-C
        C|=fr
        if fr:sizes.append(len(C))
    assert C==O
    print('Kempe-only cumulative sizes',sizes)
    print('mixed escape',next(((show(a),show(b),show(c),sorted(Q[c])) for a,b in combinations(sorted(A+D),2) for c in mix(E,a,b,n) if Q[c]-F),None))
if __name__=='__main__':
    tests()
    for k in [1,2]:family_test(k)
    for n in [11,13]:near(n)

```

### digest.py

```python
"""Check that the logged runs cover every generated ID, and summarize counts."""
import json,sys
from pathlib import Path
from cases import connected,rand
from family import solutions,P
def rows(name):
    return [json.loads(x) for x in open(name)]
def read(n):
    R=[]
    for l in open(f'n{n}.in'):
        a,*v=map(int,l.split())
        assert a==n and len(v)==3*(n-1)
        E=list(zip(v[::2],v[1::2]))
        assert (0,2) not in E and connected(n,E)
        assert all(0<=i<j<n for i,j in E)
        assert all(sum(i in e for e in E)==(2 if i<3 else 3) for i in range(n))
        T=next(solutions(E,[P]*len(E),n,enumerate(P)))
        R.append(E)
    return R
def summary(name,r,expected):
    assert [z[0] for z in r]==list(range(expected))
    left=[z[0] for z in r if z[2] is not None]
    print(name,len(r),sum(z[1][0]==0 for z in r),[sum(x) for x in zip(*(z[1] for z in r))],left)
    return left
if __name__=='__main__':
    for n in (5,7,9,11):
        G=read(n)
        print('size',n,len(G),'simple',sum(len(set(e))==len(e) for e in G))
        if n<11:
            left=summary('peel',rows(f'p{n}.out'),len(G))
            if n==9:
                assert left==[7,32,108,156,261]
                assert open('hard9.in').read().splitlines()==[open('n9.in').read().splitlines()[i] for i in left]
                assert not summary('improve',rows('hard9.out'),len(left))
            else:assert not left
        else:
            assert not summary('four',sorted(sum((rows(f'seq{i}.out') for i in range(3)),[])),len(G))
    for n in (11,13):
        print('sample',n,rows(f'near{n}.out')[-1][1][:4])
    if 'large' in sys.argv:
        r=sorted(rows('large0.out')+rows('large1.out'))
        for (i,st,w,t,ends),E in zip(r,rand(13,144,246802),strict=True):
            assert list(zip(ends[::2],ends[1::2]))==list(E)
            assert w in (None,'timeout')
        print('closed',144-len(summary('thirteen',r,144)))

```

### finite/search.py

```python
"""SAT pruning for P1, testing all 212 starts against legal Kempe escapes."""
from itertools import combinations,product,permutations
from collections import Counter
from time import perf_counter
from pysat.solvers import Solver
import sys,json
# Vertices 0,1,2 are the ordered ports. Colors 0,1,2 encode printed 1,2,3.
# Directly reconstruct F, then independently check that every learned
# obstruction uses an actual successful coloring.
def expansion(w):
    for a,b,c in product((0,1,3),(0,1,3),(0,2,3)):
        if len({a,b,c})==3 and w[0] not in (a,c) and w[1] not in (a,b) and w[2] not in (b,c):return True
    return False
F={w for w in product(range(3),repeat=3) if not expansion(w)}
assert {''.join(str(c+1) for c in w) for w in F}==set("113 121 123 212 223 311 321 322 323".split())
def guard(A,inc):
    assert all(len({A[i] for i in J})==len(J) for J in inc)
    assert any(w not in F for w in product(*(set(range(3))-{A[e] for e in inc[v]} for v in range(3))))

def pairs(U):
    if not U:yield ();return
    for j in range(1,len(U)):
        for R in pairs(U[1:j]+U[j+1:]):
            yield ((U[0],U[j]),)+R
def canonical(E,n):
    adj=[[] for _ in range(n)]
    for i,j in E:adj[i].append(j);adj[j].append(i)
    best=None
    for P in [(0,1,2),(2,1,0)]:
        labels=list(P)+[3]*(n-3)
        while True:
            sig=[(labels[v],tuple(sorted(labels[w] for w in adj[v]))) for v in range(n)]
            ids={z:i for i,z in enumerate(sorted(set(sig)))}
            new=[ids[z] for z in sig]
            if labels==new:break
            labels=new
        groups=[[i for i in range(n) if labels[i]==c] for c in sorted(set(labels))]
        for choices in product(*(permutations(group) for group in groups)):
            h=[0]*n
            for j,v in enumerate(k for g in choices for k in g):h[v]=j
            key=tuple(sorted((min(h[i],h[j]),max(h[i],h[j])) for i,j in E))
            if best is None or key<best:best=key
    return best

def graphs(n):
    assert n>=5 and n%2==1
    ms=[list(pairs(tuple(i for i in range(n) if i!=k))) for k in range(3)]
    seen=set()
    for a in ms[0]:
        if a[0] not in ((1,2),(1,3)):continue
        if a[0]==(1,3) and a[1]!=(2,4):continue
        if a[1:]!=next(pairs(tuple(i for i in range(2,n) if i!=a[0][1]))):continue
        for b,c in product(*ms[1:]):
            E=tuple(sorted(a+b+c))

            S={0}
            for _ in range(n):
                for i,j in E:
                    if i in S or j in S:S.update((i,j))
            if len(S)!=n:continue
            key=canonical(E,n)
            if key in seen:continue
            seen.add(key)
            yield E
def search(n,E,q):
    m=len(E); U=range(q); bits=tuple(1<<c for c in U)
    # color variables x(e,c) indicate inclusion of c in the static list.
    x=[[e*q+c+1 for c in U] for e in range(m)]
    # y(e,c) indicates selection in one tight 212 witness.
    y=[[e*q+c+1+m*q for c in U] for e in range(m)]
    inc=[[e for e in range(m) if i in E[e]] for i in range(n)]
    target=[1,0,1]
    with Solver(name='cadical195') as s:
        add=s.add_clause
        for e,(i,j) in enumerate(E):
            for X in combinations(x[e],4):add([-z for z in X])
            for X in combinations(x[e],q-2):add(list(X))
            add(y[e])
            for a,b in combinations(y[e],2):add([-a,-b])
            for c in U:
                add([-y[e][c],x[e][c]])
                if any(t<3 and (c>=3 or c==target[t]) for t in (i,j)):add([-y[e][c]])
        for I in inc:
            for e,f in combinations(I,2):
                for c in U:add([-y[e][c],-y[f][c]])
        stats=Counter()
        def starts(M):
            use=[2,1,2]+[0]*(n-3)
            cur=[None]*m
            def rec(left):
                if not left:
                    yield tuple(cur)
                    return
                arg=None; k=q+1
                for e in left:
                    i,j=E[e]
                    avail=M[e]&~(use[i]|use[j]); num=avail.bit_count()
                    if num<k:
                        if not num:return
                        arg=e; k=num; avail0=avail
                i,j=E[arg];rem=[e for e in left if e!=arg]
                while avail0:
                    d=avail0&-avail0;avail0-=d
                    use[i]|=d;use[j]|=d;cur[arg]=d.bit_length()-1
                    yield from rec(rem)
                    use[i]^=d;use[j]^=d
            return rec(range(m))
        def escapes(A):
            # paths from a port endpoint with target (the port's missing color) and other P color
            for v in range(3):
                for e in inc[v]:
                    color=target[v]
                    u=v;f=e;need=[]
                    while True:
                        need.append(x[f][color])
                        color,Aprev=A[f],color
                        u=sum(E[f])-u
                        f=next((j for j in inc[u] if A[j]==Aprev),None)
                        if f is None:break
                    if u>=3 or u>v:yield need
        while s.solve():
            model=s.get_model()
            M=[sum(bits[c] for c,z in enumerate(X) if model[z-1]>0) for X in x]
            caught=False
            stats['trials']+=1
            for A in starts(M):
                basecl=[-x[e][c] for e,c in enumerate(A)]
                if any(c>=3 and min(E[e])<3 for e,c in enumerate(A)):
                    guard(A,inc)
                    stats['loose_212']+=1;add(basecl);caught=True
                else:
                    for T in escapes(A):
                        if all(model[z-1]>0 for z in T):
                            B=list(A)
                            for z in T:
                                e,d=divmod(z-1,q); B[e]=d
                            guard(B,inc)
                            stats['kempe']+=1
                            add(basecl+[-z for z in T]);caught=True
            if not caught:
                return dict(stats),[''.join(str(c+1) for c in U if L&bits[c]) for L in M]
        return dict(stats),None
if __name__=='__main__':
    n,q=map(int,sys.argv[1:3])
    limit=int(sys.argv[3]) if len(sys.argv)>3 else None
    start=perf_counter()
    total=Counter(); count=0; infeasible=0; hit=False
    for i,E in enumerate(graphs(n)):
        if i==limit:break
        T,M=search(n,E,q)
        count+=1; total.update(T); infeasible+=int(not T)
        print(json.dumps(dict(i=i,E=E,stats=T,solution=M)),flush=True)
        if M:
            hit=True;break
    print(json.dumps(dict(n=n,q=q,limit=limit,graphs=count,initial_unsat=infeasible,stats=dict(total),survivor=hit,seconds=round(perf_counter()-start,3))),flush=True)

```

## 附录 C　原始数据、日志和源码压缩包

SHA256 = a1d20ee19af0a48f11eda19abfc7c99e2a54d72f1d336accac550fa1b1872b0a

<details>
<summary>展开 Base64 数据</summary>

```text
<!-- P1_DATA_START -->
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
kUG938DkFuxrexoUxjABYtKmMsbVoPEp+Ywta2Dx5A04fpr9oVvWr96yKnHTUL9zCKmZNrrV2tG71g3ClM2C8Qe1kiOBPVimhY63Mj8zqFrPIA
2YeJORK++CWoLBBO87sxNlZ/ekoV9Kxdjn+Tj4sXcEb+U1SLWmNZPybK7LbOAzXvUY+dawpayzqePNR43qJunRx2/v44v9cVRTy2izSOHZOR52
dePCwplBhGH3uj9WGXhmtkWs27Mx5KiuhU0fJix+6S8M6+q5KLEuqS66sejk7NtGRi3/sko8pVr7J6c9b+WUNa8d3mZFS/RVSWl5d/Er47S6v9
zV7k84OLRevI419OL0E7zvwqqlwEMY2auDfr+NrP98dVzw8mvDNRNZ1dPZFnVfJRbFHPQhVYtVQEBg1X/exSVrTmtcGRTq0pOd6aeYqfl/HWUk
OzKhmeotoy/twNzG9zj2OcZ0JLzeM/rLeyIBPlq17ouf8WmbG+m+5m6XyTyxtzEpjJEJOnrd/l/f5tT12E4k5e4zG0ZR0vm4+fyqLK+WRbLtRh
ix7928NS1VvO1VsTiPmIsQ+f4fu5yEFKMduUcS08uz/nfXsqfl7q83YrY0q6sDhBNK6tHSRj7VqZ30ZmksUw0Zm9pvFsT+V+/60n3bysG1tQjI
RXv28rSalGNTnLVjHNrSR8dc8Mj6a7NoOS4I5k5Z6/P/y8VG9Ax/JE7VZUzee3faZ7lrXM95lmR1A2+oxGmzVCPONhgpuyOtQ6wfNcoGvji3ui
IAw8mXuwIxaMMIme37zF4LRSdLTqzU7h+U3ZyrOf8uhaSVBBXIBCNtx11mYs4V2rrJXlwpmEWOcp0KElko7WWdCNPNxUJGHg9M3lxFBCn8UlP8
VsJilHIp5aBRn8bgbwU4XqBpNy1/bTuw5o5ydrvaps785WaaWmp9T6BR78vPYsk1hxjDVFJ61T39kKnuTWb3fLQutQ8veXO/WVaW50iLHATGzS
yPxbaz+/2mq7iTJsTcR+qybwTngV32pkqJjHxSpayPFv6SqfJ6dPKzVHrCQtbypr7OxleHdzK0syMQ+E+bKFsvU8fEY1tQbNEY+U0EeLaowNP2
G2yiw3qmQWqzwwwhM3prUD9OFQc8SOS3QTeZ1E78b6AR74W+YfOdTlVBWWBBe3IqtLjvR8num1+/HN+HrO7QyV4Ml8UGIV6UTrCHjuwRmyZJ4Z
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
AAApACkA7wgAAMx+AgAAAA==
<!-- P1_DATA_END -->
```

</details>
