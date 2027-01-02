# P0 九项计算结果｜一个挡住全部指定修补规则的八点图

2026-12-22　LECC · A 分支 · P0 第一类。本文自含图、列表、手算、可执行源码与输出。计算和推导均在本地完成，未经外部同行评审，也未做 Lean 形式化。

**结案范围。** 固定 $x=3,y=1,z=2$ 和 $P=\{1,2,3\}$。在 $B_X(P)=9$ 时，允许任意次普通交替圈交换，再用指定的四种直接修补、六种单匹配外色修补及双向交替路径规则，仍可能错过全部逃逸解。下面给出一个连通简单三正则 Class-1 图。该图有 **120 个合法内部解，70 个能逃逸**。所以可以停止尝试用原规则覆盖全部九项情形。P0 第一类能否在九项时真实出现仍未确定，原有 $B_X\ge9$ 下界没有改成 10。

**最短复核。** 第 2 节给出图表和一条显式逃逸解。第 3 节用手算核完所有规则。第 4 节给出任意规模的第三色判据。第 5 节说明怎样放宽修补，并把一次判定压到至多 42 个位置。第 6 节给出任意大实例。第 7 至 9 节记录搜索、文献、运行输出和完整源码。

~~~mermaid
flowchart TD
    A["P0 第一类候选，九个缺色项"] --> B["受限抽象，两个根路径均含对应的全部缺 3 项"]
    B --> C["两条路径的缺 3 顺序都必须是偶、奇、偶"]
    C --> D["八点实现，普通分解仅一种"]
    D --> E["双向路径规则失败，换圈只会换名"]
    D --> F["四种直接修补均冲突"]
    D --> G["六种固定方案，精确补完后逃逸数均为 0"]
    D --> H["不固定匹配，120 个合法解中有 70 个逃逸"]
    H --> I["放开缺色边的选择，或让第零匹配用第三色"]
    I --> J["该例排除，普遍九项问题仍开放"]
~~~

## 1　问题和三项屏障

假定 $H$ 是有限连通三正则无环多重图，且给定三个完美匹配构成的分解 $M_0,M_1,M_2$。删去根边 $r=uv\in M_0$ 得 $X$，记 $N_0=M_0-\{r\}$，$N_i=M_i$（$i=1,2$）。内边各有三种不同的静态颜色，合法解要求每条边取自自身列表且共端点边异色。令 $F_u,F_v$ 为两端各自用掉的两种颜色。第一类要求对每一个合法内部解都有
$$
x\in F_u\cap F_v,\qquad y\in F_u\cup F_v.
$$
只要存在一解使 $u$ 避 $x$、$v$ 避 $x$ 或两端同时避 $y$，便称逃逸。每条边可贡献多个缺色项，$B_X(P)=\sum_e|P\setminus L(e)|$。

- **在线**　先读取同一套完整列表，再决定缺色边、匹配颜色和余圈着色。没有得到 $G_8$ 的在线三色策略。
- **核定向**　只用普通分解、直接着色和有限关系合成，不需要假设非二分图线图存在满足 Galvin 出度界的核完美定向。
- **DP**　外色 4 在每条边上指同一颜色。相同二列表在偶圈上可交替着色，依赖端点处颜色对应没有扭转。

本文不使用最小反例归纳假设。除第 4、5 节明确说明使用的项目必要条件外，反例本身可直接核验。

## 2　实例与逃逸证书

顶点为 $0,\ldots,7$，$u=0,v=1$。边号从 0 起，边 70 指无向边 $\{7,0\}$。列表 124 表示 $\{1,2,4\}$。末列是一整个解，不能按列任意混搭。

| 编号 | 边 | 普通匹配 | 静态列表 | 缺少的基础色 | 逃逸解 |
|---:|:---:|:---:|:---:|:---:|---:|
| 0 | 01 | 0 | 根边已删 | — | — |
| 1 | 23 | 0 | 124 | 3 | 1 |
| 2 | 45 | 0 | 124 | 3 | 1 |
| 3 | 67 | 0 | 234 | 1 | 2 |
| 4 | 12 | 1 | 123 | — | 3 |
| 5 | 34 | 1 | 124 | 3 | 2 |
| 6 | 56 | 1 | 234 | 1 | 3 |
| 7 | 70 | 1 | 134 | 2 | 3 |
| 8 | 02 | 2 | 123 | — | 2 |
| 9 | 14 | 2 | 134 | 2 | 4 |
| 10 | 36 | 2 | 124 | 3 | 4 |
| 11 | 57 | 2 | 234 | 1 | 4 |

每行匹配在 $H$ 中恰好覆盖每点一次。按列 $x,y,z$ 排列，三行缺色数为
$$
\begin{pmatrix}2&1&0\\1&1&1\\1&1&1\end{pmatrix}.
$$
故额外一项正好在 $(0,x)$。本例只需一个外色，九项在九条不同边上。这是找反例时选取的特例，不对一般输入作此要求。

按 1 至 11 号边读，解为 **11232332444**。在顶点 $0,1$ 用色分别为 $\{2,3\},\{3,4\}$，两端都避开 $y=1$。顶点 2 至 7 的用色集依次为 $123,124,124,134,234,234$。每处都无冲突。

## 3　原规则为什么全部失效

### 3.1　所有普通分解与双向路径

收缩三角形 $012$ 和 $567$ 得 $K_4$。普通三边染色中，每个三角形的三条外接边互异，一旦外接边定色，内部三边的颜色唯一。$K_4$ 的三个完美匹配正是三组对边，所以本图只存在一个无序普通分解。三对匹配的并各为一条八圈。交换整圈仅会互换匹配的名称。固定根所在的匹配为第零行后，只剩后两行互换，四种排列和六个测试已经覆盖这个对称性。

| 由 0 到 1 的路径 | 沿途的边，非编号 | 缺 3 的位置，从 1 起 |
|---|---|---|
| $(M_0\cup M_1)-\{r\}$ | 70、67、56、45、34、23、12 | 4、5、6 |
| $(M_0\cup M_2)-\{r\}$ | 02、23、36、67、57、45、14 | 2、3、6 |

两行都是偶位缺 3、奇位缺 3、偶位缺 3。反向读仍有奇位缺 3 夹在两个偶位缺 3 之间。所需的“全部缺 3 奇位都早于全部缺 3 偶位”两向均失败。第三个圈是 70、57、56、36、34、14、12、02。这里的唯一性还排除了其他互不可达的普通分解。

### 3.2　四种直接修补

三位串表示分别给 $N_0,N_1,N_2$ 的基础色。每条需要修补的边都**只有外色 4 可选**，所以此处相邻确实造成必然冲突。

| 排列 | 被迫改用 4 的边 | 冲突顶点 |
|---|---|---|
| 312 | 23、45、56、14 | 4、5 |
| 321 | 23、45、70、57 | 5、7 |
| 132 | 67、34、14 | 4 |
| 123 | 67、70、36 | 6、7 |

### 3.3　六种固定匹配，允许对余边精确补完

固定 $(i,c)$ 的意思是 $N_i$ 中允许 $c$ 的边一律染 $c$，不允许的边一律染表内外色 4。下表的“补完”只检验真实内边着色，**不额外限定端点**。再从这些补完中检查三种逃逸目标的并集。这个检验包含了原规则的虚拟端点限制和单元素表传播能给出的所有成功情况。

| $(i,c)$ | 固定色串，按该行边号顺序 | 合法补完数 | 逃逸数 | 余边被迫取色或矛盾 |
|---|---|---:|---:|---|
| $(0,3)$ | 443 | 0 | 0 | 56 与 57 均只能取 2 |
| $(0,1)$ | 114 | 1 | 0 | 36 取 2，依次迫使 34、14、12、02、70 取 4、3、2、3、1 |
| $(1,1)$ | 1141 | 0 | 0 | 45 取 2，迫使 57 取 3、67 取 2，与 36 的唯一色 2 冲突 |
| $(1,2)$ | 2224 | 0 | 0 | 67 与 57 均只能取 3 |
| $(2,1)$ | 1114 | 1 | 0 | 45 取 2，迫使 34、23、12 取 4、2、3，且 70 只能取 3 |
| $(2,2)$ | 2422 | 0 | 0 | 45 与 34 均只能取 1 |

两行有补完的唯一解依次是 **11424313322** 与 **22234331114**。第一行的两端都用 3，且 0 用 1。第二行的两端都用 1、3。表中的强制链足以排除逃逸，唯一性也可沿余下的路径或圈继续传递，程序另做计数。

由此，任何只在这些固定色串之后加强余边求解的办法，都会漏掉本例。即使把全部剩余边交给精确 SAT，也无法改变已经固定的匹配色。

## 4　另一条可用的规则，让第零匹配用第三色

**局部判据，项目证明稿。** 设 $N_0$ 的每条边都允许 $z\ne x$，固定它们全用 $z$。对余边 $e$，若它与 $N_0$ 中的边相邻就令 $R(e)=L(e)\setminus\{z\}$，否则 $R(e)=L(e)$。后一种情况只可能是平行于根的边。令 $t$ 为 $u$ 或 $v$，$C$ 为 $M_1\cup M_2$ 中过 $t$ 的偶圈，$a,b$ 是其在 $t$ 处的两条边。若 $C$ 上至少两条边满足 $|R(e)|=3$（例如至少两条边原本缺 $z$），则在这种固定下，存在一个在 $t$ 避 $x$ 的内部解，当且仅当
$$
\left|(R(a)\setminus\{x\})\cup(R(b)\setminus\{x\})\right|\ge2.
$$

**证明。** 两个剩余集合均非空，能选出两个不同的颜色是必要条件。若 $a,b$ 都有三色，给它们各删去 $x$ 后，圈上每边仍至少两色。偶圈总可染。否则在 $a,b$ 之外必有一条三表边 $h$。先按条件给 $a,b$ 取不同的非 $x$ 色。沿剩余路径从两端分别贪心染到 $h$ 之前，把 $h$ 留到最后。此时最多有两个邻色要避开，三表足够。其他圈独立补完。平行二圈只会落在第一种情况。这里用到的偶圈事实也可直接证明，先各缩成二表。全同表交替用色。否则选相邻异表，从一条边取另一条表外的首色，沿背离另一条边的方向贪心，闭合时该首色不造成冲突。

本例 $N_0$ 全允许 2，余圈含两条缺 2 的边 70、14。在 0 处，70、02 去掉 2 和 3 后分别剩 $14,1$，可以选 $4,1$。在 1 处，12、14 分别剩 $1,14$，可以选 $1,4$。这是两个独立的存在性测试。实际全用 2 后恰有 8 个补完，其中 **22234441113** 在 0 避 3，**22211313444** 在 1 避 3。不存在两端同时避 3 的这种补完。

**对假想坏实例的推论。** 若全图内边恰有两条缺 $z$，且第一类成立，则每个普通分解中 $M_1,M_2$ 必须各含其中一条，且两条同处一个 $M_1\cup M_2$ 圈。理由是任一 $M_i$（$i=1,2$）全允许 $z$ 时，染成 $z$ 后余图是偶圈和一条根路径，删 $z$ 后列表至少为二，路径首边可避 $x$。若两条缺边分属两个圈，交换其中一圈也会使一个匹配全允许 $z$。

所以在该情形下 $N_0$ 全允许 $z$。若这个共同圈经过根端点，判据的两个集合只能是同一个单元素集。特别地，**两条缺 $z$ 边都不得碰到根端点**，否则其中至少一个集合有两个元素。该推论同样适用于不止九项、但恰好两条边缺 $z$ 的列表。共同圈不经过端点时，判据不保证可用。

在九格计数中，额外一项落在 $x$ 或 $y$ 列的六种情形全都恰有两条边缺 $z$，可直接用这个限制。对 P1 的 A1 归约，根为 $sw_2$，两条新增边的表均为 $P$，故此时 $W$ 内两条缺 $z$ 的边都必须避开 $w_2$。额外项落在 $z$ 列的三种情形有三条边缺 $z$，不能套用这个两条边的推论。

## 5　保留合法匹配色，允许缺色边自由取色

在 $(0,1)$ 这一行，两条本来允许 1 的边 23、45 仍染 1。只把 67 的修补色由 4 放宽到整张列表 234，选择 2 后重新补余边，就得到第 2 节的解。这里变动的是**一项预先固定的决定**，余边可重新染色。若坚持选外色，改选 $z=4$ 也会让 2 成为外色，此时 $B_X(\{1,3,4\})=9$，$(0,1)$ 的固定串 112 有三个逃逸补完。因此本例没有否定可以自适应更换第三色的规则。

| 固定目标 | $(0,3)$ | $(0,1)$ | $(1,1)$ | $(1,2)$ | $(2,1)$ | $(2,2)$ |
|---|---:|---:|---:|---:|---:|---:|
| 放宽后有逃逸补完的缺色边赋值数 / 总赋值数 | 2/9 | 2/3 | 1/3 | 1/3 | 2/3 | 1/3 |

分子按修补边赋值计，不能解读为完整着色数。这一加强在本例六行都有效，对一般九项尚无充分性证明。

### 固定一个分解后，任意图阶的有限检查界

下面是对给定分解的精确化简，适用于任意调色板和多重图。假定已通过原九格必要计数，即 $N_0$ 至少缺 $x,y$ 各一次，$N_1,N_2$ 至少各缺 $x,y,z$ 各一次，合计九项。每个目标 $(i,c)$ 的缺色边数 $d$ 为 1 或 2，且六个目标至多一个有 $d=2$。允许这 $d$ 条边任选表内颜色，六个目标总共最多试 $9+5\cdot3=24$ 个固定赋值。每次对三种逃逸目标分别加禁色，若固定边本身违禁则立即拒绝该目标。

**每个固定赋值和逃逸目标，读入图后只需保留至多 42 个余边位置作路径或圈的关系合成。** 这是计算时需要保留的长度界，不能用来限制原图阶数。证明如下。

1. 余图由偶圈以及至多一条从 $u$ 到 $v$ 的路径组成。记录三类位置。第一类为余图中原列表不同于 $P$ 的边。第二类为与 $d$ 条修补边相邻的余边。第三类为接触 $u,v$ 的余边。实际删除固定邻色和端点禁色，保留空表与单元素表。
2. 第 $i$ 行至少贡献 $d+1$ 个缺色项，因此第一类至多 $8-d$ 条。每条修补边的两个端点处至多各有两条余边，根的两个端点处同理。记录的位置至多 $(8-d)+4d+4=12+3d\le18$ 个。
3. 把同一分量上连续的记录位置合并成段。第一类至多贡献 $8-d$ 段。一个修补端点所触的余边彼此连续，至多贡献一段，根端点同理。故记录段数至多 $(8-d)+2d+2=10+d\le12$。重复计入只会放大上界。
4. 无记录的圈可直接二色交替补完。路径首末位置均已记录。因此未记录的非空间隔至多 12 段。每个间隔上所有余表**恰好**同为 $P\setminus\{c\}$。长度为奇数时首尾相同，偶数时相异。分别用一条或两条相同二表边表示即可，边界取色关系完全保留。总长度至多 $18+2\cdot12=42$。
5. 保留首色与当前末色的可达对。追加一条表为 $S$ 的边时，从 $(a,b)$ 转到所有 $(a,q)$，其中 $q\in S\setminus\{b\}$。路径末端接受所有可达对，圈还要检查首末不同。各分量均非空才算成功。若需计数，另把每个省略的全同二表偶圈计为两种。

这个界说明下一次检查可以同时处理长间隔和任意多外色名。它没有证明每种抽象排列都能由真实图实现，也没有证明六个放宽目标总有一个成功。附录代码在八点图上直接传递完整余圈与路径，没有把 42 当作待枚举的图阶上限。

## 6　同一失效现象可以出现在任意大的图上

**构造与证明，项目推导。** 取一条列表恰为 $P$ 的内边，例如 12，删去它。另取一个不相交的 $K_{3,3}$，删去一条边，把其两个缺口分别接到原边的两个端点。新内部边和两条接臂全用 $P$。每次增加六个点，保持三正则、连通、简单及 $B_X(P)=9$。

在任何合法列表解里，新块的六个点各恰好看到 $P$ 的三色。按某色在六点的出现次数计，内部边贡献两次，接臂贡献一次，因此两臂必同色。收缩后得到原解。反向给定原边颜色，取 $K_{3,3}$ 的普通分解并统一换名，让删去的边用该色，即可扩张。根端点用色集在两个方向都保持。

同一奇偶论证对任意普通分解成立，故每个新分解都投影到原图的唯一无序分解。对两行匹配的并，经过接臂的部分将原来的一条边换成同一匹配开头和结尾的奇长交替路，其他新圈都没有缺色标记。根路径上缺 3 的顺序与位置奇偶不变。四种直接冲突仍在原有缺色边之间。六种固定中，若原边在固定行，两臂都按该行取色，若不在，收缩后原边也无需固定。因此任何新图上的固定逃逸都将投影成原图上的固定逃逸，矛盾。可在全同表边上重复操作，得到 $8+6t$ 点的实例族。

**与有符号法的界线。** 八点核心的无序分解唯一，普通分解符号和为 $\pm1$，已有有符号判据能处理它。若分别在 12、02 上各放一个上述块，交换某块中同侧的两个非接臂顶点，会在对侧三个顶点各交换两条边。取两被交换点相对应的局部顺序，局部置换符号乘积因而变号。对任一内边 $j$，可选一个不含它的块作此交换，保持根和 $j$ 的匹配关系，故总符号和及根与 $j$ 同匹配的符号和都为零。这些图仍可用全同表块收缩。本构造保留了二边割，不能说明消去可约块后仍会有同样的障碍。

## 7　检索、搜索范围和复核

**检索日期为 2026-12-22。** 查了 list edge coloring / colouring conjecture、list chromatic index、edge choosability、cubic graph、2-edge-cut、Tait switching、multipoles、precoloring / precolouring extension、匹配分解、约束投影和布尔关系。可访问范围内未见一般离线 LECC 或本题九项规则的现成解答。以下区分正式论文、预印本与登记。

- [Goedgebeur–Östergård，Discrete Mathematics](https://doi.org/10.1016/j.disc.2022.112963) 的[作者稿](https://arxiv.org/abs/2105.01363)讨论普通三边染色交换类。本文从给定图直接查全部普通分解，不假定全部染色交换连通。[Fiol–Vilaltella，EJC](https://doi.org/10.37236/3629) 的[多极点作者稿](https://arxiv.org/abs/1308.0480)提供端口状态和奇偶性思路，第 6 节只在新块内全同三表时使用它。
- [Cranston–Mahmoud，Combinatorica](https://doi.org/10.1007/s00493-023-00063-2) 的[列表交换定理](https://arxiv.org/abs/2112.07439)不能直接覆盖四正则线图的三列表。[Harrelson–McDonald–Puleo 的预染扩张](https://arxiv.org/abs/1709.04027)要求简单平面图和至少 $\Delta+t$ 的表长，$t>0$。本题无这份余量。
- [Jafari v2](https://arxiv.org/abs/2608.22895v2) 在特定完全图及删匹配族上主张在线加强。[Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 与[固定提交中的实际 Lean 证明](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)给出的 $G_8$ 普通和离线列表边色数为 3，在线为 4。本轮查阅了源码，未重编译。本报告的八点图是另一个图。
- 检索还涉及 Crossref、[Charles University 学位库](https://hdl.handle.net/20.500.11956/213325)、GitHub 和 Palomar 数据端点。部分 API 限流、Google Scholar 验证、Semantic Scholar 部分记录不可用。会议与被引工作覆盖有限。未作首创性主张。

**检索与计算的边界。** 这里的“额外一格”来自原计数下界。$N_0$ 全允许 $x$ 或 $y$ 可直接用该色并令余圈避开它。$M_i$ 全允许 $c\ne x$ 可染该匹配并令余路首边避 $x$。$M_i$ 全允许 $x$ 则使用项目的交替路径规则。反例只检验规则的适用条件，无需以这些下界的普遍正确性来排除其他图。

| 步骤 | 范围及结果 |
|---|---|
| 不限阶的局部抽象 | 在每对 $M_0,M_i$ 的全部缺 3 项均在该根路径上的子情形，枚举九个额外格及两个缺色顺序。只有 $(0,3)$ 额外一次、两行顺序分别为 010 和 020 能挡住双向规则。数字在此表示匹配号。未排除有缺 3 项在独立圈的模式。 |
| 真实图生成 | 取 $M_0\cup M_1$ 为固定的八圈，按确定顺序生成 $M_2$。试到第 20 个配对时得到第一个三对并均为八圈、普通分解唯一的图。 |
| 列表生成 | 限定九条不同缺色边和同一外色 4。只访问通过根路径条件的前 42 个放置，28 个挡住四种直接修补，这 28 个也都挡住六种“每张余表至少两色”测试。 |
| 精确补完 | 这 28 个中恰挡住 3、4、5、6 种固定逃逸的数量分别为 12、10、5、1。遇到第一个挡住六种的实例即停。没有声称八点最小，也没有枚举所有八点图。 |
| 不限匹配 | 对选定实例枚举 $3^{11}=177147$ 个赋值，120 个合法解，70 个逃逸。按“0 避 3、1 避 3、两端避 1”的布尔顺序，000、001、010、011、100、101、110、111 的计数为 50、6、24、2、26、2、10、0。 |
| 交叉核验 | Z3 枚举普通着色得到 6 个带色名解，NetworkX 确认三对都是哈密顿圈。PySAT 用逐边唯一选色及相邻异色子句枚举，解集与标准库逐项一致。均为本地不同编码的核对。 |
| 第三色判据 | 四色域圈长 2、4、6 和五色域圈长 2、4，筛出至少两条边缺 2 的 7,241 组输入。逐组比较端点判据和首尾精确传播，均一致。任意规模由第 4 节证明给出。 |

本轮没有重新运行 D1 八点、十点或 A1 七点批处理。没有出现真实坏实例，因此不需要构造不可染的二边形封口。一般 P0 第一类、第二类、P1 的更大情形、B 分支及一般 LECC 仍各有缺口。

## 8　复现命令与实测输出

将第 9 节代码原样保存为 `p0_b9.py`。默认用 Python 标准库即可重建实例、核对规则并完整枚举。可选的 `--solvers` 模式还执行三种工具核对。不要用 `-O` 禁用断言。实测 Windows、CPython 3.11.1，单进程。耗时随环境变化。

~~~powershell
python p0_b9.py
python -m pip install "networkx==3.6.1" "z3-solver==5.5.0.0" "python-sat==1.9.dev27"
python p0_b9.py --solvers
~~~

完整核对输出如下。

~~~text
extra cells: 9, surviving words: [(0, 3, (0, 1, 0), (0, 2, 0))]
prefix: {'M2': 20, 'Hamilton': 1, 'unique': 1, 'placements': 42, 'direct_blocked': 28, 'threshold_blocked': 28} blocked histogram: {3: 12, 4: 10, 5: 5, 6: 1}
E: ((0, 1), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6), (7, 0), (0, 2), (1, 4), (3, 6), (5, 7))
lists: 124 124 234 123 124 234 134 123 134 124 234
P 1 (7, 3, 6, 2, 5, 1, 4) x holes: [4, 5, 6]
P 2 (8, 1, 10, 3, 11, 2, 9) x holes: [2, 3, 6]
direct collisions: [((3, 1, 2), [4, 5]), ((3, 2, 1), [5, 7]), ((1, 3, 2), [4]), ((1, 2, 3), [6, 7])]
grid, legal, escape: 177147 120 70
escape bits: [((False, False, False), 50), ((False, False, True), 6), ((False, True, False), 24), ((False, True, True), 2), ((True, False, False), 26), ((True, False, True), 2), ((True, True, False), 10)]
(0, 3) exact: (0, 0, 0, 0) flexible choices: 2 / 9
(0, 1) exact: (1, 0, 0, 0) flexible choices: 2 / 3
(1, 1) exact: (0, 0, 0, 0) flexible choices: 1 / 3
(1, 2) exact: (0, 0, 0, 0) flexible choices: 1 / 3
(2, 1) exact: (1, 0, 0, 0) flexible choices: 2 / 3
(2, 2) exact: (0, 0, 0, 0) flexible choices: 1 / 3
witness: (1, 1, 2, 3, 2, 3, 3, 2, 4, 4, 4) alternate z=4, (0,1) escapes: 3
N0=2: 8 escapes: [(2, 2, 2, 1, 1, 3, 1, 3, 4, 4, 4), (2, 2, 2, 3, 4, 4, 4, 1, 1, 1, 3)]
cycle tests (palette, total, escape): 4 1977 1841
cycle tests (palette, total, escape): 5 5264 5216
versions: 3.6.1 5.5.0.0 1.9.dev27
Z3 labelled / unordered: 6 1 three Hamilton cycles
PySAT: identical model sets, 120 fixed completions: [0, 1, 0, 0, 1, 0]
OK, seconds: 1.394
~~~

## 9　可运行的完整源码

~~~python
"""P0 B=9: find a counterexample to a fixed set of repair rules, then audit it.
Python 3.11.  Default search/audit uses only the standard library.
Add --solvers for independent NetworkX, Z3 and PySAT checks.
"""
from collections import Counter
from itertools import combinations, permutations, product
from time import perf_counter
import sys

P = {1, 2, 3}
X, Y, Z = 3, 1, 2
TESTS = ((0, X), (0, Y), (1, Y), (1, Z), (2, Y), (2, Z))
DIRECT = tuple(p for p in permutations((X, Y, Z)) if p[0] != Z)
N = ((1, 2, 3), (4, 5, 6, 7), (8, 9, 10, 11))
V = range(8)
I = range(1, 12)


def abstract():
    # Restricted template: all x holes in rows 0 and i are on root path i.
    # Word 0 = a missing x in row 0, word i = one in row i.
    cases = []
    for row, col in product(range(3), (X, Y, Z)):
        count = [1 + int(col == X and j == row) for j in range(3)]
        def words(i):
            W = {w for w in permutations([0]*count[0] + [i]*count[i])}
            return sorted(w for w in W if (0, i) in combinations(w, 2)
                          and (i, 0) in combinations(w, 2))
        for w1, w2 in product(words(1), words(2)):
            cases.append((row, col, w1, w2))
    print("extra cells: 9, surviving words:", cases)
    assert cases == [(0, X, (0, 1, 0), (0, 2, 0))]


def matchings(vs):
    if not vs:
        yield ()
        return
    a, *tail = vs
    for j, b in enumerate(tail):
        for rest in matchings(tail[:j] + tail[j+1:]):
            yield ((a, b),) + rest


def walk(E, ids, end):
    """Start at 0, end at 1 for a path or at 0 for a cycle."""
    left, v, seq = set(ids), 0, []
    while True:
        j = min(j for j in left if v in E[j])
        seq.append(j)
        left.remove(j)
        v = sum(E[j]) - v
        if v == end:
            return tuple(seq)


def ordinary(E):
    """Count ordinary proper 3-edge colourings fixing edge 0 to 0 and 4 to 1."""
    used = [set() for _ in V]
    def visit(j):
        if j == 12:
            return 1
        a, b = E[j]
        total = 0
        for q in ((0,) if j == 0 else (1,) if j == 4 else range(3)):
            if q not in used[a] | used[b]:
                used[a].add(q)
                used[b].add(q)
                total += visit(j + 1)
                used[a].remove(q)
                used[b].remove(q)
        return total
    return visit(0)


def fixed(L, t, outside=4):
    i, c = t
    return {j: c if c in L[j] else outside for j in N[i]}


def residual(E, L, F, bans):
    unavailable = [set() for _ in V]
    for v, c in bans:
        unavailable[v].add(c)
    for j, c in F.items():
        for v in E[j]:
            if c in unavailable[v]:
                return None
            unavailable[v].add(c)
    return {j: L[j] - unavailable[a] - unavailable[b]
            for j, (a, b) in enumerate(E) if j and j not in F}


def transfer(R, path, cycle):
    """Count exact completions, including the last-first inequality on cycles."""
    if R is None:
        return 0
    A = Counter((c, c) for c in R[path[0]])
    for j in path[1:]:
        B = Counter()
        for (a, b), mult in A.items():
            for c in R[j] - {b}:
                B[a, c] += mult
        A = B
    return sum(num for (a, b), num in A.items() if not cycle or a != b)


def counts(E, L, paths, i, F):
    # Each complement in the selected graph is one cycle or one path.
    bans = ((), ((0, X),), ((1, X),), ((0, Y), (1, Y)))
    return tuple(transfer(residual(E, L, F, B), paths[i], i == 0) for B in bans)


def check_spare_colour():
    # Standalone cycles, edge 0 and the last edge meet at the tested vertex.
    # Only a finite stress test. The arbitrary-size argument is in the report.
    for size, lengths in ((4, (2, 4, 6)), (5, (2, 4))):
        triples = [set(t) for t in combinations(range(1, size+1), 3)]
        total, positive = 0, 0
        for n in lengths:
            for L in product(triples, repeat=n):
                if sum(Z not in Q for Q in L) < 2:
                    continue
                R = [Q - {Z} for Q in L]
                R[0] -= {X}
                R[-1] -= {X}
                local = len(R[0] | R[-1]) >= 2
                assert local == bool(transfer(R, range(n), True))
                total += 1
                positive += local
        print("cycle tests (palette, total, escape):", size, total, positive)


def collisions(E, L, p):
    bad = [j for j in I if p[j//4] not in L[j]]
    return [v for v in V if sum(v in E[j] for j in bad) >= 2]


def search():
    stats = Counter()
    hist = Counter()
    for M2 in matchings(list(V)):
        stats["M2"] += 1
        E = ((0, 1), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6), (7, 0)) + M2
        paths = tuple(walk(E, set(I) - set(N[i]), int(i != 0)) for i in range(3))
        if tuple(map(len, paths)) != (8, 7, 7):
            continue
        stats["Hamilton"] += 1
        if ordinary(E) != 1:
            continue
        stats["unique"] += 1
        for pair in combinations(N[0], 2):
            b, = set(N[0]) - set(pair)
            def row(i):
                p = paths[3-i]  # root path in M0 union Mi
                lo, hi = sorted(map(p.index, pair))
                for d, e, f in permutations(N[i], 3):
                    if lo < p.index(d) < hi:
                        yield d, e, f
            for A, B in product(row(1), row(2)):
                stats["placements"] += 1
                miss = [4]*12
                for j, c in zip(pair + (b,) + A + B, (X, X, Y, X, Y, Z, X, Y, Z)):
                    miss[j] = c
                L = [set()] + [P | {4} for _ in I]
                for j in I:
                    L[j].remove(miss[j])
                if not all(collisions(E, L, p) for p in DIRECT):
                    continue
                stats["direct_blocked"] += 1
                def simple(i, c):
                    virtual = ((0, c), (1, c)) if i == 0 else ()
                    R = residual(E, L, fixed(L, (i, c)), virtual)
                    return min(map(len, R.values())) >= 2
                if any(simple(*t) for t in TESTS):
                    continue
                stats["threshold_blocked"] += 1
                failures = sum(not any(counts(E, L, paths, t[0], fixed(L, t))[1:])
                               for t in TESTS)
                hist[failures] += 1
                if failures == 6:
                    print("prefix:", dict(stats), "blocked histogram:", dict(sorted(hist.items())))
                    return E, L, paths
    raise AssertionError("no witness")


def audit(E, L, paths):
    print("E:", E)
    print("lists:", *(''.join(map(str, sorted(L[j]))) for j in I))
    assert len(set(tuple(sorted(e)) for e in E)) == 12
    assert all(a != b for a, b in E) and all(sum(v in e for e in E) == 3 for v in V)
    assert sum(len(L[j]-P) for j in I) == 9
    assert all(len(L[j]) == 3 for j in I)
    for i in (1, 2):
        p = paths[3-i]
        holes = [k for k, j in enumerate(p, 1) if X not in L[j]]
        print("P", i, p, "x holes:", holes)
        assert [k % 2 for k in holes] == [0, 1, 0]
    print("direct collisions:", [(p, collisions(E, L, p)) for p in DIRECT])
    at = [[j for j in I if v in E[j]] for v in V]
    # Independent check: no path reductions, no virtual colours, no SAT.
    sols = {}
    for g in product(*(sorted(L[j]) for j in I)):
        if all(len({g[j-1] for j in A}) == len(A) for A in at):
            u, v = ({g[j-1] for j in A} for A in at[:2])
            sols[g] = (X not in u, X not in v, Y not in (u | v))
    esc = {g for g in sols if any(sols[g])}
    print("grid, legal, escape:", 3**11, len(sols), len(esc))
    print("escape bits:", sorted(Counter(sols.values()).items()))
    assert (len(sols), len(esc)) == (120, 70)
    def select(F):
        return {g for g in sols if all(g[j-1] == c for j, c in F.items())}
    for t in TESTS:
        i, c = t
        F = fixed(L, t)
        A = select(F)
        cnt = counts(E, L, paths, i, F)
        assert cnt == (len(A), 0, 0, 0) and not A & esc
        # Modified rule: keep all allowed c edges, let defects use their whole lists.
        J = [j for j in N[i] if c not in L[j]]
        flex = 0
        for values in product(*(sorted(L[j]) for j in J)):
            D = F | dict(zip(J, values))
            can = any(counts(E, L, paths, i, D)[1:])
            assert can == bool(select(D) & esc)
            flex += can
        print(t, "exact:", cnt, "flexible choices:", flex, "/", 3**len(J))
    witness = tuple(map(int, "11232332444"))
    assert witness in esc and sols[witness][2]
    assert all(witness[j-1] == 1 for j in (1, 2)) and witness[2] == 2
    print("witness:", witness, "alternate z=4, (0,1) escapes:",
          len(select(fixed(L, (0, 1), outside=2)) & esc))
    all_z = fixed(L, (0, Z))
    assert all(q == Z for q in all_z.values())
    zsol = select(all_z)
    assert counts(E, L, paths, 0, all_z) == (8, 1, 1, 0)
    print("N0=2:", len(zsol), "escapes:", sorted(zsol & esc))
    return sols


def solvers(E, L, sols):
    from importlib.metadata import version
    import networkx as nx
    import z3
    from pysat.solvers import Solver
    print("versions:", *(version(p) for p in ("networkx", "z3-solver", "python-sat")))
    H = nx.Graph(E)
    assert nx.is_connected(H) and H.number_of_edges() == 12
    assert nx.is_regular(H) and H.degree[0] == 3
    s = z3.Solver()
    a = z3.IntVector("row", 12)
    for h in a:
        s.add(0 <= h, h < 3)
    for v in V:
        s.add(z3.Distinct([a[j] for j, e in enumerate(E) if v in e]))
    factors = set()
    while True:
        result = s.check()
        if result == z3.unsat:
            break
        assert result == z3.sat
        m = s.model()
        rows = tuple(m[h].as_long() for h in a)
        factors.add(rows)
        s.add(z3.Or([h != v for h, v in zip(a, rows)]))
    assert factors == {tuple(p[j//4] for j in range(12)) for p in permutations(range(3))}
    for k, h in combinations(range(3), 2):
        G = nx.Graph([e for j, e in enumerate(E) if j//4 in (k, h)])
        assert nx.is_connected(G) and all(G.degree[v] == 2 for v in V)
    print("Z3 labelled / unordered:", len(factors), len(factors)//6, "three Hamilton cycles")
    # Exactly one allowed colour per edge. Forbid equal colours on incident edges.
    def atom(j, c):
        return 4*(j-1) + c
    with Solver(name="g3") as s:
        for j in I:
            s.add_clause([atom(j, c) for c in sorted(L[j])])
            for c in (P | {4}) - L[j]:
                s.add_clause([-atom(j, c)])
            for c, d in combinations(sorted(L[j]), 2):
                s.add_clause([-atom(j, c), -atom(j, d)])
        for j, k in combinations(I, 2):
            if set(E[j]) & set(E[k]):
                for c in L[j] & L[k]:
                    s.add_clause([-atom(j, c), -atom(k, c)])
        models = set()
        while s.solve():
            M = set(s.get_model())
            g = tuple(next(c for c in L[j] if atom(j, c) in M) for j in I)
            models.add(g)
            s.add_clause([-atom(j, g[j-1]) for j in I])
    assert models == set(sols)
    n = []
    for t in TESTS:
        S = [g for g in models if all(g[j-1] == c for j, c in fixed(L, t).items())]
        assert all(3 in {g[6], g[7]} and 3 in {g[3], g[8]} and
                   1 in {g[6], g[7], g[3], g[8]} for g in S)
        n.append(len(S))
    print("PySAT: identical model sets,", len(models), "fixed completions:", n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    start = perf_counter()
    abstract()
    edges, lists, paths = search()
    solutions = audit(edges, lists, paths)
    check_spare_colour()
    if "--solvers" in sys.argv:
        solvers(edges, lists, solutions)
    print("OK, seconds:", round(perf_counter()-start, 3))
~~~
