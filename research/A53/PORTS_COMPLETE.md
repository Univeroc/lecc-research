# 列表边染色猜想 A 分支｜同表区域归约与真实交换障碍

2026-12-22　内部研究汇编。第一篇第七节给出对 P0 和三正则 Class-1 最小反例的直接推论。后附外围配对、单轮障碍、文献核对、两份可独立转交的题目和本机计算材料。未解决一般 LECC，未取得真正的猜想反例。

正文不依赖外部文件即可阅读。相对链接供项目和复现包使用。源码及数据在末尾按文件名附上。复现包中进入 A53，运行 python ports_replay.py 即可用 Python 3.11 标准库做主要核验。选项 --generate 会重建两份列表，使用 python-sat 和 SciPy，选项 --examples 会另查三种交换实例及三组配对程序，使用 python-sat。可同时使用两选项。复现包的 p0_b9_marked.out 只供可选的十项、十一项抽样使用。



---

# P0 同表区域的替换与连续路径交换

2026-12-22 · A 分支。目标是保留外部指定的普通三边染色，同时使替换后每种合法列表解都能还原。这里的端口数统计截面的边数，与偏离表项数 $B$ 不同。

在线屏障　先读完全部静态列表，确认区域内边同表，才做替换。割边使用表外色时需对照完整列表还原，不能提供在线策略。  
核定向屏障　仅对普通三色分解使用路径交换，不需要线图有核完美定向。  
DP 屏障　每一对连接的半边必须取同一全局颜色，任意扭转的对应会使下述状态关系失效。

## 查新与方法

本轮检索了 arXiv 的 list edge coloring conjecture 与 list edge colouring conjecture 精确词组，分别命中 6 与 2 条。另查 cubic、edge-Kempe、multipoles、reducibility、snarks 与 6-decomposition，GitHub 仓库检索及 Crossref 题名。可访问资料中未见直接解决一般离线猜想的结果。部分索引查询超时，检索不构成首创性判断。

- [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 与[固定提交源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)中八点图的列表边色数为 3、在线指标为 4。本轮查阅源码，没有重编。
- [Fiol 与 Vilaltella](https://arxiv.org/abs/1308.0480) 第 3 至 5 节研究普通三边染色的多极点。沿用其半边、独立边和按换名合并状态的约定。普通可约性的定义只要求关系包含，若删掉原图唯一能与外部对接的普通状态，替换可能使母图失去 Class-1 性质。
- [Goedgebeur 与 Östergård](https://arxiv.org/abs/2105.01363) 定理 5 给出多个交换类的例子。[Steinberger](https://arxiv.org/abs/0905.0043) 的最大一致子集方法、[射影平面预印本](https://arxiv.org/abs/2405.16586) 定义 3.9 以及 [apex 预印本](https://arxiv.org/abs/2608.22870) 定义 3.5 提供了迭代筛选思路。一般情形不施加平面顺序，不借用那些图类的可染结论。

详细核对见 [PORTS_SOURCES.md](PORTS_SOURCES.md)。计数使用 [Dvořák 与 Lidický](https://arxiv.org/abs/1907.04066) 已有的延拓计数锥思想，参照[作者程序](https://lidicky.name/pub/4cone/)。不主张方法或结果首创。文献核对中提及的内边和割边全同表是直接还原的情形。下文把某些割边异表的情形纳入。

## 一、结果与归纳权限

**项目内部证明稿，有限分类由程序辅助，待独立审查。** 设 $H$ 是有限连通三正则、无自环、可普通三边染色的多重图。允许平行边。删去根 $r=uv$ 得 $X$，每边静态列表恰三色。固定 $x\ne y$。在某个正常列表解中，$u$ 或 $v$ 未使用 $x$，或者两端都未使用 $y$，称为逃逸。P0 第一类障碍是没有逃逸。内边根本不可染的情形也包括在内。

取非空顶点集 $U$ 避开 $u,v$。保留编号的 $m$ 条割边在 $U$ 一侧的半边，得到区域 $M$。其内部边都给同一张三列表 $Q$。使用以下任一边界条件。

1. 每条割边的列表都是 $Q$。允许区域内同一顶点接多个端口。
2. 割边的列表任意，但同一内部顶点上的不同割边不能同时使用同一个 $Q$ 外色。一个便于直接验证的充分条件是它们在 $Q$ 外的列表不交。特别地，若区域内 $m$ 个接点互异，完全不用限制割边表。区域外的接点可以重复。

第二条作为先验条件时，可直接采用逐点的表外部分两两不交。更一般地，只要每个待提升解都满足这一条件即可。下文只用这个局部条件，不借用替换前的相邻性去约束替换后的解。

**结论。** 给定 $H$ 任意一份普通三边分解，以下情况存在一个可以保住这份外部普通分解的替换件。对每个替换后的列表解，均能还原一个原解，区域外的边和每条割边的颜色原样保留。表中点数是不超过的上界。状态与 $F$ 的定义见第二节。

| 端口数和条件 | 外部连通，或另有足够的分量归纳假设 | 无论外部如何，保证替换后整图连通 |
|---|---:|---:|
| 2 | 2 | 2 |
| 3 | 1 | 1 |
| 4 | 4 | 8 |
| 5 | 5 | 9 |
| 6，原区域至多 8 个状态 | 6 | 16 |
| 6，区域有圆盘嵌入且六端口在边界，至多 12 个状态 | 6 | 16 |

这里数组不追求最优。第一列数值也可以在一般外部使用，所得图可能断开。第二列不需要分量归纳假设。若割边全表 $Q$ 且允许直接把两个端口拼成一条边，第一列的 2、4 端口上界分别可降到 0、2，所拼的两条原割边恢复时都取新边的颜色。

**用于 P0 时还有更强的判据。** 若原区域能实现的普通状态中存在外部可以逃逸的状态，便可直接逃逸。否则整套状态均在外部挡住的集合 $F$ 之中。于是表中末两行的状态数都可换成 $|F|$ 或 $F$ 的最大一致子集的大小。一般六端口可把界从 8 改成 9，唯一例外须检查第五节的九词集合。圆盘情形还有第六节给出的 13 词例外。

**归纳。** 只有当 $|U|$ 严格大于相应上界时才由此得到降阶。若取所有第一类障碍中点数最少的连通实例，使用连通列，替换后的有根图更小，故可逃逸，提升矛盾。也可对固定 $x,y$、固定 $P=\{x,y,z\}$、给定 $B_X(P)=\sum_e|L(e)\setminus P|$ 上界的类取最小障碍，此时须保证替换不增加该量。$Q=P$ 且割边逐条保留时它不变。若图断开，含根分量需有逃逸，其余分量各需列表可染。后者可由严格更小图的 LECC 归纳假设提供，单独的有根逃逸假设不足以直接让任意删边按指定列表补回。对普通 LECC 最小反例，可直接对所有更小分量用 IH。若区域外连通，下文每个替换分量均接触外部，不会断开。

所以此处给出**不限制 $B$ 的局部排除条件**。没有证明高 $B$ 反例必然有这种区域，原来 $B\ge10$ 的必要下界没有变。

## 二、为什么指定状态可以保住，割边异表又怎样处理

对端口编号。普通状态是把所有内部边和半边用三个全局颜色正常着色后，取端口颜色元组，再模去整体色名置换。按从左到右首次出现顺序命名 0、1、2。各色出现次数与 $m$ 同奇偶，因为每个内部点在每种颜色上出现一次，每条内边贡献两次，且 $3|U|\equiv m\pmod2$。无内部点的独立边在两端同色。记所有状态为 $S(M)$，普通分解给出指定状态 $s$。

考虑满足 $s\in S(N)\subseteq S(M)$ 的替换件 $N$。先确保每个端口都落在实际的三价点上，可用一个二边形代替一条独立边。二边形两个点间有两条平行内边，每点一个端口。它恰要求两个端口同色。把 $N$ 的内边给表 $Q$，割边按原编号重接且保留原表。整体换名能使指定状态完全对上普通分解，故新图仍是 Class-1。新旧点互异，无自环。若用前述直接拼边的简化，两外端点必不同，否则原普通分解在同一点的两条边将同色。

现在给定任意新解。每个新点的内部边已经取了 $Q$ 中互异的颜色。该点割边若取 $Q$ 内色，就保持。其余割边临时用该点尚缺的 $Q$ 内色任意一一补齐。缺色数恰好够，得到 $N$ 的一个普通状态，故可在 $M$ 中按同样的带名元组延拓。最后把每条临时改动的割边恢复为实际的 $Q$ 外色。它不会与内部边或未改动的割边冲突。若两条改动的割边在原区域内共端，第一节的条件保证它们实际颜色不同。外侧始终保留实际色，根两端已用色集原样不变。整个过程没有要求新图的列表解使用指定的普通状态。

用此方式还可直接定义**外部挡住的集合** $F$。对每个普通状态，枚举其整体带名代表 $w\in Q^m$。只给区域外边和割边实际着色，满足列表、外端正常、逃逸，且每条割边的实际色或者等于相应 $w_i$，或者在 $Q$ 外。不存在这样的代表及外部解才把该状态放进 $F$。在第一节条件下，存在逃逸当且仅当 $S(M)\not\subseteq F$，两个方向分别用上面的临时补齐与恢复。在有重合端口且表外色可能相同时，可对原图外部检验另加同点实际色互异，但不能无条件将其转为保持每个新解的替换。

**保持连通。** 需要合并两个替换分量时，各选一条边，在各边切口之间插入下列四端口。它的两个端口对分别要求同色，两个对的色可以独立选择。可切内部边、半边或独立边。切半边时保留原端口编号，接向原区域内点的一侧成为普通内边。切独立边时其两个端口直接移至新构件。每次合并净加八点，不改变普通状态集。构件可取 Petersen 图删去两个相邻点后所得的图。在下列编号下，端口顺序为 $(0,3,5,6)$。

~~~text
01 12 23 46 57 74 04 15 26 37
~~~

对四个正规词 0000、0011、0101、0110，固定色名延拓数依次为 2、2、0、0，可对十条边回溯核对。两个连通分量的合并使用同一个构件，所有旧断头都接在它上面，故合并后连通。若独立边本身构成一个分量，与别的分量合并后也有真实端点。四端口最坏是两条独立边，五端口为独立边加三叉星，六端口本稿用到的至多三分量，三分量时是三条独立边。两分量的六端口小替换件有两点，故十点足够，三分量取十六点。一个分量的二端口使用二边形。


## 三、从当前真实着色出发的多轮检验

一个非空普通状态集必须满足下列一致性。对其中每个词、每一对颜色，涉及这两色的半边有一个完美配对。任意选择其中若干对，将选中位置同时互换这两色，再正规化，所得词仍在集合中。

理由是取当前任意真实延拓。作用的两色在每个内部点各出现一次，因此给出一批圈以及不交的端口间路径。翻转任意完整路径子集仍为正常三边染色。新状态可再次应用同一推理。一般图不加无交叉要求。这个论证只在同表内部生效，外部每次都可重算，未在异表边上做不合法的颜色交换。

在 $F$ 中反复删去违反一致性的词，直至不再变化。所得集合是最大一致子集，因为任何一致子集在每次删除时均保留。若 $s$ 不在其中，便有有限步逃逸策略。把原来在 $F$ 外的词标为第 0 层，把第 $j$ 次同时删除的词标为第 $j$ 层。当前真实词若在第 $j$ 层，选择见证删除的颜色对，从真实配对可找出一组路径，翻后进入更早一层。层数严格下降，到第 0 层即按第二节接外部。最多 $|F|$ 步。没有假定所有普通染色属于同一交换类。

**四、五端口。** 在 $S(M)$ 中取包含给定 $s$ 的、按包含极小的一致集。这里的极小只相对固定 $s$。先对每个 $s$ 求完，再遗忘指定词并按端口置换合并相同形状。计算见 [ports_closure.py](ports_closure.py) 与 [ports_audit.py](ports_audit.py)。

| $m$ | 正规词数 | 极小集的状态数，按形状逐项列出 | 实现物 |
|---:|---:|---|---|
| 2 | 1 | 1 | 独立边 |
| 3 | 1 | 1 | 三叉星 |
| 4 | 4 | 2、2 | 两条独立边，或两个相邻三价点 |
| 5 | 10 | 3、4、5 | 独立边加三叉星、三点路径、五圈 |

每个图在度不足三的地方补足半边。对四端口，合法词是全同及三种二二划分。任一单词集缺少翻转邻居。全同和一个划分由两条独立边实现，两个划分由两点树实现。对五端口，10 词的全部子集仅 1024 个。检验程序从指定词出发，遇到未满足的颜色对就分支添加某个配对的全部翻转结果，任何一致超集必含至少一条分支，最后只保留极小集。另逐图逐词枚举真实延拓，比较经端口置换后的集合。两边相等。所以无论 $s$ 是哪个原状态，均可选出含它的整套小构件状态，定理前四行成立。

## 四、六端口的一般分类与计数排除

### 4.1　不用 SAT 的枚举

31 个词有以下三种。

- $A$ 是全同。
- $B_e$ 是 4+2，少数色的两位置为 $e$，视为 $K_6$ 的边。
- $C_D$ 是 2+2+2，$D$ 是六位置的完美匹配。

记候选集合为 $(a,B,C)$，$a$ 表示是否有 $A$，后两项分别为边集和匹配族。一致性恰等于以下三条。

1. 有 $A$ 时，$B$ 含一个完整匹配。
2. 每个 $e\in B$ 被 $C$ 中某匹配覆盖。另外，它或者属于 $B$ 的一个四圈，或者在 $a=1$ 时属于 $B$ 中的完整匹配。
3. $C$ 中只被覆盖一次的每条边都在 $B$ 中。

证明时枚举活动半边。全同词有六个活动位置时，翻转三对得到全同和匹配的三条少数对。对 $B_e$，交换两个已出现的色时，若少数对内部配对，回到刚才的情形。若两少数位置各配一个多数位置，任取交换后少数对恰为这两对各取一端的四种组合，构成四圈，每个包含 $e$ 的四圈都可如此实现。将四个多数位置与未出现色交换，需要一个含 $e$ 的 $C_D$。对 $C_D$ 固定第三色的位置 $e$，另四位置配对后翻转得到 $B_e$ 或另一个包含 $e$ 的匹配词，反之每个这样的邻居都可由配对产生。只有零或两个活动位置时不会增加要求。证毕。

据此枚举 $B$ 的 156 个无标号代表、两个 $a$ 和全部 $2^{15}$ 个带标号匹配族。部分去重后留下 244,919 份，含空集，仍有重复。对每一份，逐个尝试删掉一个词再取最大一致子集。若有词 $s$ 在所有试删中都消失，此集合就是相对 $s$ 极小的。因为任何包含 $s$ 的真一致子集都会在删某个不属于它的词时存活。留下 1,164 份，按全端口置换再合并为 **483** 种形状。程序 [ports_min.py](ports_min.py) 用实际路径配对的逻辑编码和 SAT 生成清单，[ports_audit.py](ports_audit.py) 用上面的边与匹配枚举得到同一清单。两者共用状态编号和置换，未作外部独立复核。

### 4.2　用延拓次数识别虚假支撑

记 $x_i$ 为固定带色名元组的内部着色总数。全局换名是双射，因此每个正规词只用一个变量。不能把同一个正规词的所有带色名元组的次数相加使用。对六个活动位置，固定颜色对后，按双色路径配对及每对端点同色或异色分组。每组翻转的八个带名词模两色交换给四个正规词，每词的固定代表次数相同。故 $A,B$ 部分的向量是前述全同加匹配或四圈的四元指示向量的非负组合。对 $C$ 部分另设各自非负次数。

固定第三色的两个位置 $e$ 时，其余四个位置有四种状态，即 $B_e$ 与三个含 $e$ 的 $C_D$，记作 $I_e$。任一轨道模换名后只含两个词，两个延拓数贡献相同。因此
$$
2x_i\le\sum_{j\in I_e} x_j\qquad(i\in I_e).
$$
这是一条通用于任意实际图的限制，不需要平面性。状态集外次数为零。对恰好给定的支撑 $R$，只用整列包含于 $R$ 的四元列，要求 $i\in R$ 时 $x_i\ge1$。写成 $Dq\ge b,\ q\ge0$。对 190 项生成非负整数向量 $h$，满足 $h^TD\le0$ 而 $h^Tb>0$，矛盾。数值求解器只用于找证书，验算纯整数。生成与检验见 [ports_count.py](ports_count.py) 和 [ports_cert.json](ports_cert.json)。

**可手核的例子。** 下列 12 词满足一致性，编号用 31 个正规词字典序的从零下标。

~~~text
 1 000011    2 000101    3 000110    4 001001
 7 001111   10 001221   12 010010   14 010111
16 010212   18 011000   19 011011   20 011022
~~~

可用四元列只有 $(1,4,12,18)$、$(3,7,12,19)$、$(2,4,14,19)$。给它们权重 $a,b,c$。从固定第三色位置 $(0,1)$ 和 $(2,5)$ 分别得到 $x_{10}=x_7=b$ 及 $x_{10}=x_4=a+c$。从 $(0,3)$、$(1,2)$ 得 $x_{20}=x_{19}=b+c$ 和 $x_{20}=x_{18}=a$。于是 $b=a+c$ 且 $a=b+c$，迫使 $x_2=c=0$。故不存在以这十二词为完整状态集的图。

**重要限制。** 排除了这个完整支撑，不能从某个更大支撑内直接删除它。若 $F$ 的一致核恰为一个被排除的极小集且 $s$ 是其相应的指定词，真实 $S(M)$ 含 $s$ 就不能完全落在核内，才可推出逃逸。对更大的 $F$，可对全部允许列直接要求 $x_s\ge 1$、其他词非负，再检验不可行性。

### 4.3　清单的含义

| 状态数 | 形状数 | 已排除 | 已给构件 | 其余 |
|---:|---:|---:|---:|---:|
|5|1|0|1|0|
|6|2|0|2|0|
|8|2|0|2|0|
|9|1|0|0|1|
|10|3|0|1|2|
|11|4|0|1|3|
|12|5|1|1|3|
|13|9|0|2|7|
|14|25|5|2|18|
|15|50|20|1|29|
|16|111|50|2|59|
|17|153|68|0|85|
|18|112|46|0|66|
|19|5|0|0|5|
|合计|483|190|15|278|

实现物在 [ports_graphs.json](ports_graphs.json)，每项为点数、内部边表、六端口所接内部点。相同负数成对表示独立边。生成时加入小型非连通构件，另用 nauty geng 搜索 4 至 14 个偶数点、内部边数 $(3n-6)/2$、最大度三、连通简单无三角图。表中只统计交出的真实见证。不能从剩余数目推断其可实现或不可实现。对每项均直接重算完整状态集。190 项是对指定支撑的否证，278 项是本轮尚未归类，不代表还需逐项解决才能推进 P0。


## 五、一般六端口的第一处缺口

若 $|S(M)|\le8$，任何指定状态所在的极小一致子集只能是表中前五种形状之一。依次可取三条独立边、一条独立边加两点树、两个三叉星、内部为四点星的树、内部为四点路径的树。独立边换成二边形后最多六点。它们被重新排列到原有端口编号后，整个关系都包含于 $S(M)$，适用第二节。此论证也适用于 $|S(M)|=9$，除非它恰好是以下九词或某个端口排列。

~~~text
000000 001010 001212 001221 010001 010212 010221 011011 012012
~~~

它的 31 位掩码为 0x20b0e21。每次四或六位置的必需翻转在集合中只有一组可能的正规词轨道。这些轨道相交连通，故每词的延拓数必须相同。取共同正数满足当前计数锥约束。它的 60 种端口重排为同一形状。此处没有构造或不可能证明，也不确定它和文献中的 $E_{13}$ 有何关系。详见[独立任务](P0_PORTS_NINE_RESULT.md)。

## 六、六端口圆盘情形

假设多极点本身可以无交叉画在闭圆盘中，六个自由端点依次在圆周上，其他点和边在圆盘内。区域外不需要平面嵌入。此处不能只凭一张抽象平面图就默认任意端口顺序可行。

按 Dvořák–Lidický 的方法计数。六个活动端口的配对只有五个无交叉匹配。每个匹配有四种同异号选择，异色对数必须为偶。每个选择给一个四元列，加上十五个 $C_D$ 的单位列，合计 35 个非负变量，记 $x=Ly$。当第三色恰在 $e$ 的两位置，其余四位置按圆周顺序记 $t_0,t_1,t_2,t_3$。无交叉配对总把 $t_0,t_2$ 分开。翻转其中一条路径恰好改变这两位置的相等性。故
$$
\sum_{i\in I_e,\ i(t_0)=i(t_2)}x_i
=\sum_{i\in I_e,\ i(t_0)\ne i(t_2)}x_i.
$$
这十五个等式只取为必要条件。

[ports_disk.py](ports_disk.py) 从 35 条坐标射线出发逐个加入齐次等式。设当前生成向量在新行上的值为 $b>0,-d<0$，保留全部零值向量，并对一正一负 $v,w$ 加入 $dv+bw$。非负线性组合若在新行上平衡，可按正负贡献配对分流，所以不丢解。只保留支撑极小的向量即可。理由是对于齐次线性等式和非负约束，若非零解的支撑严格包含另一个解的支撑，则可减去后者的适当正倍数，直到有一个坐标归零。反复下降即可用极小支撑的解生成。相同极小支撑的解成比例，否则同样可相减得更小支撑。中间的正负配对按支撑去重时，若丢掉的是不成比例的同支撑解，这个支撑就不是极小支撑，故也不影响生成。全程用整数并约去公因数。

共得 329 个提升空间的生成方向，投影为 329 个不同支撑。每个真实支撑都是其中若干个的并。固定指定词 $s$，在它出现的生成方向中任选一个即可。若想缩短清单，可丢掉完全由严格更小支撑并成的支撑，留下 208 个，数目与原论文提到的六端口极射线数相同。本项目只需支撑覆盖结论，不以数目相等认定二者逐项对应。

逐一检查全部 329 个支撑。对每个大小至多 12 的支撑及其中任意指定词，至少有一个经过端口排列的小构件完整支撑夹在两者之间。把每条独立边换成两点二边形后最多六点。实际用到的形状除了第五节五种，还有两种连通图，分别为五圈附加一个叶点和六圈。这给出第一节最后一行。对于大小 13 的支撑，仍未覆盖的形状只有 0x20abe27。对全部 208 个保留支撑，用现有十五个图和一个[十二点附加图](ports_extra.json)覆盖后，尚有 22 种形状有某个指定词未被覆盖。此处替换物可非平面，目标母图允许一般多重图。22 只反映目前构件库，未经不可实现性证明。

## 七、对 P0 的直接推论

1. 取任意第一类障碍中点数最少的连通实例。在躲开两个根端点的、内部同表的区域上，若每个端口在区域内接点不同，且外部连通，两端口区域至多两点，三端口至多一点，四端口至多四点，五端口至多五点。**即便割边各自有不同列表，结论仍成立。** 若割边全表 $Q$ 可取消接点不同条件并分别取 0、1、2、5。若外部断开，第一节的保连通上界始终可用。
2. 另有一个不限制区域内割边接点的版本。在 $m\le5,\ |U|>m$ 时，若某点接 $t\ge2$ 条割边，就把它移到外部。点数减一，割边数变为 $m+3-2t$，点数与割边数之差不减。区域不会变空，连通母图的非空真子集没有零边割，三匹配奇偶性排除一边割。最终得到内端点互异的区域，仍可严格降阶。原外部连通时，移出的点均与外部相邻，故仍连通。于是**外部连通时，最小第一类障碍不能有躲开根端点、内边同表、至多五条割边且点比割边多的区域，无须限制任何割边的表**。外部不连通时，若允许对其他分量用严格更小图 IH 并对含根分量使用最小性，同样成立。若起初是六条割边，点数大于六且区域内有重复接点，同样可以先移出这个点，随即降至五条割边以内。因而外部连通时六端口真正需要另查的均有不同的内部接点。
3. 对一个三正则 Class-1 的全图 LECC 最小反例，以上替换可不设根。对任意非空真子集，各严格更小分量都可用 IH。因此第 2 项的排除在此不需外部连通。若应用于两岸拼接中的较小岸 $H$，须分清全图 IH 与 P0 最小性。特别地，若比总图少至少两点，在 $H$ 的一个严格缩小替代图中，可以把根替换为两个点 $p,q$ 和两条平行的 $pq$，再接 $up,vq$。两内表均给 $\{a,b,y\}$，接边表分别给 $\{x,y,a\}$ 和 $\{x,y,b\}$，其中 $a,b$ 是不同新色。普通分解可延续，总图阶数仍严格更小。任一列表解中若有接边取 $x$ 就已逃逸。否则两接边均在 $\{a,b,y\}$ 中，必须同色，故只能同取 $y$。于是删掉两个点后逃逸，且可还原。本论证无需给归纳解指定颜色。
4. 上述结构定理与[三组配对可同时实现](PORTS_ORBITS.md)、[一轮失败而两轮成功](PORTS_FIXED.md)相互补充。单轮配对在允许平行边且根位置自由时可以同时任意指定。把相同技巧跨轮使用需要新约束。已有 $50+2t$ 点简单三连通平面图族，即使先删根且遍历所有普通分解，一轮也无法逃逸，两轮恰好成功。另两例 36、48 点保留根需两轮，先删根只需一轮。十项和十一项的抽样例只证明固定起始分解时逐行对的抽象最坏配对可能挡住单轮，不能把换过外围的图继承原图的所有分解条件。
5. 这里没有证明一般 P0、第二类或任意岸交叠，没有提高九项定理的数值界，没有给出离线 LECC 反例。两轮反例搜索的精确问题另见[任务书](P0_TWO_ROUNDS_RESULT.md)。

## 八、复核说明

在解压后的 A53 目录中用 Python 3.11 保留断言运行下列两项，均只用标准库。第一项通过边和匹配枚举核对 483 个形状、190 份整数证书和 15 个真实支撑。第二项重建圆盘锥并逐词检查替换覆盖，更新派生的向量文件。

~~~text
python ports_audit.py
python ports_disk.py
~~~

可选生成程序为 ports_min.py 和 ports_count.py，分别使用 python-sat 1.9.dev27 和 SciPy 1.17.1。ports_gadgets.py 及 ports_pool.py 接收按点数从小到大排列的 graph6 数据流，后者寻找圆盘覆盖所需的附加图。用 nauty geng -qct -D3 n m:m，其中 n 取 4、6、8、10、12、14，m 取 (3n−6)/2。直接运行这两个生成程序会覆盖相应图数据，重做搜索请使用副本。核对已提供见证不需要运行生成程序。位掩码均为把所有满足奇偶性的正规词按字典序从零编号，编号 $i$ 的位权为 $2^i$。

上面“独立边”的两个端口只在普通三色模型中必定同色。割边列表任意时使用二边形，不能把两条实际割边强制相等。计数方法按固定色名计，不把未知集合的超集连带排除。核对记录为本机结果，尚无外审或形式化验证。

也可用 [ports_replay.py](ports_replay.py) 在临时目录完成上述主核验。选项 --generate 先在副本中用 SAT 和线性规划重新生成清单与排除证书，--examples 另查三个真实交换例、配对构造及十项和十一项示例。附[本机生成及主核验日志](ports_replay.log)。


---

# 普通三匹配上的外围配对实现与缺色计数

2026-12-22　项目内部证明稿。处理有限连通无自环三正则多重图，允许平行边。以下不使用归纳假设。

**查新。** 本轮在 arXiv 检索 “list edge coloring conjecture” 和 “list edge colouring conjecture”，各得到 6 和 2 项。另查 “edge-Kempe” 与 “cubic”、“snarks” 与 “multipoles”。未见所查资料解决一般离线 LECC 或直接给出下述配对命题。核对了 [Goedgebeur–Östergård](https://arxiv.org/abs/2105.01363) 的普通换圈与定理 1、5，及 [Fiol–Vilaltella](https://arxiv.org/abs/1308.0480) 引理 4.1 里的端口换色。普通三边分解可能有多个交换类。后者考察端口颜色状态，这里还指定三组路径配对。[Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 本次直接请求返回 403，读取同轮联网取得的登记原文，并且直接读取了 [Lean 主文件](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)。登记中的八点图在线三色失败，离线三色成立，没有重编源码。这些检索未穷尽文献，不主张首创。

在线检查　先读整套静态列表确定标记子图，才能选择完成方式。  
核定向检查　只用普通分解、二色路径和补色，不预设核完美定向。  
DP 检查　行号、缺色统计和末端相同色名均在全图一致，不能直接用于任意对应。

## 1　三个行对的任意外围配对可同时实现

记行集合为 $I=\{0,1,2\}$，行号代表普通三边染色。已知图 $S$ 可以是未补全的部分，已给合法行号。每个点的每个缺行都是一个独立的槽，槽 $s$ 的行号记为 $i(s)$。令 $Q$ 为槽集，$Q_{ij}$ 为行号是 $i$ 或 $j$ 的所有槽。每个 $Q_{ij}$ 的大小一定为偶数，因为行 $i$ 的缺槽数等于 $|V(S)|-2|E_i(S)|$。

**定理。** 若每个连通分量都有槽，则可以对三个无序行对各自任意指定 $Q_{ij}$ 上的完美配对，然后添加至多 $3|Q|$ 个点，使图连通、无自环、三正则且普通分解延续原行号。每个槽用一条边接到新增点。从某槽出发仅沿 $ij$ 两行经过新增点直到首次回到旧点，必由指定配偶槽返回。结论允许新增平行边，不指定图阶、围长、平面性或割的大小。无槽的三正则分量本身无法再与外界相接。

**第一步，制成若干多边形。** 对每个槽 $s$ 画一条边，端点标签为 $I\setminus\{i(s)\}$ 的两个元素。若 $s,t$ 是 $Q_{ij}$ 中指定的一对，把两边标签 $k\notin\{i,j\}$ 的端点相粘。每个端点只参与一次粘合，结果为若干单独的环，环点带三种标签且相邻不同，允许二边形。此处粘合只用于辅助平面图，不会合并原图中的顶点。

**第二步，填充。** 环长为 $m$。若有连续三点标签互异，且 $m>3$，沿其外两点间的弦剪下一个三角形，继续处理余环。三点环已是三角形。如果没有连续三点标签互异，环点只能交替取两种标签，在环中加一个第三标签的点，与各环点相连，得到 $m$ 个三角形。二边形得到两个共用两条边的三角形。最后每个面三色齐备，总面数至多 $m$。

每个三角形变成一个三价点，每条内部公共边变成两个相邻三角形之间的对偶边，边界边变成对应的槽连接边。每条对偶边用它横跨的原边两端所缺的行号。三角形三边各一行，边界行号正确。每个标签 $k$ 的边界顶点周围，三角形沿扇形首尾相接，所有绕它的对偶边恰好交替取另两行 $i,j$，两头正是该点粘合的槽。故三个配对同时实现。内部顶点贡献独立双色圈。每个环得到一个内部连通的网络，无自环。

**第三步，合成一个连通的外部网络。** 保留槽为带行号的悬边。对已有网络中的任一点 $v$ 和待并网络中的任一点 $w$，分别去掉 $v,w$，各留三个有行号的断头。加入立方体 $\{0,1\}^3$ 去掉对角的 $000,111$ 所得六圈，立方体的边按改变的坐标取行号。把 $v$ 的三个断头按行号接到 $000$ 原来的三个邻点，$w$ 的按行号接到 $111$ 原来的三个邻点。六圈连通，无自环。对任意两行，立方体的两张对应方脸分别经过 $000$ 和 $111$，断开后各形成一条路，恰好接回 $v$ 一侧和 $w$ 一侧原来的行对。三组配对均未变化。每次合并净加四点。环数 $b\le |Q|/2$，总新增点至多 $|Q|+4(b-1)\le3|Q|$。各旧分量都有槽，整个图连通。证毕。

这个六圈合并也给出任意大实现。将任一新增三价点换成删去一个顶点的坐标着色立方体，按行号接三条断头，仍保持所有配对，阶数每次增加 6。

## 2　对九项方法的精确含义

令 $T$ 为异表边构成的图，只取异表边的端点。根 $r$ 行号 0，普通基础色集 $P$。在 $H-T$ 中恰有一条 $ij$ 行边的点为该行对的终端。对每组终端任意给定完美配对。对 $01,02$ 分别指定一条配对路径包含根，或者指定根属于独立圈。

若 $T$ 无饱和三正则分量，取 $S$ 为 $T$ 加一条两端全新的根。对 $0i$，终端各有一个对应槽。要让根在某条路上，就将该对终端的槽各配给一个根端的 $i$ 槽。若根在独立圈，则根端两槽彼此配对。其他终端直接按指定配对连接。剩下的点若某行对有两个槽，令其两槽相互配对，特别包括 $12$ 在两个根端上的情形。应用第 1 节，把新边都赋表 $P$。因此上述三份数据可同时来自同一张真实图。若根端位置预先固定在标记点，则应直接对 $S=T+r$ 的实际槽配对，不能擅自把根移动到新点。

**结论的量词。** 对固定 $T$ 和普通分解，若每个行对都各有一种坏数据，使该行对的任意整路翻转、随后任意全局换名且根色为 $x$ 或 $y$、再重染全部标记边均失败，那么存在同一个真实完成图同时使三种行对各自失败。这里只允许选择一个行对做一轮操作。该结论也可把根所在独立圈的翻转纳入每次测试。它不约束重新选择分解、多轮间配对怎样变化、根两端指定的情形、或删根后其他形式的逃逸。现有证明稿中那些仅允许根独立圈保持不动的通过条件仍然有效。

## 3　缺色计数矩阵在换圈下的精确轨道

四色为 $x,y,z,a$，基础表 $P=\{x,y,z\}$，其余非根边恰缺一种颜色。第一类障碍的必要条件沿用 [P0_SHIFT 第 3 节](P0_SHIFT.md)，根允许 $x,y$ 只是检测一种更强的逃逸。第四列统计基础表边。设 $D_{ic}$ 为行 $i$ 的非根边缺色 $c$ 的条数，根所在行固定为 0。必要下界矩阵 $\ell$ 的第 0 行要求 $x,y$ 各至少一次，另两行要求四种色各至少一次，未指定格为 0。若某格违反，按上述引理给对应行统一染色并对偶圈、路径补色，或在非根行共同色为 $x$ 时用移色引理逃逸。此时未必能给根本身补上 $x$ 或 $y$。

固定行对 $i,j$，对每个不含根的双色圈 $C$ 记
\[
 \delta_{C,c}=\#\{C\text{ 中缺 }c\text{ 的 }i\text{ 边}\}-
 \#\{C\text{ 中缺 }c\text{ 的 }j\text{ 边}\}.
\]
翻转任意圈集 $F$，新行向量恰为 $D_i-\sum_F\delta_C$ 和 $D_j+\sum_F\delta_C$。翻转根圈后再交换两个行名等同于翻其余圈，可始终保持根行 0。保留其余行名时，一种行对的全部可达增量由洛朗多项式 $\prod_C(1+X^{\delta_C})$ 的支撑给出，系数是产生该增量的子集数。固定行对的全部翻转都满足下界，当且仅当每列同时满足
\[
 D_{ic}-\sum_C\max(\delta_{C,c},0)\ge\ell_{ic},\qquad
 D_{jc}+\sum_C\min(\delta_{C,c},0)\ge\ell_{jc}
\]
且第三行原本满足下界。因为每个不等式分别取遍所有圈集的最小值即可，计算各格最坏值时不要求最坏圈集相同。

允许更换行对时，保存完整普通分解，按根行 0、首条非根行的边为行 1 规范化。依次翻每个行对的单个非根圈，重新规范化，遍历至闭包再投影到 $D$。每一步是合法翻转，反过来多圈翻转可拆成单圈，故精确得到该交换类的轨道。不同分解即使 $D$ 相同也应保留，因为计算下一步还要知道圈。另用逐边回溯独立生成全部普通分解，以检查有无其他交换类。对于每个 $0i$ 还检查现有移色必要条件，即某一非根圈有两行都缺 $x$ 的边，或沿根圈删根后的路径只读缺 $x$ 的边，其行号至少改变两次。

## 4　十项和十一项的真实实例

配套文件 [portorbit_example.py](portorbit_example.py) 包含两张真实连通三正则图的完整边表 ex10、ex11。边四元组依次为两端、行号、缺色，缺色 0、1、2、3 依次对应 $x,y,z,a$，首条根用 $-1$ 特记。两图含平行边。搜索复用先前九项结果中第 0 行有两条缺 $x$ 边的标记构型，在空位增加一或两条标记边，再补全真实的三个匹配。只保留原图和标记子图都连通的情形。随机种子为 $3367+B$，在接受生成器的下标 1496 和 3413 找到这两个实例，下标从 0 开始。未重跑九项搜索。属于有界抽样，未证明最小性或穷尽性。

| $B$ | 点数 | 全部普通分解数，模行名 | 交换类数 | 不同规范化 $D$ 数 | 给定分解的实际路径可成功行对 |
|---|---|---|---|---|---|
| 10 | 10 | 6 | 1 | 3 | 01、12 |
| 11 | 12 | 4 | 1 | 2 | 01、02、12 |

两例全部普通分解均通过第 3 节的下界与缺 $x$ 行字检查。以下配对实验仅固定文件给出的起始分解。两例在不翻路径时，遍历根色合法的行名置换后仍无法补全标记边。沿真实路径翻转则成功，例如两例分别翻 01 的端点对 $(6,8)$ 与 $(7,10)$ 所在的路径。可是每个行对也各自有坏配对，如下表。行对含 0 时首对指定经过根。

| $B$ | 01 | 02 | 12 |
|---|---|---|---|
| 10 | (1,6) (4,7) (8,9) | (3,6) (5,7) | (1,9) (3,8) (4,5) |
| 11 | (1,6) (3,5) (7,10) | (3,6) (7,8) | (1,8) (5,10) |

逐个枚举每份坏配对的所有翻转子集以及根色合法的四个行名置换，对剩余标记边用回溯和独立 SAT 编码交叉检验，分别有 80 和 64 个不可满足的局部问题。SAT 每条边在剩余表中恰选一色，相邻边禁止同色。给定真实原图的完整 SAT 染色见证如下，按脚本边序排列，均已逐边核对。

- 十项　$1,2,2,3,0,3,1,3,3,1,1,2,0,0,0$。
- 十一项　$1,3,3,3,1,2,2,0,2,1,0,1,2,1,2,0,0,0$。

因此，真实图通过全部普通分解的上述必要条件，也可能无法仅凭该起始分解为某个行对证明“任意配对都能补”。第 2 节还说明换一张外围完成图可以同时实现表中三种坏配对。更换外围图后不能继承原图的全部普通分解检验。十项原图的根端 6 接触缺 $z$ 边，原有第三色判据适用。两例都不能视作离线猜想的反例，也没有排除别的普通分解或多轮翻转。

## 5　固定项数、每次增加四点的扩张

把根 $uv$ 替换为新点 $p,q,s,t$ 上的 $K_4-pq$ 加 $up,vq$，以 $st$ 为新根。令 $up,vq,st$ 同为第 0 行，$ps,qt$ 为第 1 行，$pt,qs$ 为第 2 行。其余新边全取表 $P$。新根端点均不接触标记边。

任意普通分解的 $up,vq$ 必须同行，因为每行匹配跨四点集的边数为偶数。在 $p,q$ 处其余两行必须各出现一次，故 $st$ 同属跨边那行，另外四条边交替。每个旧分解恰有两种延拓，互相通过 12 四圈翻转到达。每个 $0i$ 圈若含旧根，只是把旧根替换为穿过新根的路，其余圈保持，12 新增一个独立圈。因此旧圈翻转可提升为对应的翻转，必要时交换整行行名，两个实例仍各只有一个交换类。缺 $x$ 的行字不变，$D$ 每行的第四列增加 2，标记终端配对和根所处路径保持不变。故起始分解的局部成功与失败情况均保持。这给出两个任意大阶数的系列，$B$ 仍固定为 10 或 11。

## 6　复核方式

- [portorbit_realize.py](portorbit_realize.py) 只用 Python 标准库。按三行槽数升序去除槽数排列的重复，枚举总槽数至 8 共 14,900 组三配对，另测 1,000 个较大随机实例。检查行号、连通性、点数界及三个行对的全部实际路径，均通过。
- [portorbit_example.py](portorbit_example.py) 无参数运行需 Python 3.11 和 python-sat，直接核验两个固定实例及各自一次、两次扩张。独立枚举的普通分解数分别为 6、12、24 和 4、8、16，均与单个交换类遍历一致。加参数 10 或 11 才会从已有 p0_b9_marked.out 抽样搜索相应实例。SAT 结果用来交叉核验，未导出独立证明日志。


---

# 一轮外围交换不够，第二轮可以改变答案

2026-12-22　项目内部证明稿。适用范围为 P0 第一类障碍的一个充分解法。三组实例都有完整列表解，均不反驳 P0 或 LECC。

## 查新与三项检查

在 arXiv 上检索 “list edge coloring conjecture” 和 “list edge colouring conjecture”，各命中 6 和 2 条。另查 “edge-Kempe” 与 “cubic”、 “multipoles” 与 “snarks”，核对了 [Fiol–Vilaltella 引理 4.1](https://arxiv.org/pdf/1308.0480)用开路径交换得到更多普通边界状态的步骤和 [Goedgebeur–Östergård 定理 1、5](https://arxiv.org/pdf/2105.01363)。后文使用普通双色分量交换，构造特意选用唯一普通分解的图。[Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 直接请求返回 403，查阅项目保存的[登记原文](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json)，并联网读取[固定提交的 Lean 主文件](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)，其八点图在线三色失败，离线三色成立。没有重编。未见上述资料直接解决一般离线猜想或下述有限轮数问题，检索不保证穷尽。

在线检查　预先确定全部静态列表再分出标记边，故不给在线策略。  
核定向检查　只讨论普通三边染色和标记边上的局部补色，不假设核完美定向。  
DP 检查　整条路径上的行名和端点的固定色名全图一致，不能套用任意扭转的对应。

## 1　规则与结果

$H$ 是带根边 $r$ 的三正则 Class-1 图。给 $X=H-r$ 的每条边三列表。取 $P=\{x,y,z\}$，$T$ 是异于 $P$ 的标记边集。先保留根边，在 $U=H-T$ 上从任意普通三边分解的限制出发，行名 $1,2,3$，根行为 1。一轮可以选一个行对，交换其当前双色子图中任意若干完整连通分量，允许路径和圈。最后任选行到 $P$ 的双射，要求根取 $x$ 或 $y$，然后允许 $T$ 中所有边任取其表内色正常补全。成功后删除根边，两端都避根色。

另考察先删根的规则。在 $U-r$ 上完成交换，最后只要求 $X$ 上有逃逸解，即某个根端避 $x$ 或两个根端都避 $y$。从完整根出发的成功操作可投影到先删根规则，因为删根只会把原有分量切小。两种规则均只考虑从 $H$ 的普通分解出发。

| 顶点数 | $B_X(P)$ | 保留根时最少轮数 | 先删根时最少轮数 |
|---:|---:|---:|---:|
| 36 | 24 | 2 | 1 |
| 48 | 32 | 2 | 1 |
| $50+2t$，任意整数 $t\ge0$ | 32 | 2 | 2 |

全是简单、平面、三顶点连通的图，普通三边分解模换名唯一。没有证明点数或 $B$ 最小。这里的一轮必须全图使用同一个行对。如果允许不同分量各选不同行对，须另行分析。

## 2　冻结一行的局部矛盾

一轮交换后必有一个原行 $k$ 未参与交换。记它的像为 $c$。于是未标记边中原第 $k$ 行全部取 $c$，其他行全部避 $c$，下称冻结 $(k,c)$。反方向也成立。若在这个限制下找到正常补色，其余两行相对于原名次序在每个双色分量上只能整体不动或整体交换。因为每个相邻边对必须取那两种颜色，沿分量从第一条边就确定后续整段。

取普通三角形 $vuw$，三条外接边分别在 $j,i,k$ 行，三行互异。$vu,vw,uw$ 分别在 $k,i,j$ 行。只标记 $vu,vw$，在 $P$ 中分别把 $c,d$ 替换为同一个外色 $a$，其中 $c\ne d$。三条外接边和 $uw$ 均未标记。

**若冻结 $(k,c)$，则 $v$ 的外接边只能取 $d$。** 在 $w$ 的外接边取 $c$，设 $uw$ 取 $p$。在 $u$ 的外接边必须取 $P\setminus\{c,p\}$ 中的唯一色 $q$。于是 $vu$ 只能取 $a$。$vw$ 须避开 $a,c,p$，只剩 $q$，故 $q\ne d$，从而 $p=d$。在 $v$ 的外接边须避 $c,q$，只能取 $d$。

把两个这样的三角形的 $v$ 端用同一条 $j$ 行中心边连接，左右分别取 $P\setminus\{c\}$ 的两个不同元素作为 $d$。中心边被强制成两个不同色。一个这样的构件用四个标记表项，排除一个冻结选择。即便远端放弃全部限制，这个矛盾仍成立。

当根保留时，冻结 $(1,z)$ 因根色要求自动不可能。其余八种选择各放一个构件即可。先删根时，只要两根端的四条邻边都是未标记边，冻结 $(1,z)$ 会让每个根端恰好使用 $x,y$，同样无法逃逸。其余八个构件都不涉及根，仍可在删根后使用。

## 3　图与列表的精确生成

从顶点为 $0,1,2,3$ 的 $K_4$ 开始，边的行号为两端按位异或。展开顶点 $t$ 时用三角形替换它，旧外边按行 $s$ 接到编号 $4+3t+s-1$ 的子点。两子点间的边取剩余行。每个三角形外的三条边在任意普通三边染色中必三色齐全，因为每个完美匹配在奇数点集上穿出奇数条边。缩回后是原图分解，反向延拓也唯一。因此从 $K_4$ 开始始终只有一个普通分解，忽略行名。展开保留简单性、平面性和三顶点连通性。删去至多两点时，若均在新三角形外可缩回判断。若至少一个在三角形内，原图去掉被展开点和至多另一个点后仍连通，剩下的三角形部分仍连通且至少保留一条接到外面的边。

对 50 点图，先依次展开 $0,1,\dots,6$，得到 18 点母图。留住根边 $(19,22)$ 和两个端点，其余 16 点各展开一次。以下每行选母图的两点作为一对三角形，其间旧边为中心边，旧边行号 $j\ne k$。在每个三角形内，按第 2 节为 $v,u,w$ 分配外边行 $j,i,k$，两端按 $x,y,z$ 顺序选剩余的两个 $d$。

| 母图边 | 冻结目标 | 母图边 | 冻结目标 |
|---|---|---|---|
| 7–8 | $(1,x)$ | 9–12 | $(1,y)$ |
| 10–11 | $(2,x)$ | 13–14 | $(2,y)$ |
| 15–24 | $(2,z)$ | 16–18 | $(3,x)$ |
| 17–23 | $(3,y)$ | 20–21 | $(3,z)$ |

48 点例先展开 $0,\dots,5$，再展开全部 16 点。八对中心边和根位置见[检查器](ports_fixed.py)的第三组数据。根不是中心边，根色限制只会删减可选颜色。

36 点例先展开 $0,\dots,3$，再展开全部 12 点。节约两个构件的办法是直接让根充当一个特殊构件的中心边，$j=1,i=3,k=2$。左三角形在 $vu,vw$ 分别缺 $x,z$，右三角形分别缺 $y,z$。冻结 $(2,x)$ 或 $(2,y)$ 时，左侧或右侧迫使根取 $z$。冻结 $(3,z)$ 时交换两侧各自的 $u,w$ 角色，左侧迫使根取 $x$，右侧迫使根取 $y$。故这个构件排除三种选择。其余五个常规构件对应 $(1,x),(1,y),(2,z),(3,x),(3,y)$。此处用到根色约束，不能直接移用到先删根的规则。

**较小两图若先删根，恰好一轮可逃逸。** 36 点图的五个常规构件均不接触根。一旦不交换，所有行都被冻结。常规构件要求第 1 行和第 3 行都取 $z$，不成双射。48 点图的根端来自母图点 8、9，冻结第 2 行的三个构件均不接触根，因而不交换时第 2 行无法取色。反之，按检查器最后一段的见证，两图均只需交换第 2、3 行。36 点图冻结 $(1,z)$，两根端用色集均为 $\{a,x\}$。48 点图冻结 $(1,x)$，两根端用色集依次为 $\{a,y\},\{x,y\}$。第 2 节的反方向保证一轮能够达到。这个差异说明保留根时的下界不能直接用于先删根。

## 4　两轮证书与任意大扩张

三图都可先交换行 1 和 2，再按新状态交换行 1 和 3，最后用 $1\mapsto x,2\mapsto y,3\mapsto z$ 补全。按 36、48、50 点排序，最终根色依次是 $y,x,y$。用 Z3 找到见证后固定在[标准库检查器](ports_fixed.py)的 words 中。第一串记录第一轮结束时 $U$ 全部边的行号，第二串记录最后 $H$ 全部边的颜色，两者按小端点再大端点的升序排列。检查器逐轮重建当前双色分量，验证每个分量全部交换或全部未动，另逐边检查列表、逐点检查冲突。它也直接核对各目标局部 11 条边的所有可选赋色，均无解。这些局部零计数只作交叉核对，第 2 节已给手证。

在 50 点图上反复展开根的任意一个端点，仍以原根的后继为根，三角形内三条新边全取 $P$。全部冻结矛盾保持，且两根端仍不接触标记边。两轮证书可逐轮提升，因为在被展开点的三条外边上每个时刻都有三个不同行。一次任意行对交换，若原来经过该点的分量交换，就交换穿过新三角形的同一分量。三角形内部该行对的两条边组成连接对应外边的路径，第三行保持不动。得到的状态正是新外边行号的唯一普通延拓。最终将新边按同一双射赋色，仍为正常列表解。这样得到全体 $50+2t$ 点的主张。

在项目根目录用 Python 3.11 运行以下三项，保留断言。本机均已通过。

~~~powershell
python A53/ports_fixed.py
python A53/ports_fixed.py --large
python A53/ports_fixed.py --bare
~~~

## 5　适用边界

这些图排除了只用一个行对的普遍证明策略，甚至已允许所有普通分解和任意标记边补色。未排除两轮或更多轮交换的普遍充分性，也未检验本项目其他匹配修补是否一开始即可解决这些例子。它们有许多非平凡三边割，不能直接对无割类作出判断。

## 6　附录  ports_fixed.py

~~~python
"""Verify the two-triangle obstruction. Standard Python 3.11, assertions on."""
from itertools import combinations, product
from sys import argv

P = "xyz"
R = (1, 2, 3)
E = {e: e[0] ^ e[1] for e in combinations(range(4), 2)}


def edge(a, b):
    return tuple(sorted((a, b)))


def child(t, s):
    return 4 + 3*t + s-1


def expand(t):
    adj = [e for e in E if t in e]
    assert len(adj) == 3
    for e in adj:
        s = E.pop(e)
        E[edge(sum(e)-t, child(t, s))] = s
    for s, z in combinations(R, 2):
        E[edge(child(t, s), child(t, z))] = s ^ z


bare = "--bare" in argv
small = not bare and "--large" not in argv
bound = 7 if bare else (4 if small else 6)
for t in range(bound):
    expand(t)
groups = [
    (10, 13, 2, None), (4, 5, 1, "x"), (6, 15, 1, "y"),
    (11, 12, 2, "z"), (7, 9, 3, "x"), (8, 14, 3, "y")
] if small else [
    (7, 8, 1, "x"), (9, 12, 1, "y"), (10, 11, 2, "x"),
    (13, 14, 2, "y"), (15, 24, 2, "z"), (16, 18, 3, "x"),
    (17, 23, 3, "y"), (20, 21, 3, "z")
] if bare else [
    (7, 9, 1, "x"), (10, 12, 1, "y"),
    (16, 17, 2, "x"), (6, 19, 2, "y"), (18, 21, 2, "z"),
    (8, 14, 3, "x"), (13, 15, 3, "y"), (11, 20, 3, "z")
]
ra, rb = (19, 22) if bare else ((10, 13) if small else (8, 9))
untouched = (ra, rb) if bare else ()
assert sorted(t for s in groups for t in s[:2]) == [
    t for t in range(bound, 4+3*bound) if t not in untouched]
assert E[ra, rb] == 1
root = (ra, rb) if bare else edge(child(ra, 1), child(rb, 1))
mid = dict(E)
for t in range(bound, 4+3*bound):
    if t not in untouched:
        expand(t)
palette = {e: P for e in E}
palette[root] = "xy"
witness = {e: "x" for e in E}
labels = {}

for a, b, k, c in groups:
    j = mid[a, b]
    assert j != k
    i = j ^ k
    center = edge(child(a, j), child(b, j))
    assert E[center] == j
    if c is None:
        assert center == root
        for frozen in [(2, "x"), (2, "y"), (3, "z")]:
            labels[frozen] = center
        sides = [(a, "x", "z"), (b, "y", "z")]
    else:
        labels[k, c] = center
        sides = [(t, c, d) for t, d in zip((a, b), P.replace(c, ""))]
    for t, h, d in sides:
        v, u, w = (child(t, s) for s in (j, i, k))
        vu, vw, uw = edge(v, u), edge(v, w), edge(u, w)
        assert (E[vu], E[vw], E[uw]) == (k, i, j)
        palette[vu] = P.replace(h, "a")
        palette[vw] = P.replace(d, "a")
        witness[uw] = "y"
        witness[vu], witness[vw] = ("a", "z") if h == "z" else ("z", "a")

assert set(labels) == {(k, c) for k in R for c in P if (k, c) != (1, "z")}
assert sum("a" in L for L in palette.values()) == 4*len(groups)
vertices = sorted({v for e in E for v in e})
assert len(vertices) == 6*len(groups)+len(untouched) and 2*len(E) == 3*len(vertices)
assert E[root] == 1
if bare:
    assert all("a" not in palette[e] for e in E if not set(root).isdisjoint(e))
for v in vertices:
    assert sorted(E[e] for e in E if v in e) == [1, 2, 3]
    if not bare:
        assert len({witness[e] for e in E if v in e}) == 3
if not bare:
    assert all(witness[e] in palette[e] for e in E)
print("n",len(vertices),"m",len(E),"B",4*len(groups),"root", root)


def count_extensions(k, c):
    # Local projection on two triangles plus their four boundary edges.
    # Ignore any extra restrictions at far endpoints of the four edges.
    v, z = labels[k, c]
    tri = {s for t in (v, z) for s in range(4 + 3*((t-4)//3), 7 + 3*((t-4)//3))}
    domain = {}
    for e, row in E.items():
        if tri.isdisjoint(e):
            continue
        L = palette[e]
        if "a" in L:
            domain[e] = L
        elif row == k:
            domain[e] = c if c in L else ""
        else:
            domain[e] = L.replace(c, "")
    assert len(domain) == 11
    if bare:
        assert root not in domain
    incident = [[r for r, e in enumerate(domain) if t in e] for t in tri]
    return sum(all(len({seq[r] for r in indexes}) == 3 for indexes in incident)
               for seq in product(*domain.values()))


for (k, c), e in labels.items():
    n = count_extensions(k, c)
    print("frozen", k, c, "center", e, "local extensions", n)
    assert n == 0


# First word: rows after swapping 1/2, in lexicographic order of unmarked
# edges (root included). Second word: final colours on all edges after a 1/3
# swap, 1->x, 2->y, 3->z, and arbitrary proper completion of the marked edges.
words = (
    "322331133123212232213222123123",
    "xzyayxzyxaxzaxzzxayzzyxayzyazxayyzzzayyxayxazyxxzyazax"
) if small else (
    "2313131233113331233123323323321312113112213",
    "yzxzxxazzyxzaxyxzaxzxyzayzzaxxyzyaxazyxzayyzxazayxzzaxyyzaxyzayzxaxyayxxzya"
) if bare else (
    "2213211321123212312112232123233233213213",
    "zayyxzzyxaxzayxxzayzxayxxyzaxyyzxzazyayzayxxayxzyayxzayyxazxazyzxxyzaxya"
)
U = sorted(e for e in E if "a" not in palette[e])
start = {e: E[e] for e in U}
after = dict(zip(U, map(int, words[0]), strict=True))
final = dict(zip(sorted(E), words[1], strict=True))
last = {e: P.index(final[e])+1 for e in U}


def check_step(source, target, i, j):
    pool = {e for e in U if source[e] in (i, j)}
    swapped = []
    assert all(source[e] == target[e] for e in U if e not in pool)
    while pool:
        first = min(pool)
        component = {first}
        active = list(first)
        while active:
            v = active.pop()
            for e in [f for f in pool if v in f]:
                pool.remove(e)
                component.add(e)
                active.append(sum(e)-v)
        flip = target[first] != source[first]
        assert all(target[e] == (i+j-source[e] if flip else source[e])
                   for e in component)
        if flip:
            swapped.append((first, len(component)))
    for v in vertices:
        incident = [target[e] for e in U if v in e]
        assert len(incident) == len(set(incident))
    print("swap", i, j, "(first edge, size)", swapped)


check_step(start, after, 1, 2)
check_step(after, last, 1, 3)
assert all(final[e] in palette[e] for e in E)
for v in vertices:
    assert len({final[e] for e in E if v in e}) == 3
print("two rounds OK, root", root, final[root])

# When deleting the root before all swaps, there are one-round escapes
# in the two smaller graphs. No changes on U would freeze all three rows.
if not bare:
    frozen, word = (
        "z", "xazzyxyazzxxyaxayzxxayzzyyxayxa-zyyyxzzaxzxazyxxyzaxya"
    ) if small else (
        "x", "zaxxyzzyxayzay-xzxyazazxxyyyzxazayxzyayzayxxzyazyayzzyxxzyazazxyyyzxazya"
    )
    esc = dict(zip(sorted(E), word, strict=True))
    assert esc.pop(root) == "-"
    assert all(esc[e] in palette[e] for e in esc)
    for v in vertices:
        F = [esc[e] for e in esc if v in e]
        assert len(set(F)) == len(F)
    ends = [{esc[e] for e in esc if v in e} for v in root]
    assert "x" not in (ends[0] & ends[1]) or "y" not in (ends[0] | ends[1])
    assert all((E[e] == 1) == (esc[e] == frozen) for e in U if e != root)
    print("delete first: one round OK, root-end sets", ["".join(sorted(F)) for F in ends])
~~~


---

# A53 同表区域替换的文献核对

2026-12-22　聚焦六、七端口。此次为查新和适用范围核对，无新增枚举。

在线检查　须先知道区域内部和全部割边共用同一三色表，才能用普通三色关系还原列表解。  
核定向检查　文中状态数和可约性依据普通三边染色，无需核完美定向。  
DP 检查　端口拼接使用两端相同的全局色名，任意对应可能破坏该条件。

## 结论

给端口固定编号，令 $M$ 为原区域，$N$ 为候选替换件，$s$ 为外部指定的普通三边染色在这些端口上的状态。要同时保留这组普通染色并逐解还原同表区域，需要检查

$$|V(N)|<|V(M)|,\qquad s\in\mathrm{Col}(N)\subseteq\mathrm{Col}(M).$$

传统可约性只要求右侧包含及替换件可染，允许删掉 $s$。若替换件的状态集与原区域相等，自然足够。上述条件只要求保住给定的 $s$，可以随 $s$ 另选替换件。普通三色表内可整体重命名颜色，因此目标轨道保住后就能恢复指定的带色名元组。若内部或割边另有列表限制，还须单独验证每个局部解的还原。

本轮可访问材料没有给出六、七端口满足以上条件的通用小规模上界。另要区分三件事：某次染色的二色路径配对可以实现，某个抽象状态集通过路径换色条件，以及某个真实图的全部状态恰好等于该集合。后两个要求不能由前一个直接推出。

## 核对位置和证据等级

- **已读期刊版。** Fiol 和 Vilaltella，[Some Results on the Structure of Multipoles in the Study of Snarks](https://doi.org/10.37236/3629)，[原文 PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p45/pdf)，[作者稿](https://arxiv.org/abs/1308.0480)。第 3 至 4 节按全局颜色置换合并状态。4、5、6 端口的最少非空状态数依次为 2、3、5，最多为 4、10、31。最少状态数在期刊版为 Proposition 4.1，在作者稿为 Lemma 4.1。第 4 节的色闭指与任意可染同端口数多极点的状态集有交，交点可以随对方改变。第 5 节给出传统可约性定义。文中列出 $v(4)=2,v(5)=5,v(6)\ge12$，在 Lemma 5.2 后推出 $v(7)\ge11$。这里 $v(m)$ 是传统不可约对象的最大顶点数，后两个数是**下界**。不能据此宣称任意六、七端口可分别压到 12、11 点。
- **仅核书目与后续引文。** Karabáš、Máčajová、Nedela，[6-decomposition of snarks](https://doi.org/10.1016/j.ejc.2012.07.019)，European Journal of Combinatorics 34 (2013), 111–122。[机构库](https://repozitorij.upr.si/IzpisGradiva.php?id=7099)转向出版商，全文访问受限。六端口下界据上述 2015 年期刊论文第 5 节转述。
- **已读作者稿。** Karabáš 等，[Cubic graphs with colouring defect 3](https://arxiv.org/abs/2308.13639)，Remark 7.3 和 Problem 2 后一段专门提到，理论着色集 $E_{13}$ 能否由合适六极点实现是相关工作提出的问题。该段说明实现性需要单独研究，未证明不可实现，也不能据此判断今天仍未解决。Mazák 等，[Morphology of small snarks](https://arxiv.org/abs/2112.04335)，第 5 节及正文第 22 页给出特定五端口构件的色等价替换，依赖指定构件性质。
- **方法参考。** [Steinberger](https://arxiv.org/abs/0905.0043) 用最大一致子集筛选。[射影平面稿](https://arxiv.org/abs/2405.16586) Definition 3.9 与 [apex 稿](https://arxiv.org/abs/2608.22870) Definition 3.5 的允许配对带拓扑条件。一般三正则图没有这些条件。筛选后保留的候选关系仍须给出图实现或另行排除。
- **已查登记和源码，未重编。** [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 与[固定提交 Main.lean](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 的 G8 结果区分普通、离线列表、在线指标，分别为 3、3、4。

## 检索边界

arXiv 精确词组 list edge colouring conjecture 与 list edge coloring conjecture 各命中 2 和 6 项。另查 multipoles、snarks、Kempe、6-poles、7-poles、6-decomposition、colouring defect、E13，并经 Crossref 和引用索引追踪。部分索引限流，出版商全文受限。可读材料中未见一般离线 LECC 解答或直接完成上述指定状态替换的结果，不据此作优先权判断。

## 补充专题　六端口的延拓次数

**方法已有直接先例。** Dvořák 和 Lidický，[Coloring count cones of planar graphs](https://doi.org/10.1002/jgt.22767)，Journal of Graph Theory 100(1), 84–100，2022。已核对期刊书目、[作者稿 v2](https://arxiv.org/pdf/1907.04066v2) 第 1.1、1.2、2 节和[作者代码页](https://lidicky.name/pub/4cone/)。作者把方法追溯到四色问题的 block-count reducibility。第 1.2 节定义带符号配对，符号记录两端同色或异色。Observation 4 用沿路径翻转的双射证明固定配对时，兼容预染色的延拓次数相同。式 (2) 和 Theorem 5 对每个颜色对 $i,j$ 同时要求

$$x(\psi)=\sum_{S\ \text{与}\ \psi\ \text{在}\ i,j\ \text{上兼容}}y(S),\qquad y(S)\ge0.$$

这里 $x(\psi)$ 是**一个指定带色名元组**的延拓次数，同轨道的元组次数相同，不把同轨道全部元组的次数加起来。$y$ 可在色对之间共用，因为对三种颜色作整体置换保留配对与端点同异关系。[作者的 Sage 附件](https://arxiv.org/src/1907.04066v2/anc/rays_test.sage) 在五端口用两行 AAABC 约束将同一个状态变量等于两组权重之和，再投影求锥。已读附件，未重跑。

### 与本项目六端口程序的对应

在线检查　已固定内部及割边的统一三色表，翻转双射只用于该区域。  
核定向检查　双射来自交换二色路径，无需对线图定向。  
DP 检查　需要所有相关边共用相同的三个色名，扭转对应不保证保留双射。

原文第 1.2 节条件 (ii) 要求配对不交叉。把端口汇接到一个不施加染色限制的顶点就得到文中的近三正则模型，一般图须删除 (ii)，保留配对互不重叠的条件。随之扩大可用配对集合，翻转双射仍成立。因此原文报告的平面锥 $B_6$ 的 208 条极射线不能移用。以下是对 [ports_count.py](ports_count.py) 中 system 的数学对照，未重跑枚举。

- 固定不参与交换的第三色位置，其余端口数只能是 6、4、2、0。6 个时，任一配对有三条路径，八个翻转结果模掉两色互换得到四个状态。程序的 cubes 取这些四元支撑的指示列，重合的列可合并权重。只出现一或两色的状态都由这些列给出次数，三色状态另设非负变量。
- 4 个时，第三色正占一对位置 $e$。其余位置的偶数次二色词按两色互换合并有四类，一类单色，另三类为两两分组。任意两类都可选取相差两个位置的代表，把差异位置配成一对，其余位置配成另一对，便得到恰含这两类的翻转轨道。故在候选支撑内是完全图的非负边权问题，次数 $x_i$ 是加权度数。消去边权恰得 $2x_i\le\sum_{j\in I_e}x_j$。必要性由每条边贡献两个端点可知。充分性可将周长 $\sum_j x_j$ 的圆按各 $x_j$ 分段，各段最长半周，用对径点将不同段配对，按长度赋权。总量为零时取零权即可。
- 2 或 0 个时，固定第三色位置后只有一个状态，无新限制。程序对候选支撑内每个次数要求至少 1，支撑外为零。Farkas 证书若成立，排除的是**恰好这个支撑**。若扩大支撑，原来被删的列和状态可能重新起作用。通过检验只得到实数锥可行性，不能直接断言存在相应多极点。

### 相关方法及边界

McQuillan，[Approximating Holant problems by winding](https://arxiv.org/abs/1301.2880) 第 3.3 节的 **2-decomposition** 与这里固定第三色位置后的单个二色切片直接对应。它将非负布尔函数写成按配对求和的权重，每个分量在翻转任一配对时不变。原文 Definition 2 的 windability 约束的是两个输入函数值的乘积，第 7.3 节 Lemma 28 讨论匹配电路，不能由单个切片的分解直接得到整个三色函数的匹配实现。Dvořák 和 Swart 的[预染色实现论文](https://arxiv.org/abs/2504.07764)讨论的是顶点着色集合，不能用来实现三正则图的端口边染色关系。

本轮另检索 weighted Kempe、precoloring extension、coloring count cones、block-count consistency、near-cubic、matching realizability 和 windable，并沿 Dvořák 作者书目查到上述原文。合适的项目表述是“采用已有延拓计数锥方法，放宽交叉配对限制，针对六端口消元并检验指定支撑”。本轮未见已公开的完全相同的一般图六端口分类，不据此断言首创。


---

# 复现附录

ports_fixed.py 已在一轮交换文末给出。下列数据按文件名保存即可复核。

## portorbit_example.py

~~~python
"""Tait orbit and pairing tests. Edge (u,v,row,missing), symbols 0=x,1=y,2=z,3=a, root=-1."""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
from functools import lru_cache
from pathlib import Path
from random import Random
from sys import argv
I=range(3)
K=tuple(combinations(I,2))
N=range(4)
def DS(cols,absent):
    return tuple(tuple(sum(r==i and c==s for r,c in zip(cols,absent)) for s in N) for i in I)
def paths(E,sub):
    at=defaultdict(list)
    for e in sub:
        u,v=E[e][:2]
        at[u].append(e);at[v].append(e)
    done=set()
    for u in sorted(at,key=lambda v:len(at[v])):
        for e in at[u]:
            if e in done:continue
            seq=[];v=u
            while e not in done:
                done.add(e);seq.append(e)
                v=v^E[e][0]^E[e][1]
                if len(at[v])==1:break
                e=at[v][0]^at[v][1]^e
            yield seq,u,v
def canon(c):
    z=c[0];i=next(x for x in c if x!=z)
    return tuple(0 if x==z else 1 if x==i else 2 for x in c)
def orbit(E,check=True):
    c=[e[2] for e in E];missing=[e[3] for e in E]
    work=[canon(c)];seen=set()
    while work:
        r=work.pop()
        if r in seen:continue
        D=DS(r,missing)
        if check and (min(*D[0][:2],*D[1],*D[2])==0):return None
        seen.add(r)
        for ij in K:
            order=False;have=False
            for seq,u,v in paths(E,[e for e in range(len(E)) if r[e] in ij]):
                assert u==v and len(seq)%2==0
                if 0 in seq:
                    t=seq.index(0)
                    z=[r[e] for e in seq[t+1:]+seq[:t] if missing[e]==0]
                    order=len([i for i,j in zip(z,z[1:]) if i!=j])>=2
                else:
                    if len({r[e] for e in seq if missing[e]==0})==2:have=True
                    w=list(r)
                    for e in seq:w[e]=sum(ij)-r[e]
                    work.append(canon(w))
            if check and 0 in ij and not(order or have):return None
    return seen
def terminals(T,ij):
    vs=sorted({v for e in T for v in e[:2]})
    return tuple(v for v in vs if sum(v in e[:2] and e[2] in ij for e in T)==1)
def pairings(points):
    if not points:yield ();return
    for i in range(1,len(points)):
        for m in pairings(points[1:i]+points[i+1:]):yield ((points[0],points[i]),)+m
def tester(E):
    T=[e for e in E if e[3] in I]
    V=sorted({v for e in E for v in e[:2]})
    occ=[set(I)-{e[2] for e in T if v in e[:2]} for v in V]
    @lru_cache(None)
    def valid(ij,toggled,rootrow):
        for perm in permutations(I):
            if perm[rootrow]==2:continue
            used=[sum(1<<perm[c] for c in (occ[v]^set(ij) if v in toggled else occ[v])) for v in V]
            def rec(todo):
                if not todo:return []
                def dom(e):
                    u,v,_,d=e
                    return 15&~(used[u]|used[v]|(1<<d))
                e=min(todo,key=lambda e:dom(e).bit_count())
                u,v,_,d=e;sm=dom(e)
                if not sm:return
                rest=todo.copy();rest.remove(e)
                while sm:
                    t=sm&-sm;sm-=t;used[u]|=t;used[v]|=t
                    q=rec(rest)
                    if q is not None:return [(e,t.bit_length()-1)]+q
                    used[u]^=t;used[v]^=t
            w=rec(T)
            if w is not None:return perm,w
    def trial(ij,pairs,root):
        options=len(pairs)+int(root==-1)
        for m in range(1<<options):
            toggled=frozenset(v for s,p in enumerate(pairs) if (m>>s)&1 for v in p)
            r=(sum(ij) if root is not None and ((m>>(root%options))&1) else 0)
            ok=valid(ij,toggled,r)
            if ok:return m,ok
    return T,valid,trial
def compare(E,verbose=False):
    T,valid,trial=tester(E)
    if valid((0,1),frozenset(),0):return
    bad=[];good=[]
    for ij in K:
        ts=terminals(T,ij)
        ps=[];root=None
        for seq,u,v in paths(E,[e for e in range(len(E)) if E[e][2] in ij and E[e][3] not in I]):
            if 0 in seq:root=len(ps) if u!=v else -1
            if u!=v:ps.append((u,v))
        assert sorted(sum((list(p) for p in ps),[]))==list(ts)
        t=trial(ij,ps,root)
        if t:good.append((ij,ps,root,t))
    if not good:return
    for ij in K:
        ts=terminals(T,ij)
        fail=next(((m,r) for m in pairings(ts) for r in (range(-1,len(m)) if 0 in ij else [None]) if not trial(ij,m,r)),None)
        if fail is None:return
        bad.append((ij,fail))
    return good,bad
def mk(rng,B):
    src=Path(__file__).with_name('p0_b9_marked.out')
    cases=[]
    for s in src.read_text().splitlines():
        if not s.startswith('T '):continue
        _,info,k,*masks=s.split()
        if '0:14,0:14,' not in info:continue
        T=[]
        for i,e in enumerate(info.strip(',').split(',')):
            r,lab=map(int,e.split(':'))
            T.append((*[j for j,m in enumerate(masks) if int(m)&(1<<i)],r,{14:0,13:1,11:2}[lab]))
        cases.append((int(k),T))
    while True:
        k,T=rng.choice(cases)
        n=max(10,k+k%2)+rng.choice([0,2,2,4])
        E=list(T)
        for ix in range(B-9):
            r=rng.choice([0,1,2])
            V=[v for v in range(n) if not any(v in e[:2] and r==e[2] for e in E)]
            if len(V)<2:break
            u,v=rng.sample(V,2)
            E.append((u,v,r,rng.choice([2,2,0,1])))
        if len(E)!=B:continue
        for r in range(3):
            V=[v for v in range(n) if not any(v in e[:2] and r==e[2] for e in E)]
            if r==0 and len(V)<2:break
            rng.shuffle(V)
            if r==0:E.insert(0,(V.pop(),V.pop(),0,-1))
            E.extend((u,v,r,3) for u,v in zip(V[::2],V[1::2]))
        if len(E)!=3*n//2:continue
        def connected(T,n):
            seen={T[0][0]}
            while True:
                l=len(seen)
                for u,v,*_ in T:
                    if u in seen or v in seen:seen.update([u,v])
                if len(seen)==l:return l==n
        if not connected(E,n):continue
        if not connected(E[1:B+1],len({v for e in E[1:B+1] for v in e[:2]})):continue
        yield E
def search(B):
    rng=Random(3367+B)
    cnt=0
    for i,E in enumerate(mk(rng,B)):
        if i%5000==0:print('at',i,cnt,flush=True)
        if i>=100000:break
        o=orbit(E)
        if o:
            cnt+=1
            found=compare(E)
            if found and allrows(E)==o:
                print('FOUND',B,i,cnt,len(o),flush=True)
                print(E)
                print(*found,sep='\n')
                return

def allrows(E):
    used=[set() for v in range(max(max(x[:2]) for x in E)+1)]
    def walk(s,r):
        if s==len(E):
            yield tuple(r)
            return
        u,v,*_=E[s]
        for i in set(range(min(3,max(r,default=-1)+2)))-used[u]-used[v]:
            used[u].add(i);used[v].add(i)
            yield from walk(s+1,r+[i])
            used[u].remove(i);used[v].remove(i)
    return set(walk(0,[]))

ex10=[(6,8,0,-1),(0,1,0,1),(2,3,0,0),(4,5,0,0),(0,6,1,2),(7,8,1,1),(2,9,1,0),(2,6,2,2),(0,1,2,1),(4,7,2,0),(5,3,1,0),(7,9,0,3),(4,1,1,3),(8,3,2,3),(9,5,2,3)]
ex11=[(11,7,0,-1),(0,1,0,1),(2,3,0,0),(4,5,0,0),(0,6,1,2),(4,7,1,1),(2,8,1,0),(2,6,2,2),(0,1,2,1),(4,5,2,0),(10,7,2,1),(10,8,0,0),(9,6,0,3),(3,9,1,3),(11,10,1,3),(1,5,1,3),(9,11,2,3),(3,8,2,3)]
def extend(E):
    u,v,_,_=E[0]
    n=max(max(e[:2]) for e in E)+1
    a,b,c,d=range(n,n+4)
    return [(c,d,0,-1)]+E[1:]+[(u,a,0,3),(v,b,0,3),(a,c,1,3),(b,d,1,3),(a,d,2,3),(b,c,2,3)]
def sat(E,blocked):
    from pysat.solvers import Solver
    occur=defaultdict(list)
    with Solver(name='g3') as g:
        for i,(u,v,row,missing) in enumerate(E):
            cs=({0,1} if missing==-1 else set(N)-{missing})-blocked[u]-blocked[v]
            options=[1+4*i+c for c in cs]
            g.add_clause(options)
            for p,q in combinations(options,2):g.add_clause([-p,-q])
            for c in cs:
                for w in (u,v):occur[w,c].append(1+4*i+c)
        for vals in occur.values():
            for p,q in combinations(vals,2):g.add_clause([-p,-q])
        if not g.solve():return None
        model=set(g.get_model())
        return [next(c for c in N if 1+4*i+c in model) for i in range(len(E))]
def checksat(E,result):
    T=[e for e in E if e[3] in I]
    w=sat(E,defaultdict(set))
    assert w is not None and w[0] in (0,1)
    used=defaultdict(set)
    for (u,v,row,miss),c in zip(E,w):
        assert c!=miss and u!=v
        for p in (u,v):
            assert c not in used[p]
            used[p].add(c)
    good,bad=result
    nchecks=0
    for ij,(pairs,root) in bad:
        for flips in product([False,True],repeat=len(pairs)+int(root==-1)):
            switch={v for active,p in zip(flips,pairs) if active for v in p}
            for perm in permutations(I):
                if perm[ij[1] if root is not None and flips[root] else 0]==2:continue
                blocked=defaultdict(set)
                for u,v,row,miss in E:
                    if miss in I:continue
                    for a in (u,v):
                        z=ij[1-ij.index(row)] if a in switch and row in ij else row
                        blocked[a].add(perm[z])
                assert sat(T,blocked) is None
                nchecks+=1
    return w,nchecks
def check():
    for B,E,expected in [(10,ex10,6),(11,ex11,4)]:
        for k in range(3):
            assert all(sorted(e[2] for e in E if v in e[:2])==[0,1,2] for v in range(2*len(E)//3))
            assert sum(e[3] in I for e in E)==B
            o=orbit(E)
            assert o and len(o)==expected*(2**k) and o==allrows(E)
            result=compare(E)
            assert result
            good,bad=result
            if k==0:signature=([x[0] for x in good],bad)
            assert signature==([x[0] for x in good],bad)
            Ds={DS(c,[e[3] for e in E]) for c in o}
            print('B, expansions, ordinary rows, D count:',B,k,len(o),len(Ds))
            w,count=checksat(E,result)
            if k==0:
                print('D:',sorted(Ds))
                print('good row pairs, bad inputs:',signature)
                print('SAT solution:',w,'UNSAT bad cases:',count)
            E=extend(E)
if __name__=='__main__':search(int(argv[1])) if len(argv)>1 else check()
~~~

## portorbit_realize.py

~~~python
"""Three simultaneous transition matchings. Pure Python 3.11+, assertions on.
Input: holes as a list of labels. A hole s is the integer -(s+1) in edges.
Each matching is indexed by the omitted row k.
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from random import Random
I=range(3)

def complete(labels,pairs):
    edges=[]; next_v=0
    def fresh():
        nonlocal next_v
        t=next_v; next_v+=1
        return t
    def add(a,b,i):edges.append((a,b,i))
    trans={}
    for k in I:
        for s,t in pairs[k]:
            assert s!=t and (s,k) not in trans and (t,k) not in trans
            trans[s,k]=t; trans[t,k]=s
    assert set(trans)=={(s,k) for s,c in enumerate(labels) for k in I if c!=k}
    remain=set(range(len(labels)))
    firsts=[]
    while remain:
        s=start=min(remain); k=(labels[s]+1)%3
        polygon=[]
        while s in remain:
            remain.remove(s)
            polygon.append((k,-s-1))
            k=3-k-labels[s]
            s=trans[s,k]
        assert (s,k)==(start,polygon[0][0])
        firsts.append(next_v)
        while len(polygon)>3:
            i=next((j for j in range(len(polygon))
                    if polygon[j-1][0]!=polygon[(j+1)%len(polygon)][0]),None)
            if i is None:break
            polygon=polygon[i:]+polygon[:i]
            a,u=polygon[-1]; b,v=polygon[0]; c=polygon[1][0]
            t=fresh()
            add(t,u,3-a-b);add(t,v,3-b-c)
            polygon=polygon[1:-1]+[(a,t)]
        if len(polygon)==3:
            t=fresh()
            for j,(k,v) in enumerate(polygon):
                add(t,v,3-k-polygon[(j+1)%3][0])
        else:
            dual=[fresh() for _ in polygon]
            center=3-polygon[0][0]-polygon[1][0]
            for j,(k,v) in enumerate(polygon):
                add(dual[j],v,center)
                add(dual[j-1],dual[j],3-center-k)
    # Connect two networks using Q3 minus opposite vertices.
    rep=firsts[0]
    for x in firsts[1:]:
        cube={i:fresh() for i in range(1,7)}
        def remap(v,i):
            if v==rep:return cube[1<<i]
            if v==x:return cube[7^(1<<i)]
            return v
        edges=[(remap(u,i),remap(v,i),i) for u,v,i in edges]
        for i in I:
            for t in cube:
                w=t^(1<<i)
                if w>t and w in cube:add(cube[t],cube[w],i)
        rep=cube[1]
    return edges

def verify(labels,pairs,edges):
    N=defaultdict(dict)
    for u,v,i in edges:
        assert u!=v and i not in N[u] and i not in N[v]
        N[u][i]=v; N[v][i]=u
    for v in N:
        assert set(N[v])==(set(I) if v>=0 else {labels[-v-1]})
    assert {v for v in N if v<0}=={-s-1 for s in range(len(labels))}
    assert len(N)<=4*len(labels)
    seen=set(); todo=[-1]
    while todo:
        v=todo.pop()
        if v in seen:continue
        seen.add(v);todo.extend(N[v].values())
    assert seen==set(N)
    for k in I:
        for s,t in pairs[k]:
            x=-s-1;i=labels[s]
            x=N[x][i]
            while x>=0:
                i=3-k-i
                x=N[x][i]
            assert x==-t-1

def match(a):
    if not a:yield ();return
    for i in range(1,len(a)):
        for rest in match(a[1:i]+a[i+1:]):yield ((a[0],a[i]),)+rest

def main():
    counts=Counter(); rng=Random(230467)
    for d in range(2,9):
        for a in range(d+1):
            for b in range(a,d-a+1):
                c=d-a-b
                if c<b or a%2!=b%2 or b%2!=c%2:continue
                labels=[0]*a+[1]*b+[2]*c
                for pairs in product(*(match([s for s,v in enumerate(labels) if v!=k]) for k in I)):
                    verify(labels,pairs,complete(labels,pairs));counts[d]+=1
    print('Exhaustive up to relabelling hole counts:',dict(counts),sum(counts.values()))
    for _ in range(1000):
        counts=[rng.randrange(1,14)*2 for k in I]
        odd=rng.randrange(2)
        labels=sum(([k]*(counts[k]+odd) for k in I),[])
        rng.shuffle(labels)
        pairs=[]
        for k in I:
            L=[s for s,c in enumerate(labels) if c!=k]
            rng.shuffle(L)
            pairs.append(list(zip(L[::2],L[1::2])))
        verify(labels,pairs,complete(labels,pairs))
    print('Random tests 1000 passed')
if __name__=='__main__':main()
~~~

## ports_audit.py

~~~python
"""Exhaustive consistency check without SAT. Python >=3.10, standard library."""
from ports_closure import Pole,bits,Counter,permutations,combinations
from ports_gadgets import small,base,canonical,rel,counts
from ports_count import verify,system
import json

def load(name):
    return {int(k):v for k,v in json.loads((base/name).read_text()).items()}

def tables(p):
    # Encode a boundary set by A (constant), B (edge mask), C (perfect matching mask).
    pairs=list(combinations(range(6),2))
    def edge(t):return 1<<pairs.index(tuple(sorted(t)))
    def parts(w):
        return sorted((tuple(j for j,b in enumerate(w) if a==b) for a in set(w)),key=len)
    idx=[None]*15
    three=[]
    match=[]
    for i,w in enumerate(p.words):
        groups=parts(w)
        if len(groups)==2:idx[pairs.index(groups[0])]=i
        if len(groups)==3:
            three.append(i)
            match.append(sum(edge(g) for g in groups))
    assert len(set(match))==15 and p.words[0]==(0,)*6
    squares={u^v for u,v in combinations(match,2) if (u^v).bit_count()==4}
    assert len(squares)==45
    seen=set()
    reps=[]
    sym=[tuple(edge((perm[u],perm[v])) for u,v in pairs) for perm in permutations(range(6))]
    sq=[];pm=[];cov=[];unq=[];eb=[];ec=[]
    for m in range(1<<15):
        if m not in seen:
            reps.append(m)
            seen.update(p.act(m,g) for g in sym)
        q=t=c=h=b=d=0
        for r in squares:
            if r&m==r:q|=r
        for r in match:
            if r&m==r:t|=r
        for i in bits(m):
            h|=c&match[i]
            c|=match[i]
            b|=1<<idx[i]
            d|=1<<three[i]
        sq.append(q);pm.append(t);cov.append(c);unq.append(c^h);eb.append(b);ec.append(d)
    assert len(reps)==156
    # Exhaustive downward pruning after deleting a single state.
    def maximal(a,b,c):
        while True:
            x=a and bool(pm[b])
            y=b & cov[c] & (sq[b]|(pm[b] if x else 0))
            z=c
            f=unq[c]&~b
            if f:
                for j in bits(c):
                    if match[j]&f:z^=1<<j
            if (x,y,z)==(a,b,c):return (a,b,c)
            a,b,c=x,y,z
    def pointed(a,b,c):
        # Any state remaining after even one deletion cannot be an anchor.
        u,v,w=a,b,c
        if a:
            _,j,k=maximal(0,b,c)
            v&=~j;w&=~k
        for t in bits(c):
            i,j,k=maximal(a,b,c^(1<<t))
            u&=~i;v&=~j;w&=~k
            if not (u or v or w):return False
        for t in bits(b):
            i,j,k=maximal(a,b^(1<<t),c)
            u&=~i;v&=~j;w&=~k
            if not (u or v or w):return False
        return bool(u or v or w)
    raw=0
    found=set()
    for b in reps:
        for a in range(2):
            if (a and not pm[b]) or b&~(sq[b]|(pm[b] if a else 0)):continue
            for c in range(1<<15):
                if unq[c]&~b or b&~cov[c]:continue
                raw+=1
                if pointed(a,b,c):found.add(a|eb[b]|ec[c])
    print("partial symmetry, including empty",raw,"pointed",len(found))
    result=set()
    while found:
        m=found.pop()
        orbit={p.act(m,g) for g in p.sym}
        result.add(min(orbit))
        found.difference_update(orbit)
    return result

def small_tests(data):
    for n in range(2,6):
        p=Pole(n)
        assert p.shapes()==data[n]
        assert {canonical(p,g)[0] for g in small(n)}==set(data[n])
        print(n,len(p.words),len(data[n]),'verified')
    P=[8,[[0,1],[1,2],[2,3],[4,6],[5,7],[7,4],[0,4],[1,5],[2,6],[3,7]],[0,3,5,6]]
    S=[9,P[1]+[[6,8]],[0,3,5,8,8]]
    assert counts(Pole(4),P)==[2,2,0,0]
    assert counts(Pole(5),S)==[2,2,2]+[0]*7
    assert counts(Pole(2),[2,[[0,1],[0,1]],[0,1]])==[2]
    print("connected replacements verified")

def main():
    assert __debug__
    data=load("ports_min.json")
    small_tests(data)
    p=Pole(6)
    ms=tables(p)
    assert ms==set(data[6]) and len(ms)==len(data[6])==483
    bad=load('ports_cert.json')
    graphs=load('ports_graphs.json')
    assert len(bad)==190 and len(graphs)==15
    assert set(bad).isdisjoint(graphs) and set(bad)|set(graphs)<=ms
    for m,w in bad.items():verify(p,m,w)
    for m,g in graphs.items():assert rel(p,g)==m
    print("size total impossible witnesses other")
    for i in sorted({m.bit_count() for m in ms}):
        print(i,*(sum(m.bit_count()==i for m in s) for s in [ms,bad,graphs,ms-set(bad)-set(graphs)]))
    print("PASS 483 supports, 190 integer certificates, 15 verified witnesses")
if __name__=='__main__':main()
~~~

## ports_cert.json

~~~json
{"1922206": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "1922937": [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], "1947322": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], "34233214": [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0], "34258614": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], "34274870": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], "2039793": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "2039794": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "2039796": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], "12234419": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], "34257789": [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0], "34258797": [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], "34275173": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], "34275180": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], "35061301": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], "35061414": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "35061420": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], "45006150": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "45006156": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45006371": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45006374": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45006386": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45030731": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "45030742": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "210974076": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "210974181": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "12234738": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "12234740": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "12250996": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "35061605": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], "45005498": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45005688": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0], "45006690": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "45006692": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45031274": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "45067721": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45067830": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45071683": [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], "45071689": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45071809": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45071810": [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], "45083974": [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "45083980": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45084198": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45088080": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], "45268535": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45268659": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "45268662": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45792946": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "111521131": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111521145": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "111521272": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "111521311": [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "111521327": [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111525225": [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "111537516": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "111588711": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "111588717": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111588725": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "111588852": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111588911": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111588923": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "111589007": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111590884": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111605294": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111605390": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "112045420": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "112113210": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "132184920": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225287000": [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], "225558352": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "264409947": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "264411981": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "264418274": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "528689611": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "528703962": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45006817": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0], "45068140": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45068272": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45084514": [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], "45084516": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "45268845": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45268969": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "45268972": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "45531120": [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "111521615": [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], "111525833": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "111538028": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "111589199": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111589361": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111589362": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111591369": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "111591393": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111605617": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111605713": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111605716": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607619": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607622": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607649": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607650": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607745": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607746": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111607748": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111613903": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111613911": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "112046025": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "112049993": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "112062284": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "112113620": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "112115529": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "112115649": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "132185926": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132185940": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "132186049": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "132186052": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132229982": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "132230503": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "132230518": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "132230633": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "132230642": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "132230644": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132234728": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132492643": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], "132492658": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], "132754914": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132754920": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "225287002": [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "225288006": [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225288010": [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225288020": [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225288024": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225288129": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225288136": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], "225296200": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "225296320": [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225653591": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225653626": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225653717": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225653752": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "225655764": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "528690030": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "528690542": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "528704347": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "528704359": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "65777640": [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "111650767": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111667149": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "111667157": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "112191429": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132230991": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132235220": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "132493131": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132493134": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132493266": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "132755401": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "225392455": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225392462": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225392582": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225417065": [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225417157": [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225433537": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], "225433538": [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], "225654733": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "225654761": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225654762": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225678203": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225678329": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225678330": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "225694585": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "225694712": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], "258442107": [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258442199": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258442206": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258442219": [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258444245": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258444246": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258444273": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "258458475": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258458485": [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "258458489": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258458582": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258458588": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258458601": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258458616": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "258460529": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258460641": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258462577": [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], "258468705": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258468720": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "258468832": [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]}
~~~

## ports_closure.py

~~~python
"""Kempe consistency with labelled ports and states modulo all colour permutations."""
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

def norm(w):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in w)

def bits(m):
    while m:
        a = m & -m
        yield a.bit_length() - 1
        m -= a

def matchings(pts):
    if not pts:
        yield ()
    else:
        for i in range(1, len(pts)):
            for rest in matchings(pts[1:i]+pts[i+1:]):
                yield ((pts[0],pts[i]),) + rest

class Pole:
    def __init__(self, n):
        self.n = n
        self.words = w = [s for s in product(range(3), repeat=n) if norm(s)==s
                          and all((s.count(i)-n)%2==0 for i in range(3))]
        self.ind = {s:i for i,s in enumerate(w)}
        self.sym = [tuple(1 << self.index(s[i] for i in p) for s in w)
                    for p in permutations(range(n))]
        self.req = [self.demands(s) for s in w]

    def index(self, w):
        return self.ind[norm(w)]

    def demands(self,s):
        out=set()
        for a,b in combinations(range(3),2):
            opts=set()
            for mat in matchings(tuple(i for i,c in enumerate(s) if c in (a,b))):
                m=0
                for sub in range(1<<len(mat)):
                    t=list(s)
                    for j in bits(sub):
                        for i in mat[j]:
                            t[i]=a+b-t[i]
                    m |= 1<<self.index(t)
                opts.add(m)
            if 1<<self.index(s) not in opts:
                out.add(tuple(sorted(opts)))
        return sorted(out)

    def minimal(self,i):
        # Every consistent superset must contain one of the next branches.
        done=set()
        sols=set()
        def visit(m):
            if m in done or any(x&m==x for x in sols): return
            done.add(m)
            opts=None
            for k in bits(m):
                for req in self.req[k]:
                    if any(x&m==x for x in req): continue
                    candidates={x|m for x in req}
                    if opts is None or len(candidates)<len(opts):
                        opts=candidates
            if opts is None:
                sols.difference_update([x for x in sols if x&m==m])
                sols.add(m)
                return
            for v in sorted(opts,key=lambda a:(a.bit_count(),a)):visit(v)
        visit(1<<i)
        return sols,len(done)

    @staticmethod
    def act(m,g):
        return sum(g[i] for i in bits(m))

    def canonical(self,m):
        return min(self.act(m,g) for g in self.sym)

    def shapes(self,verbose=False):
        types=set()
        for i,s in enumerate(self.words):
            if min(g[i] for g in self.sym) != 1<<i: continue
            sols,c=self.minimal(i)
            if verbose:print('anchor',''.join(map(str,s)),'nodes',c, 'minima',len(sols),sorted(Counter(m.bit_count() for m in sols).items()),flush=True)
            types.update(self.canonical(m) for m in sols)
        return sorted(types,key=lambda m:(m.bit_count(),m))

if __name__=='__main__':
    # For six ports use ports_audit.py or ports_min.py.
    for n in range(2,6):
        a=Pole(n)
        t=a.shapes(True)
        print(n,len(a.words),len(t),Counter(m.bit_count() for m in t))
~~~

## ports_count.py

~~~python
"""Necessary multiplicity tests for six ports. Rational Farkas witnesses checked separately."""
from ports_closure import Pole,bits,Counter
from itertools import combinations
import json
from pathlib import Path

def system(p,m):
    # Unknowns = weights of six-active switching cubes. For C words, free nonnegative counts.
    assert p.n==6
    A,B,C=[[i for i in bits(m) if len(set(p.words[i]))==j] for j in (1,2,3)]
    cubes=sorted({t for i in A+B for r in p.req[i] for t in r if t.bit_count()==4 and t&m==t})
    columns=cubes+[1<<i for i in C]
    rows=[]
    for i in bits(m):
        rows.append(([int((c>>i)&1) for c in columns],1))
    for e in combinations(range(6),2):
        present=[i for i in B+C if {j for j,col in enumerate(p.words[i]) if col==p.words[i][e[0]]}==set(e)]
        for i in present:
            rows.append(([sum(1 for k in present if (c>>k)&1)-2*((c>>i)&1) for c in columns],0))
    return rows

def screen(p,m):
    import numpy as np
    from scipy.optimize import linprog
    from fractions import Fraction
    from math import lcm
    rows=system(p,m)
    mat=np.array([r for r,b in rows])
    b=np.array([b for r,b in rows])
    res=linprog(np.ones(len(b)), A_ub=mat.T,b_ub=np.zeros(mat.shape[1]),A_eq=[b],b_eq=[1], method="highs")
    if res.status==2:return None
    assert res.success
    y=[Fraction(float(x)).limit_denominator(1000000) for x in res.x]
    d=lcm(*(t.denominator for t in y))
    w=[int(t*d) for t in y]
    verify(p,m,w)
    return w

def verify(p,m,w):
    rows=system(p,m)
    assert len(w)==len(rows) and all(isinstance(t,int) and t>=0 for t in w)
    assert sum(t*b for t,(r,b) in zip(w,rows))>0
    assert all(sum(t*k for t,k in zip(w,col))<=0 for col in zip(*(r for r,b in rows)))

if __name__=='__main__':
    src=Path(__file__).resolve().parent
    ms=json.loads((src/'ports_min.json').read_text())['6']
    p=Pole(6)
    bad={m:y for m in ms if (y:=screen(p,m)) is not None}
    print('excluded',len(bad),Counter(m.bit_count() for m in bad))
    print('other',len(ms)-len(bad),Counter(m.bit_count() for m in ms if m not in bad))
    (src/'ports_cert.json').write_text(json.dumps(bad))
~~~

## ports_disk.py

~~~python
"""All extreme supports of the lifted six-port disk cone, via exact nonnegative elimination."""
from ports_gadgets import *
from math import gcd
from itertools import combinations

def nc(t):
    if not t:yield ()
    for i in range(1,len(t),2):
        for l in nc(t[1:i]):
            for r in nc(t[i+1:]):
                yield ((t[0],t[i]),)+l+r

def setup(p):
    cubes=set()
    for mat in nc(tuple(range(6))):
        for fix in product(range(2),repeat=3):
            if sum(fix)%2:continue
            mask=0
            for s in product(range(2),repeat=3):
                w=[0]*6
                for k,(i,j) in enumerate(mat):w[i]=s[k];w[j]=s[k]^fix[k]
                mask|=1<<p.index(w)
            assert mask.bit_count()==4
            cubes.add(mask)
    cols=sorted(cubes)+[1<<i for i,w in enumerate(p.words) if len(set(w))==3]
    assert len(cols)==35
    eqs=[]
    for e in combinations(range(6),2):
        t=[i for i in range(6) if i not in e]
        def sign(w):
            if {i for i in range(6) if w[i]==w[e[0]]}!=set(e):return 0
            return 1 if w[t[0]]==w[t[2]] else -1
        eqs.append([sum(sign(p.words[i]) for i in bits(m)) for m in cols])
    return cols,eqs

def eliminate(cols,eqs):
    n=len(cols)
    rays={1<<i:tuple(int(i==j) for j in range(n)) for i in range(n)}
    for row in eqs:
        fav={};neg={};zero={}
        for m,v in rays.items():
            d=sum(a*b for a,b in zip(row,v))
            if d==0:zero[m]=v
            elif d>0:fav[m]=(v,d)
            else:neg[m]=(v,-d)
        pool={}
        for m,r in fav.items():
            for u,t in neg.items():pool.setdefault(m|u,(r,t))
        for m in sorted(pool,key=int.bit_count):
            if any(l&m==l for l in zero):continue
            (a,b),(c,d)=pool[m]
            h=[x*d+y*b for x,y in zip(a,c)]
            g=gcd(*h)
            zero[m]=tuple(x//g for x in h)
        rays=zero
        print(len(pool),'pairs reduced to',len(rays),'rays',flush=True)
    X=set()
    for y in rays.values():
        assert all(sum(a*b for a,b in zip(row,y))==0 for row in eqs)
        x=[sum(y[i] for i,m in enumerate(cols) if m&(1<<k)) for k in range(31)]
        g=gcd(*x)
        X.add(tuple(z//g for z in x))
    return X

if __name__=='__main__':
    p=Pole(6)
    X=eliminate(*setup(p))
    ms={sum(1<<i for i,c in enumerate(x) if c) for x in X}
    print('distinct count vectors',len(X),'supports',len(ms),Counter(m.bit_count() for m in ms))
    graphs=json.loads((base/'ports_graphs.json').read_text())
    graphs.update(json.loads((base/'ports_extra.json').read_text()))
    cc={}
    for m,g in graphs.items():
        assert rel(p,g)==int(m)
        cost=g[0]+sum(i<0 for i in g[2])
        for a in p.sym:cc[p.act(int(m),a)]=cost
    gaps=set()
    keep=0
    assert len(X)==len(ms)==329
    for m in ms:
        small=m.bit_count()<=12
        done=0
        for b,cost in cc.items():
            if b&m==b and (not small or cost<=6):done|=b
        if small:assert done==m
        left=m
        for u in ms:
            if u!=m and m&u==u:left&=~u
        if left:
            keep+=1
            if done!=m:gaps.add(p.canonical(m))
    print('essential supports',keep,'remaining shapes',len(gaps),Counter(m.bit_count() for m in gaps))
    assert keep==208 and len(gaps)==22
    assert [m for m in gaps if m.bit_count()<=13]==[0x20abe27]
    print("PASS disk supports of size <=12 covered for all anchors, <=6 internal points")
    (base/'ports_disk_vectors.json').write_text(json.dumps(sorted(X)))
~~~

## ports_disk_vectors.json

~~~json
[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 2, 1, 0, 1, 2, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 1, 0, 2, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 2, 0, 0, 1, 2, 1, 1, 2, 2, 0, 2, 2, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 2, 3, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 1, 2], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 2, 0, 2, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 0, 0, 2, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 2, 3, 2, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 2, 1, 0, 2, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 0, 2, 1, 1, 1, 0, 1, 2, 2, 1, 1, 3, 1, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 1, 1, 1, 1, 0, 2, 1], [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 2, 2, 0, 1, 0, 1, 0, 0, 2, 1], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2], [0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 2, 2, 0, 0, 2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 3, 2, 2, 0, 0, 1, 2, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 2, 1, 1, 2, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [0, 0, 1, 1, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 1, 1, 1], [0, 0, 1, 1, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 2, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 0, 1, 1, 2, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 1, 0], [0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0], [0, 0, 1, 2, 0, 1, 1, 1, 0, 1, 2, 1, 0, 2, 2, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 0, 0, 1, 2], [0, 0, 1, 2, 1, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 2, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 2, 1, 2, 0, 0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 1, 0, 0, 0, 1, 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 2, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 2, 0, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 1, 1, 1, 1, 0, 1, 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 1, 2, 2, 0, 1, 2, 1, 1, 2, 2, 2, 2, 0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2], [0, 0, 2, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 1, 2, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 2, 1, 1, 0, 0, 1, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 2, 2, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 2, 1, 0, 1, 0, 0, 0, 1, 2], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 1, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 3, 2, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 2, 2], [0, 1, 0, 0, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 2, 0, 1, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, 1, 2, 0, 1, 1, 1], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 1, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 0, 1], [0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1], [0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 0, 1, 2, 0, 0, 2, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2, 1], [0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 2, 0, 1, 0, 1, 0, 2, 2, 0, 1, 1, 2, 0, 0], [0, 1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 2, 0, 1], [0, 1, 1, 0, 1, 2, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 2, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2], [0, 1, 1, 0, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 1], [0, 1, 1, 0, 2, 1, 0, 1, 0, 1, 2, 3, 1, 0, 2, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 1, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 0, 0, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 1, 1, 3, 1, 1, 0, 0, 0, 0, 1, 2, 2], [0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 1, 1, 1, 1, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 2, 0, 0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 1, 1, 3, 1, 0, 0, 1, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 1, 2], [0, 1, 1, 1, 2, 2, 0, 1, 0, 1, 2, 2, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 1, 1, 2, 0, 1, 0, 1, 0, 1, 2, 2, 0, 1, 1, 1, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2], [0, 1, 1, 2, 1, 2, 0, 1, 0, 1, 2, 1, 0, 2, 1, 1, 0, 0, 2, 1, 2, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 2, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 2, 1, 0, 0, 1, 1, 0, 1], [0, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 2, 0, 1, 1, 2, 1, 0, 0, 1, 2, 2, 1, 2, 0, 0, 2, 0, 1, 1, 2, 2, 2, 1, 0, 0, 0, 1, 0, 2], [0, 1, 2, 0, 2, 2, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 2, 0, 1], [0, 1, 2, 0, 2, 2, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1], [0, 1, 2, 0, 2, 2, 1, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 2, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 3, 1, 2, 0, 0, 0, 0, 0, 1, 1], [0, 1, 2, 1, 2, 3, 1, 0, 0, 2, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 1, 2, 2, 0, 2, 1, 0, 0, 2, 2, 1, 0, 1, 1, 1, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 0, 0, 1, 2], [0, 1, 2, 2, 2, 2, 1, 2, 0, 0, 2, 1, 1, 2, 1, 0, 0, 1, 0, 1, 1, 2, 0, 2, 1, 0, 0, 0, 2, 0, 1], [0, 1, 3, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1], [0, 1, 3, 1, 2, 2, 1, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 2, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 2, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1], [0, 2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 1, 1, 0, 0], [0, 2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 2, 1, 0, 0, 1, 2, 2, 0, 0, 2, 2, 0, 1, 2, 0, 0, 2, 1, 0, 2, 1, 1, 1, 0, 2, 0, 0, 1, 0, 2], [0, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1], [0, 2, 1, 0, 0, 1, 2, 2, 2, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 2, 1, 0, 1, 2, 1, 1, 0, 0, 1, 2, 1, 2, 2, 0, 0, 2, 2, 2, 2, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1], [0, 2, 1, 1, 0, 2, 2, 2, 0, 0, 2, 1, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1, 0, 2, 0, 0, 2, 0, 2], [0, 2, 1, 1, 1, 1, 0, 2, 0, 0, 2, 2, 0, 1, 1, 0, 0, 1, 1, 1, 2, 2, 0, 1, 0, 1, 0, 0, 1, 1, 1], [0, 2, 2, 0, 0, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [0, 2, 2, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0], [0, 2, 2, 1, 0, 1, 2, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1, 0, 0, 2, 2, 1, 2, 0, 2, 0, 0, 1, 0, 2], [0, 2, 2, 1, 1, 2, 0, 0, 1, 2, 1, 2, 1, 1, 1, 1, 0, 0, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 1, 1], [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 0], [1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 2, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2], [1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 1, 2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1], [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 2, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0, 2, 2, 0, 0, 1, 1, 1, 2, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 1, 1, 0], [1, 0, 1, 1, 2, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1], [1, 0, 1, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 1, 2, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2], [1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 2, 0, 1, 1, 2, 0, 0], [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 2, 2], [1, 1, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 1, 2], [1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 0], [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1], [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 1, 2, 2, 0, 1, 1, 1, 0, 0], [1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1], [1, 1, 1, 0, 2, 1, 1, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 1, 2, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2], [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 0], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 1, 2, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 0, 1, 1, 2, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [1, 1, 1, 1, 1, 2, 1, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2], [1, 1, 1, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 2, 2, 1, 1, 0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 2, 1, 0, 1, 1, 1, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 0, 0, 1, 2], [1, 1, 1, 2, 1, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [1, 1, 2, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 1, 2, 2, 1, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [1, 2, 1, 1, 0, 1, 2, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0, 0, 1, 0, 2], [1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1, 1, 1, 2, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1], [2, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0], [2, 0, 0, 1, 1, 0, 1, 1, 2, 1, 0, 0, 1, 1, 1, 2, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [2, 0, 1, 2, 2, 1, 1, 1, 0, 1, 2, 1, 2, 2, 2, 2, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2], [2, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], [2, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 0, 0], [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0], [2, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 0], [2, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2], [2, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 2, 0, 1, 1, 2, 0, 0], [2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1], [2, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 2, 0, 1, 1, 1, 0, 0], [2, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [2, 1, 1, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [2, 1, 1, 2, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 2, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2], [2, 1, 1, 2, 2, 1, 0, 1, 0, 1, 2, 2, 2, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2], [2, 1, 2, 2, 2, 2, 1, 0, 0, 2, 2, 1, 2, 1, 1, 1, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2], [2, 2, 1, 0, 2, 1, 2, 2, 0, 0, 2, 2, 2, 1, 2, 0, 0, 2, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2], [2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2], [2, 2, 1, 1, 2, 2, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0, 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 0, 0, 2, 0, 2], [2, 2, 2, 1, 2, 1, 2, 2, 0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 0, 2], [3, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 0, 0], [3, 1, 0, 1, 1, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0], [3, 1, 1, 2, 2, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 1, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2], [3, 2, 1, 1, 2, 1, 2, 2, 0, 0, 2, 1, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2]]
~~~

## ports_extra.json

~~~json
{"44981114": [12, [[0, 5], [1, 6], [0, 7], [2, 7], [2, 8], [3, 8], [1, 9], [3, 9], [4, 9], [4, 10], [5, 10], [6, 10], [0, 11], [4, 11], [8, 11]], [1, 6, 3, 7, 5, 2]]}
~~~

## ports_gadgets.py

~~~python
"""Generate actual six-port witnesses. Read graph6 from nauty geng for optional expansion."""
from ports_closure import Pole, Counter, bits, permutations, product, norm
from functools import lru_cache
from pathlib import Path
import json
import sys

base=Path(__file__).resolve().parent
# A graph is [n, list of internal edge pairs, list of boundary endpoints].
# A negative boundary vertex stands for a free edge appearing twice.
def counts(p,g):
    n,edges,ports=g
    assert len(ports)==p.n
    assert all(0<=v<n and 0<=u<n and v!=u for u,v in edges)
    assert all(x<n for x in ports)
    assert all(c==2 for x,c in Counter(ports).items() if x<0)
    used=[0]*n
    deg=Counter(ports)
    for u,v in edges:deg.update((u,v))
    assert all(deg[v]==3 for v in range(n))
    out=[0]*len(p.words)
    for k,word in enumerate(p.words):
        fixed={}
        used[:]=[0]*n
        for v,c in zip(ports,word):
            if v<0:
                if fixed.setdefault(v,c)!=c: break
            else:
                if used[v]&(1<<c):break
                used[v]|=1<<c
        else:
            def visit(idx):
                if idx==len(edges):return 1
                key=None
                for j in range(idx,len(edges)):
                    u,v=edges[j]
                    d=7&~(used[u]|used[v])
                    if d==0:return 0
                    if key is None or d.bit_count()<key[0]:key=(d.bit_count(),j,d)
                    if key[0]==1:break
                _,j,d=key
                u,v=edges[j]
                edges[idx],edges[j]=edges[j],edges[idx]
                total=0
                for c in bits(d):
                    used[u]|=1<<c
                    used[v]|=1<<c
                    total+=visit(idx+1)
                    used[u]^=1<<c
                    used[v]^=1<<c
                edges[idx],edges[j]=edges[j],edges[idx]
                return total
            out[k]=visit(0)
    return out

def rel(p,g):
    return sum(1<<i for i,c in enumerate(counts(p,g)) if c)

def small(n):
    if n==2:yield [0,[],[-1,-1]]
    if n==3:yield [1,[],[0,0,0]]
    if n==4:
        yield [0,[],[-1,-1,-2,-2]]
        yield [2,[[0,1]],[0,0,1,1]]
    if n==5:
        yield [1,[],[0,0,0,-1,-1]]
        yield [3,[[0,1],[1,2]],[0,0,1,2,2]]
        yield [5,[[i,(i+1)%5] for i in range(5)],list(range(5))]
    if n==6:
        yield [0,[],[-1,-1,-2,-2,-3,-3]]
        yield [2,[[0,1]],[0,0,1,1,-1,-1]]
        yield [2,[],[0,0,0,1,1,1]]

def canonical(p,g):
    r=rel(p,g)
    m,j=min((p.act(r,a),j) for j,a in enumerate(p.sym))
    perm=list(permutations(range(p.n)))[j]
    return m,[g[0],g[1],[g[2][i] for i in perm]]

def readgraph(line):
    n=ord(line[0])-63
    assert n<=62
    pairs=[(i,j) for j in range(n) for i in range(j)]
    seq=''.join(format(ord(c)-63,'06b') for c in line[1:].strip())
    edges=[list(e) for e,b in zip(pairs,seq) if b=='1']
    deg=Counter(v for e in edges for v in e)
    return [n,edges,[i for i in range(n) for j in range(3-deg[i])]]

def generate():
    p=Pole(6)
    wanted=set(json.loads((base/'ports_min.json').read_text())['6'])
    reps={}
    for m in wanted:
        for i,a in enumerate(p.sym):
            reps.setdefault(p.act(m,a),(m,i))
    perms=list(permutations(range(6)))
    found={}
    def add(g):
        r=rel(p,g)
        if r not in reps:return
        m,j=reps[r]
        if m in found and found[m][0]<=g[0]:return
        perm=perms[j]
        gc=[g[0],g[1],[g[2][perm.index(i)] for i in range(6)]]
        assert rel(p,gc)==m
        found[m]=gc
        print('witness',len(found),hex(m),m.bit_count(),g[0],flush=True)
    for g in small(6):add(g)
    for line in sys.stdin:
        if line.strip():add(readgraph(line))
    (base/'ports_graphs.json').write_text(json.dumps(found))
if __name__=='__main__':generate()
~~~

## ports_graphs.json

~~~json
{"451": [0, [], [-1, -1, -2, -2, -3, -3]], "870": [2, [[0, 1]], [-1, -1, 0, 1, 1, 0]], "100861440": [2, [], [0, 1, 1, 1, 0, 0]], "210929152": [4, [[0, 3], [1, 3], [2, 3]], [0, 1, 2, 2, 1, 0]], "111456": [4, [[0, 2], [0, 3], [1, 3]], [0, 2, 2, 1, 1, 3]], "34973224": [6, [[0, 3], [0, 4], [1, 4], [1, 5], [2, 5], [3, 5]], [0, 3, 2, 2, 1, 4]], "34233893": [6, [[0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5]], [0, 5, 3, 4, 1, 2]], "35044902": [8, [[0, 4], [1, 5], [2, 5], [0, 6], [1, 6], [3, 6], [2, 7], [3, 7], [4, 7]], [5, 3, 2, 1, 0, 4]], "45026627": [8, [[0, 4], [1, 4], [0, 5], [2, 5], [1, 6], [3, 6], [2, 7], [3, 7], [4, 7]], [0, 1, 6, 3, 5, 2]], "34233020": [8, [[0, 3], [1, 4], [2, 5], [0, 6], [1, 6], [2, 6], [3, 7], [4, 7], [5, 7]], [0, 3, 4, 5, 1, 2]], "112113170": [10, [[0, 5], [1, 6], [2, 6], [0, 7], [1, 7], [3, 7], [2, 8], [4, 8], [5, 8], [3, 9], [4, 9], [6, 9]], [1, 0, 2, 4, 5, 3]], "210976604": [10, [[0, 5], [1, 6], [2, 6], [1, 7], [3, 7], [4, 7], [0, 8], [2, 8], [3, 8], [4, 9], [5, 9], [6, 9]], [5, 0, 2, 3, 1, 4]], "133803360": [10, [[0, 4], [1, 5], [0, 6], [2, 6], [1, 7], [3, 7], [1, 8], [2, 8], [4, 8], [0, 9], [3, 9], [5, 9]], [4, 2, 6, 5, 3, 7]], "35044220": [10, [[0, 4], [1, 5], [0, 6], [2, 6], [2, 7], [3, 7], [1, 8], [3, 8], [4, 8], [0, 9], [5, 9], [7, 9]], [5, 1, 4, 3, 2, 6]], "44981574": [10, [[0, 4], [0, 5], [1, 5], [1, 6], [2, 6], [2, 7], [3, 7], [3, 8], [4, 8], [0, 9], [3, 9], [6, 9]], [1, 2, 7, 4, 5, 8]]}
~~~

## ports_min.json

~~~json
{"2": [1], "3": [1], "4": [3, 6], "5": [7, 30, 236], "6": [451, 870, 100861440, 111456, 210929152, 34278945, 34973224, 35065378, 931235072, 34233893, 34233900, 45288769, 931235584, 1922206, 1922396, 34233020, 112899584, 210974048, 1947193, 12234289, 34258471, 35044902, 35044908, 45026627, 45026630, 210974560, 264409921, 1922937, 1947322, 34233214, 34258614, 34258916, 34274870, 35045220, 44981574, 45006148, 45006370, 45027170, 45268529, 45792816, 111520938, 111588883, 112113170, 210974054, 211236200, 264410945, 264475457, 264487748, 264995664, 528679875, 931235132, 931235237, 2039793, 2039794, 2039796, 2056052, 12234419, 12234428, 34257789, 34257916, 34258797, 34275173, 34275180, 35044220, 35061301, 35061414, 35061420, 35594224, 44982114, 45006150, 45006156, 45006371, 45006374, 45006386, 45030731, 45030742, 45071684, 45071906, 45083969, 45268664, 45268833, 45817712, 111521129, 111589018, 111589320, 111605270, 111611846, 112113480, 112113600, 112637447, 112653830, 132230497, 132230512, 132754784, 210974076, 210974181, 225550145, 225653616, 264418145, 528679387, 528712538, 528712550, 12234738, 12234740, 12250996, 12251000, 35061605, 45005498, 45005688, 45006690, 45006692, 45031274, 45067128, 45067721, 45067830, 45071683, 45071689, 45071809, 45071810, 45071824, 45083974, 45083980, 45084198, 45088080, 45268535, 45268659, 45268662, 45268962, 45612368, 45792946, 45817182, 45854576, 65715056, 65716064, 65777504, 111520958, 111521131, 111521145, 111521260, 111521272, 111521311, 111521327, 111521641, 111521740, 111524818, 111525225, 111525403, 111537516, 111537528, 111537694, 111588711, 111588717, 111588725, 111588852, 111588911, 111588923, 111589007, 111589209, 111589221, 111590884, 111605294, 111605390, 111605608, 112045420, 112113210, 112115524, 112129888, 112569871, 112637285, 112637920, 112654176, 112654272, 112658375, 132184920, 132231009, 132755265, 132755296, 133279073, 133279088, 133803360, 210976604, 211236700, 211238744, 211500516, 225287000, 225288128, 225558352, 225654609, 225654640, 225656672, 243764602, 243764707, 243768682, 243768696, 244288994, 258444105, 258444108, 258446149, 258446156, 258448196, 258458437, 258462532, 264409947, 264410073, 264410074, 264411981, 264418274, 264418276, 264434532, 528689611, 528690010, 528690522, 528703962, 45005692, 45006697, 45006817, 45006832, 45023073, 45023088, 45068140, 45068272, 45084514, 45084516, 45084528, 45268845, 45268969, 45268972, 45531120, 45547376, 45592560, 45854270, 111521615, 111525354, 111525707, 111525833, 111525848, 111537998, 111538028, 111589199, 111589361, 111589362, 111591239, 111591243, 111591267, 111591366, 111591369, 111591378, 111591393, 111591394, 111605579, 111605582, 111605617, 111605618, 111605713, 111605714, 111605716, 111607619, 111607622, 111607649, 111607650, 111607745, 111607746, 111607748, 111613903, 111613911, 112046025, 112049993, 112062284, 112113620, 112115529, 112115649, 112375165, 132184921, 132185923, 132185926, 132185940, 132186049, 132186050, 132186052, 132229982, 132230503, 132230518, 132230629, 132230630, 132230633, 132230642, 132230644, 132231004, 132231109, 132234722, 132234728, 132247010, 132492643, 132492658, 132754790, 132754914, 132754916, 132754920, 132771656, 133016930, 133233496, 133234624, 210992981, 225287002, 225288003, 225288006, 225288010, 225288020, 225288024, 225288040, 225288129, 225288130, 225288136, 225296196, 225296200, 225296320, 225419200, 225653591, 225653598, 225653626, 225653628, 225653717, 225653721, 225653722, 225653752, 225654636, 225655764, 225679217, 225680241, 244566987, 258417502, 258419534, 258419555, 258419570, 258423622, 258437958, 258444148, 258446200, 258446305, 258458596, 258966377, 258984800, 259228526, 259230541, 259244886, 259244916, 259251012, 259507017, 259509057, 264409981, 264420306, 264428404, 264479591, 264479687, 264680432, 264733531, 264733643, 264733658, 264743888, 264758224, 264760144, 264760256, 528690030, 528690542, 528704347, 528704359, 65777640, 111650767, 111650775, 111667149, 111667157, 112191429, 112715717, 132230991, 132235079, 132235083, 132235218, 132235220, 132247367, 132247374, 132247382, 132247522, 132493131, 132493134, 132493266, 132497226, 132497234, 132509514, 132755401, 133234502, 133279086, 225279811, 225279938, 225312577, 225392455, 225392462, 225392582, 225417061, 225417065, 225417068, 225417157, 225425345, 225425346, 225433537, 225433538, 225654733, 225654761, 225654762, 225670987, 225670998, 225671018, 225671114, 225671122, 225678203, 225678205, 225678329, 225678330, 225680246, 225687497, 225694585, 225694712, 225696628, 243771351, 258442079, 258442095, 258442103, 258442107, 258442191, 258442199, 258442206, 258442219, 258442227, 258442234, 258444147, 258444245, 258444246, 258444273, 258446198, 258450270, 258450279, 258450286, 258450294, 258450298, 258450375, 258450387, 258450403, 258452344, 258452464, 258458475, 258458485, 258458489, 258458582, 258458588, 258458601, 258458616, 258460502, 258460515, 258460529, 258460614, 258460641, 258462577, 258466665, 258466680, 258466800, 258468705, 258468720, 258468832, 258470768, 258472800, 258982755, 259228623, 259240905, 259248979, 259507160, 264428410, 264479611, 264479710, 264733551, 66301806, 132184573, 132360143, 132622279, 133233148]}
~~~

## ports_min.py

~~~python
"""Enumerate all pointed inclusion-minimal Kempe-consistent sets modulo port relabelling."""
from ports_closure import Pole, bits, Counter
from pysat.solvers import Solver
import json
from pathlib import Path

def core(p,m):
    old=None
    while m!=old:
        old=m
        for i in bits(old):
            if any(not any(t&m==t for t in r) for r in p.req[i]):
                m ^= 1<<i
    return m

def minimal_anchors(p,m):
    assert core(p,m)==m
    a=m
    for i in bits(m):
        a &= ~core(p,m^(1<<i))
        if not a:break
    return a

def cover(p):
    n=len(p.words)
    seen={}
    reps={i for i in range(n) if min(g[i] for g in p.sym)==1<<i}
    with Solver(name='g4') as solver:
        j=n*2
        solver.add_clause([n+i+1 for i in sorted(reps)])
        for i in range(n):
            solver.add_clause([-(n+i+1),i+1])
            if i not in reps:solver.add_clause([-(n+i+1)])
            for r in p.req[i]:
                ws=[]
                for t in r:
                    j+=1
                    ws.append(j)
                    for k in bits(t):
                        solver.add_clause([-j,k+1])
                solver.add_clause([-(i+1)]+ws)
        while solver.solve():
            model=solver.get_model()
            m=sum(1<<i for i in range(n) if model[i]>0)
            i=next(i for i in range(n) if model[n+i]>0)
            assert core(p,m)==m
            for k in bits(m):
                if k!=i and (m>>k)&1:
                    r=core(p,m^(1<<k))
                    if r&(1<<i):m=r
            assert minimal_anchors(p,m)&(1<<i)
            m=p.canonical(m)
            assert m not in seen
            anchor=minimal_anchors(p,m)
            seen[m]=anchor
            blocked=set()
            for g in p.sym:
                b=p.act(m,g)
                for k in bits(p.act(anchor,g)):
                    if k not in reps or (b,k) in blocked:continue
                    blocked.add((b,k))
                    solver.add_clause([-(n+k+1)]+[-(a+1) for a in bits(b) if a!=k])
            if len(seen)%100==0:print('count',len(seen), flush=True)
    return sorted(seen,key=lambda x:(x.bit_count(),x))

if __name__=='__main__':
    data={}
    for n in range(2,7):
        p=Pole(n)
        ms=cover(p)
        data[n]=ms
        print(n,len(p.words),len(ms),Counter(m.bit_count() for m in ms),flush=True)
        if n<6:assert ms==p.shapes()
    with open(Path(__file__).with_name("ports_min.json"),"w") as f:json.dump(data,f)
~~~

## ports_pool.py

~~~python
"""Optional search for witnesses lying inside the pointed disk supports."""
from ports_gadgets import *
p=Pole(6)
X=json.loads((base/'ports_disk_vectors.json').read_text())
ms={sum(1<<i for i,c in enumerate(x) if c) for x in X}
def minac(m):
    covered=0
    for u in ms:
        if u!=m and m&u==u:covered|=u
    return m&~covered
def gaps(graphs):
    cc={p.act(int(m),a):g[0]for m,g in graphs.items()for a in p.sym}
    tot={}
    for m in ms:
        if not minac(m):continue
        d=m
        for b in cc:
            if b&m==b:d&=~b
        if d:
            u,v=min((p.act(m,g),p.act(d,g)) for g in p.sym)
            tot[u]=v
    return tot
def main():
    graphs=json.loads((base/'ports_graphs.json').read_text())
    need=gaps(graphs)
    possible={}
    for m,d in need.items():
        for k in bits(d):
            for a in p.sym:
                i=a[k].bit_length()-1
                possible.setdefault(i,set()).add(p.act(m,a))
    perms=list(permutations(range(6)))
    seen=set()
    found={}
    for line in sys.stdin:
        if not line.strip():continue
        g=readgraph(line)
        r=rel(p,g)
        if r in seen or r.bit_count()>20 or not r:continue
        seen.add(r)
        if not any(r&u==r for i in bits(r) for u in possible.get(i,())):continue
        m,j=min((p.act(r,a),j) for j,a in enumerate(p.sym))
        if m in found:continue
        gc=[g[0],g[1],[g[2][i] for i in perms[j]]]
        assert rel(p,gc)==m
        found[m]=gc
        print('new',g[0],hex(m),m.bit_count(),flush=True)
    left=gaps({**graphs,**found})
    print('left',len(left),sorted((m.bit_count(),hex(m),hex(k))for m,k in left.items()))
    (base/'ports_extra.json').write_text(json.dumps(found))
if __name__=='__main__':main()
~~~

## ports_replay.py

~~~python
"""Replay local proof checks in a private copy. No search or optional dependency by default."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, sys, shutil, json

base=Path(__file__).resolve().parent

def run():
    with TemporaryDirectory(prefix='p0_ports_') as tmp:
        for pattern in ['ports_*.py','ports_*.json','portorbit_*.py']:
            for file in base.glob(pattern):shutil.copy2(file,Path(tmp)/file.name)
        def execute(name,*args):
            print('>>>',name,*args,flush=True)
            subprocess.run([sys.executable,'-X','utf8',name,*args],check=True,cwd=tmp)
        if '--generate' in sys.argv:
            execute('ports_min.py')
            assert json.loads((base/'ports_min.json').read_text())==json.loads((Path(tmp)/'ports_min.json').read_text())
            execute('ports_count.py')
            assert set(json.loads((base/'ports_cert.json').read_text()))==set(json.loads((Path(tmp)/'ports_cert.json').read_text()))
        execute('ports_audit.py')
        execute('ports_disk.py')
        assert json.loads((base/'ports_disk_vectors.json').read_text())==json.loads((Path(tmp)/'ports_disk_vectors.json').read_text())
        if '--examples' in sys.argv:
            for opt in ((),('--large',),('--bare',)):execute('ports_fixed.py',*opt)
            execute('portorbit_realize.py')
            execute('portorbit_example.py')
    print('PASS',sys.version.split()[0],sys.argv[1:])
if __name__=='__main__':
    assert __debug__
    run()
~~~

## ports_replay.log

~~~text
>>> ports_min.py
2 1 1 Counter({1: 1})
3 1 1 Counter({1: 1})
4 4 2 Counter({2: 2})
5 10 3 Counter({3: 1, 4: 1, 5: 1})
count 100
count 200
count 300
count 400
6 31 483 Counter({17: 153, 18: 112, 16: 111, 15: 50, 14: 25, 13: 9, 12: 5, 19: 5, 11: 4, 10: 3, 6: 2, 8: 2, 5: 1, 9: 1})
>>> ports_count.py
excluded 190 Counter({17: 68, 16: 50, 18: 46, 15: 20, 14: 5, 12: 1})
other 293 Counter({17: 85, 18: 66, 16: 61, 15: 30, 14: 20, 13: 9, 19: 5, 11: 4, 12: 4, 10: 3, 6: 2, 8: 2, 5: 1, 9: 1})
>>> ports_audit.py
2 1 1 verified
3 1 1 verified
4 4 2 verified
5 10 3 verified
connected replacements verified
partial symmetry, including empty 244919 pointed 1164
size total impossible witnesses other
5 1 0 1 0
6 2 0 2 0
8 2 0 2 0
9 1 0 0 1
10 3 0 1 2
11 4 0 1 3
12 5 1 1 3
13 9 0 2 7
14 25 5 2 18
15 50 20 1 29
16 111 50 2 59
17 153 68 0 85
18 112 46 0 66
19 5 0 0 5
PASS 483 supports, 190 integer certificates, 15 verified witnesses
>>> ports_disk.py
12 pairs reduced to 39 rays
16 pairs reduced to 45 rays
16 pairs reduced to 51 rays
18 pairs reduced to 58 rays
18 pairs reduced to 65 rays
122 pairs reduced to 101 rays
430 pairs reduced to 180 rays
1932 pairs reduced to 181 rays
0 pairs reduced to 181 rays
2911 pairs reduced to 334 rays
5512 pairs reduced to 329 rays
0 pairs reduced to 329 rays
0 pairs reduced to 329 rays
0 pairs reduced to 329 rays
0 pairs reduced to 329 rays
distinct count vectors 329 supports 329 Counter({18: 56, 17: 53, 20: 40, 16: 36, 15: 24, 13: 21, 14: 16, 6: 15, 8: 14, 10: 12, 19: 12, 21: 12, 12: 6, 5: 5, 23: 4, 22: 2, 11: 1})
essential supports 208 remaining shapes 22 Counter({17: 5, 18: 5, 14: 4, 16: 3, 15: 2, 13: 1, 20: 1, 19: 1})
PASS disk supports of size <=12 covered for all anchors, <=6 internal points
PASS 3.11.1 ['--generate']
~~~
