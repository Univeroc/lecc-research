# 普通两口可异色时，五种列表禁格的实边下界

2027-01-01 · 原任务为 [U₃ 二口严格缩图](LECC_U3_PRIOR.md)。本稿含手证、有限计算和局部 Lean 核验，未经独立同行审查。

**结论。** 不限总色数。设 $K$ 连通、有限、无自环，可有平行边。在两个指定基点各加一条悬边，可以同点，另有缺度也允许。要求增广图次三度，且有普通三边染色使两悬边异色。内部每条边给任意三元表。记 $D(x,y)$ 为左右端固定取真色 $x,y$ 后不能以**同一份内部列表染色**同时延拓。允许任意新色名。同点时同色对自动被禁。

若内点数 $n\le10$ **或**内边数 $m\le13$，则整个禁对关系 $D$ 满足下列至少一项。

* 所有禁对都在对角线上。
* 所有禁对都在同一行。
* 所有禁对都在同一列。

因此所求 F、C、X 片至少需要 **11 个内点、14 条内边**。没有找到实际见证，也没有排除所有更大的片。这个下界限制了一份强制传递块加一份小片实现交换的办法。

**短根推论。** 连通普通三边可染、二度根两表长二、其余表长三的 $U_3$ 坏图至少有 **12 个顶点、16 条实边**。证明见[第 7 节](#root)。没有由此推出任意三正则图或一般 LECC。

在线检查　两组端色共用预先给定的静态表，论证需要读取完整颜色支撑。  
核定向检查　普通行来自给定三边染色或显式补全，列表部分用多项式和匹配，不假定核完美定向。  
DP 检查　同色合并、支撑和两个端口始终使用一致色名，逐邻接任意对应不能作上述读回。

## 1　为什么要检验五种形状

每行中的不同字母代表互异的真色。只要求所列各格都禁，可以还有别的禁格。

| 代号 | 指定禁格 |
| --- | --- |
| F | $(b,a),(a,c)$ |
| C | $(b,b),(a,c)$ |
| X | $(b,c),(a,d)$ |
| R | $(a,b),(b,a)$ |
| T | $(a,a),(a,b),(b,b)$ |

称开头的三选一结论为形状条件。它等价于五型全无。确实，任取两个行列均异的禁格，其中至少一个异名。按两个有序对的重名方式，分别落入 F、C、X、R 之一。若都没有这四型，任取异名禁格 $(a,b)$，则所有禁格都在第 $a$ 行或第 $b$ 列。若行、列各有另一格，这两格的行列均异，因此它们只能分别为 $(a,a),(b,b)$，给出 T。反向直接逐型检查。

初步论证遗漏了 T。仅仅排除前四型时，三个 T 格本身就满足“两独立格只能同为对角格”。本稿把 T 单列，连同前四型重新检查。Lean 的 `shape_iff` 验证了上述等价。

[A 稿 §7.16](../A53/P0_FIRST_OBSTRUCTION.md#L610-L711) 的一般判据允许不含反向对的匹配，也要求非平凡单星大小至多二。本稿在所述有限范围排除了某些匹配，形状条件本身没有规定单星长度。Bip6 只有普通同行见证，不能用于这里。若基点重合，只要有一个异名禁格，所有对角格中另取一个新名就得到 C，因此程序在这种基点上只需查一个固定异名对。

## 2　补全与最高次系数

固定一份普通异色见证，把两悬边的普通行改名为 1 和 2。增广后只计原顶点，令第 $i$ 行还缺 $d_i$ 个位置。按内边每行占两个位置计数，

$$d_i\equiv n-[i=1\ \text{或}\ 2]\pmod2.$$

同一行的不同缺位总在不同点。可以选两个缺位以实边接上。每条新边的表用与旧表、目标端色及其他新表互不相交的三个私有色。旧禁格保持，因为任何新解都限制成旧解。下文只需要禁格的单向保持。

* 奇数 $n$ 时，各行缺位两两配完，仅剩一个第 3 行缺位。
* 偶数 $n$ 时，各留一个第 1、2 行缺位，其余配完。用一个新内点同时接该两位，剩该点第 3 行缺位。

把两悬边的自由端与第 3 行缺位一起引到新点 $v$，得到连通、普通三边可染的三正则多重母图 $G$。要检验的饱和片为 $G-v$。母图阶数为 $n+1$ 或 $n+2$。因而 $n\le9$ 的原问题由母图阶数至多 10 的检验覆盖。每个普通三边可染三正则图没有桥，因为单色边集都是完美匹配，任一边属于与另一色组成的交替圈。因此 $G-v$ 连通。

这里用主线给出的线性系数检验。为便于单独复算，写出证明所需的最低限度。给两指定口放变量 $X,Y$，在 $G-v$ 的每个点取该点所有关联变量的 Vandermonde，第三口暂不放。积记为 $P$，内边变量为 $t_e$。若有 $m$ 条内边，则 $\deg P=2m+1$。以各真色为独立有理函数变量，对每条内边模其三个表色为根的首一三次式，取余式中 $\prod t_e^2$ 的系数，得

$$Q=A_X X+A_Y Y+\sum_e B_e s_e,\qquad
s_e=\sum_{c\in L_e} c.$$

只有一次降幂可能贡献到该项。若指定端色不能延拓，$P$ 在整个内边直积格上消失，由逐元插值 $Q$ 也消失。把所有内表先取成 $\{-1,0,1\}$，两口都给 1。饱和片的三个普通缺位必三色互异，因为内点数为奇数，三行缺位数都是奇数。同点不能同色的情形也包括在内。因此 $A_X+A_Y=0$。五型中各有两组端色的差在形式色名上不同，于是同表失败迫使 $A_X=0$。

程序 `leading` 把第三口补变量 $Z$，提取完整星积的 $X^1Y^0Z^2\prod t_e^2$ 系数，即上面的 $A_X$，局部排序最多改变总符号。所有星都要按 $0,1,2$ 排列幂次，内边两端幂次之和为 2。程序另以 `taut` 固定母图一点的三行次序，枚举普通三边染色，累加各星的排列符号乘积。逐根核对两数绝对值相等。删支只依赖直接提取的 $A_X$。

## 3　两条不依赖总色数的结构归约

本节操作只用于母图至多十点的饱和片。在按内点数归纳时，删去两个基点或两个平行边端点后留下的内片严格更小。两次删点都保留普通异行。归约先对任意满足形状条件的内片成立，不以已经解决一般 $U_3$ 为前提。

### 3.1　指定口的一对平行边

设右口基点 $t$ 以双边连 $v'$，余下一臂 $e$ 从 $v'$ 接入剩片。另一基点不可能就是 $v'$，否则该连通片只有双边且普通只能同行。普通异色见证把 $e$ 与右口染同色。删 $t,v'$ 后右口移到 $e$ 的另一端，仍有异行见证，剩片连通。

令 $A=L_e$，双边表为 $P,Q$。给右口用 $y$ 后，$e$ 可取的色为

$$
T(y)=
\begin{cases}
(A\setminus P)\cup (A\cap\{y\})&P=Q,\ y\in P,\\
A&\text{其他情形}.
\end{cases}
$$

因为给 $e$ 用 $z$ 后，双边各避 $y,z$。失败只能是两张剩表都为同一个单点，即两张原表相同且含有两个不同的 $y,z$。每个 $T(y)$ 非空，且若两个不同的 $y$ 都得到单点，则 $A=P=Q$，这两次都是原色输出。确实，若 $A\setminus P$ 有一个元素，$P\setminus A$ 也恰有一个，只有这一种输入能得到单点。

外禁对 $(x,y)$ 要求所有 $z\in T(y)$ 在内片都禁 $(x,z)$。若内禁对只在对角，两个不同右输入存在禁格便迫使各自都是对角格。若内禁对同一行，外禁对保留该行。若内禁对同一列，所有有禁格的 $y$ 都要唯一输出该列，故至多有一个这样的 $y$。Lean 的 `double_shape` 直接使用双边两个真色可取的定义。

### 3.2　指定的两个不同基点相邻，且各内度二

两点间的边表为 $P$，另两臂表分别为 $A,B$。双边直接连接两基点只许普通同行，故此处有两条剩余臂。删去两点后两臂成了内片的新口，其普通行仍然互异。剩片总共三个普通缺位。如果断开，则每个分量至少有一个缺位，必有一个分量恰有一个缺位，违反各普通行缺位数同奇偶。两臂在内片的基点可以重合。

外口 $(x,y)$ 被禁时，每个 $z\in P\setminus\{x,y\}$ 都要求内禁对包含整个非空矩形

$$
(A\setminus\{x,z\})\times(B\setminus\{y,z\}).
$$

若内禁对只在对角，矩形两因子必须是同一个单点 $\{h\}$，故 $A=\{x,z,h\}, B=\{y,z,h\}$。一旦有异名外禁格，$A\setminus B$ 就是它的左色单点，余下外禁格都得用相同左色。

若内禁对只在行 $h$，则 $A=\{x,z,h\}$。固定 $(x,y)$ 后 $z$ 唯一，故 $P=\{x,y,z\}$，于是 $P\setminus(A\setminus\{h\})=\{y\}$。所有外禁格在同一列。列情形对称。Lean 的 `join_shape` 验证上述传递。

## 4　单色匹配筛选和不限定色域的精确覆盖

选定一个真实色 $c$，支撑 $S$ 为所有表中含它的内边。对一个预染对，只记录左、右口是否使用了 $c$，共有四种二位标记。取任一匹配 $M\subseteq S$，不得碰到已用 $c$ 的口点，令 $M$ 全部着 $c$。在剩图每边删去 $c$ 和相邻口上的预染色。

记 $r_e$ 为与 $e$ 关联且预染色异于 $c$ 的指定口数，同色或同点时重复扣除仍是安全的下界。余表大小至少

$$
3-[e\in S]-r_e.
$$

若余图的内部 Vandermonde 积有一个非零整数系数，幂次向量 $a$ 满足

$$a_e\le 2-r_e-[e\in S]\quad(e\notin M),$$

则由组合零点定理余图可染，接回 $M$ 就与该禁格冲突。程序做批量删支。先以 $U_e=2-r_e$ 截断，取每个非零项的饱和集 $F=\{e\notin M:a_e=U_e\}$。同一个证书可同时排除

$$ M\subseteq S\subseteq E\setminus F. $$

这是充分延拓证书。未排除的支撑不自动产生禁格。两个基点相同而两悬边同色时原本就冲突，程序只检同点的一组异名预染。两个基点不同而两色相同则不会遇到这种预先冲突。

对每个目标真色，交叠它在该模式全部禁格上的支撑要求。其他颜色都取两个端口均未用它的支撑族。任选一个假想坏配表，在总色数最少的坏配表上，每个非目标色的支撑必须与其他每个色的支撑相交，包括目标名。否则可将该非目标色合并到与之不共边的色，维持所有三元表大小。新解只需按旧表中唯一的原名逐边还原，原端口预染不变，从而旧解也存在。这个论证允许目标色本身不在内表中。

程序依次选目标色支撑，再选择可重复的非空额外色支撑。每条边须恰好覆盖三次，三个计数层由位集表示。每次选一个还缺覆盖的边，枚举含它的一个可用支撑。让该支撑在自己的递归分支内可重复使用，在后续兄弟分支中排除它。任何补全多重集有唯一的首个命中支撑，这样不会漏解。完成覆盖后，按真色回溯寻找至少一组指定预染的内部延拓，并对成功赋值重新逐边核对表和端点冲突。

该计算不设四色、五色或任何人为调色板上界。它也没有把两份各自可行的单口解拼成双口解。

## 5　母图小阶检验

普通三色中前两类匹配的并为偶圈分解，包括双边二圈。枚举半圈长整数分拆，补上任意第三完美匹配，保留连通图。这样涵盖所有所需的普通三边可染三正则多重图。用有序分块细化和个体化生成含重数的上三角邻接编码。再删除一个母图顶点并在三个位置中任选两个指定口。端口反序只改变模式中的字母名，所以可按无序带根同构去重。

| 母图阶数 | 连通母图 | 指定基点重合 | 指定基点不同 | 零系数母图 | 零系数同点口 | 零系数异点口 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 0 | 直接处理 | 0 | 0 |
| 4 | 2 | 1 | 2 | 0 | 0 | 0 |
| 6 | 5 | 3 | 12 | 1 | 0 | 1 |
| 8 | 16 | 15 | 80 | 2 | 1 | 10 |
| 10 | 65 | 95 | 642 | 12 | 11 | 109 |
| 12 | 363 | 737 | 6037 | 75 | 120 | 1193 |

母图阶二时只剩一个点，所有异名对都能接。母图阶十二一行仅用于下一节的**删两边**计算，没有排除全部十二点母图。其余零系数根的处理如下。

| 母图阶数 | 端双边归约 | 相邻归约 | 剩余带口图 | 模式检验 | F 覆盖 | C 覆盖 | X 覆盖 | R 覆盖 | T 覆盖 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 0 | 0 | 1 | 5 | 0 | 0 | 0 | 0 | 0 |
| 8 | 1 | 1 | 9 | 41 | 0 | 0 | 0 | 0 | 0 |
| 10 | 16 | 11 | 93 | 421 | 16 | 1569 | 0 | 198 | 0 |

共 1783 份通过覆盖的赋值，逐份至少有一个目标格可延拓。由第 2 节，原片内点数至多 9 时已经排除五型。对母图阶 $N$ 的每次第 3 节归约，内片点数从 $N-1$ 减到 $N-3$，重新补全最多需要 $N-2$ 阶母图。这个点数归纳没有借用待证的实边数极小性。

## 6　从点数到至少十四条内边

**极小化权限。** 假定存在至多 13 内边的五型违例。只在真实连通普通可异色二口片及其实际配表中，先取内边数最少，平手时优先选基点重合者。设其规模为 $n,m$。第 5 节给 $n\ge10$。允许每次换图、换表和换目标模式。下面调用极小性时逐一检查代价。

先记一个通用操作。已知某个连通片在缺位处不能接指定色 $c$，在该处接到新点 $p$，边表为 $\{c,a,b\}$，$a,b$ 是新色。两口都放在 $p$。普通时从旧缺位取普通行，给两新口用另两行。真色 $(a,b)$ 与 $(b,a)$ 均迫连接边取 $c$，所以产生 R，代价仅多一内边。

**每条内边至少有三条不同邻边，计入两悬边。** 否则删它后所有预染可行性都不变，因为三元表能避开至多两条邻边。若删后连通已得更小违例。若删桥，分两种。

1. 两口在同一岸。另一岸若可染，同口岸单独是更小违例。若另一岸不可染，在原桥缺位用前一操作。只要同口岸还有边，所得确实更小。若同口岸是孤点，被删桥已邻两悬边及另一岸至少一边，与选择矛盾。
2. 两口分居两岸。若两岸各自都能给任意一个端色，则各自取解后贪心补桥，所有端色对都可行。因此有一岸某个端色不可接。用前一操作构造 R，若另一岸有边，规模严格更小。另一岸无边时成本相同，但原来基点不同，新片两口同点，符合平手优先规则。

故在计入悬边的内点度数中，每点至少二度，二度点两两不相邻。设二度点数 $h=3n-2m-2$。这些点至少贡献 $2h-2$ 条不同内边，于是

$$m\ge 2h-2,\qquad 5m\ge6(n-1).$$

当 $m\le13$ 只剩 $n=10,11$。若双边连接一个二度点与一个三度点，其中任一边也至多有两条不同邻边，故可剔除。

**补到恰好十三边。** $n=10$ 时剩余三行缺位数奇偶分别为奇、奇、偶；保留一、二行各一位，其余同行配对。$n=11$ 时为偶、偶、奇，因 $h\ge5$，只配到总缺位恰为五。两种情形都得到 13 条内边。二度点本来互不相邻，所以新增边无自环、无旧重边且两端补到三度。原有内边邻边数不会减少。这里只用**禁格向超图保持**，没有向实边数极小性申请解决一个变大的实例。

现在按第 2 节补成十二点母图再删 $v$。所得十一点片有十五边，且 $A_X=0$。十内点原片的补全过程另加了一个内点，与原十点间有两条新增边。删去这两边时去掉多出的孤点。十一点原片只需删去新增的两边。因此逐一枚举 1313 个零系数根的任两条内边删除，保留连通、度数和不同邻边数符合上述必要条件者即足够。

| 剩余内点 | 去重前 | 去重后 | 空支撑的最高项已排 | 某个目标色无支撑 | 尚需覆盖 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 | 773 | 773 | 465 | 307 | 1 |
| 11 | 4719 | 1063 | 1061 | 2 | 0 |

空支撑是另加一个整图未出现的新色并取空匹配，相当于直接对余图用组合零点定理。最后一张同点口图以 0 为基点，内边按下列顺序从 0 编号。

~~~text
12 23 45 56 67 78 89 94 02 14 37 58 69
~~~

两个异名预染色的支撑都只能是 $\{8\}$，其他颜色只许空集和 $\{0,1,8\}$，因而边 2 连一次覆盖也得不到。于是 $m\le13$ 无违例。又 $n=10$ 时两条指定普通行各至少还有一个缺位，从而 $m\le13$。这就证明开头的两个下界。

<a id="root"></a>
## 7　短表根推论与未闭合处

设 $G$ 连通，给定普通三边染色，二度根 $p$ 的两边表各有两个元素，其余边表各有三个元素。分别在 $|V(G)|\le11$ 和 $|E(G)|\le15$ 的假想坏图中，按对应的顶点数或边数取最小。两次分别处理，点数极小没有被替换成边数极小。

若 $G-p$ 断开，各分量都能在原根边的缺位避开指定色。缺位点在分量内度二时，两张表删指定色或任缩为二元，移根到这里，用严格小实例。度一时给唯一内边先取异于指定色的一项，删去缺位点后在另一端避开该内边色，递减到度二或度零。各次图都小于 $G$。故任选根两表上的异色就能分别接好，矛盾。

因此 $G-p$ 连通，并有普通异行见证。两短表相同、恰交一项或不交时，若不能接回，就分别出现 R、F 或 X。前述界排除了三种情形。Lean 的 `binary_extension` 也直接验证形状条件足以让两张任意二元表选出一个非禁异名对。

**限制。** 这是对小片和小短根图的排除。对更大母图，$A_X=0$ 时并未证明单色匹配筛选或支撑覆盖必然导致矛盾。十点母图的 1783 份覆盖表明只做支撑覆盖就宣布禁对成立会误判。也没有从这里获得替代三份强制块的小件。

## 8　查新和复算

本轮检索 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)、[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、预染延拓、端口、禁对、多极图及次三度三表，查询 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring) 与 [英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（修订 4680）、GitHub 和 Crossref。OpenAlex 返回 429，Goldbach 目录接口返回 403，改读分仓 [条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[离线总连接](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[缺色记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/PuncturedEndpointPalettes.lean) 和 [单空移动](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)。条件归约以三表情形为前提。

[普通多极图](https://arxiv.org/abs/1308.0480)、[平面预染延拓](https://arxiv.org/abs/1709.04027)、[Goel 的三表交叉与圈预印本](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles)和[在线反例的 Lean 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample)均有适用条件。这里实际使用了普通行奇偶、真实支撑及[组合零点定理](https://doi.org/10.1017/S0963548398003411)。未核到一般静态 LECC 证明或直接给出本题见证的外部结论。检索不穷尽。旧稿 [D1 十点](../A53/D1_10_RESULTS.md) 是简单三边连通母图删边的四色检验，这里母图删点且允许全色域。

**核验范围。** 下面的独立源文件只依赖 Python 3.10 以上标准库。可选 C++17 程序以另一种整数编码展开所有星，程序允许至多十一内点，因此任一中间整数绝对值不超过 $6^{11}$，用 64 位有符号整数足够。Python 以三位为一组存幂，每组先加上 $3-U_e$，最高位标溢出。C++ 每组两位，先按各因子需要的增量测试局部位掩码再加幂。两者用不同的星处理顺序。图生成、支撑多重集枚举和最终真色赋值由 Python 完成。两种系数实现共用数学推导。

在以下三份源码所在目录可运行下列命令。只需第一条即可完整复算手证依赖的有限部分。`--small-only` 只验母图至多十点的部分。

~~~sh
python -I LECC_U3_DIFF_PORT.py --detail
c++ -std=c++17 -O3 LECC_U3_DIFF_PORT.cpp -o diff_port
python -I LECC_U3_DIFF_PORT.py --cpp ./diff_port --compare --detail
lean -DwarningAsError=true LECC_U3_DIFF_PORT.lean
~~~

实际核对使用 Python 3.11.1、Clang 23.1.8、Lean 4.35.0。Python 与 C++ 对所有小阶未归约根和所有未被空支撑直接排除的稀疏根分别核对四个支撑族，对其余稀疏根核对空支撑证书存在性。Lean 在空附加导入目录下仅导入 Std，16 条定理均有公理检查，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。Lean 覆盖五型分类、两项抽象关系归约及二元表可接的推论。图枚举、组合零点定理的应用、归纳与数值界没有整体形式化。

## 9　完整材料

### 核验输出

~~~text
catalog 2 {'unrooted': 1, 'same': 1}
catalog 4 {'unrooted': 2, 'same': 1, 'diff': 2}
checked small-4 {} e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
catalog 6 {'unrooted': 5, 'same': 3, 'diff': 12, 'zero': 1, 'diff0': 1}
checked small-6 {'extended_C': 0, 'extended_F': 0, 'extended_R': 0, 'extended_T': 0, 'extended_X': 0, 'no_target': 1, 'roots': 1, 'tests': 5} bc7044b75b86c3ac0e3608b894de02371bb48fa7ae597316e95902575b1c4e40
catalog 8 {'unrooted': 16, 'same': 15, 'diff': 80, 'zero': 2, 'same0': 1, 'diff0': 10}
checked small-8 {'direct': 1, 'double': 1, 'extended_C': 0, 'extended_F': 0, 'extended_R': 0, 'extended_T': 0, 'extended_X': 0, 'no_target': 7, 'roots': 9, 'target': 2, 'tests': 41} 610729bb024837ba4b794f4d63f7c2ee2385123d2cdc0a457102029943deca62
catalog 10 {'unrooted': 65, 'same': 95, 'diff': 642, 'zero': 12, 'same0': 11, 'diff0': 109}
extensions 10 28 1 ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 2), (3, 6), (4, 7), (5, 8)) (0, 1) C 1
extensions 10 28 2 ((2, 3), (3, 2), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (3, 0), (4, 7), (5, 8), (6, 1)) (0, 1) F 15
extensions 10 28 2 ((2, 3), (3, 2), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (3, 0), (4, 7), (5, 8), (6, 1)) (0, 1) C 1561
extensions 10 28 2 ((2, 3), (3, 2), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (3, 0), (4, 7), (5, 8), (6, 1)) (0, 1) R 192
extensions 10 35 1 ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 3), (2, 6), (4, 7), (5, 8)) (0, 1) C 1
extensions 10 38 1 ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 4), (2, 5), (3, 6), (7, 8)) (0, 1) C 1
extensions 10 46 3 ((2, 3), (3, 4), (4, 5), (5, 1), (1, 6), (6, 7), (7, 8), (8, 2), (0, 2), (3, 7), (4, 8), (5, 6)) (0, 1) R 2
extensions 10 50 3 ((2, 3), (3, 0), (1, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 2), (3, 6), (4, 7), (5, 8)) (0, 1) F 1
extensions 10 50 3 ((2, 3), (3, 0), (1, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 2), (3, 6), (4, 7), (5, 8)) (0, 1) C 1
extensions 10 50 3 ((2, 3), (3, 0), (1, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 1), (0, 2), (3, 6), (4, 7), (5, 8)) (0, 1) R 4
extensions 10 58 3 ((2, 3), (3, 1), (1, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0), (0, 2), (3, 6), (4, 7), (5, 8)) (0, 1) C 2
extensions 10 63 2 ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0), (0, 2), (1, 6), (4, 7), (5, 8)) (0, 1) C 2
checked small-10 {'direct': 11, 'double': 16, 'extended_C': 1569, 'extended_F': 16, 'extended_R': 198, 'extended_T': 0, 'extended_X': 0, 'no_target': 63, 'roots': 93, 'target': 30, 'tests': 421} 7a4e9ec184da894d374ab5af975e054fe5acc3f6b856bb39edafdcfcb8fb3944
catalog 12 {'unrooted': 363, 'same': 737, 'diff': 6037, 'zero': 75, 'same0': 120, 'diff0': 1193}
sparse {'raw10': 773, 'unique10': 773, 'raw11': 4719, 'unique11': 1063}
remaining 10 136 0 [(1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 4), (0, 2), (1, 4), (3, 7), (5, 8), (6, 9)] (0, 0) C [{256}, {256}, {0, 259}]
checked sparse-10 {'extended_C': 0, 'extended_F': 0, 'extended_R': 0, 'extended_T': 0, 'extended_X': 0, 'initial': 465, 'no_target': 307, 'roots': 773, 'target': 1, 'tests': 1536} 6336ccd47d1526a15beccfe342c861f4f53048fce1a76f80cc1240476d7b6381
checked sparse-11 {'extended_C': 0, 'extended_F': 0, 'extended_R': 0, 'extended_T': 0, 'extended_X': 0, 'initial': 1061, 'no_target': 2, 'roots': 1063, 'tests': 10} 2982ebbe5843561158e3ae19c93bf6cc033644364c2ac731a6842900bc295079
No obstruction in the checked range.
~~~

### LECC_U3_DIFF_PORT.py

~~~python
"""Two-port obstructions at ordinary unequal slots. Python 3.10+, no packages.

Run without flags for the entire bound. --cpp PATH selects the optional C++17
coefficient worker. Add --compare to recompute each support family required for the proof in Python.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache, lru_cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path

PATTERNS = {"F": ((1, 0), (0, 2)), "C": ((1, 1), (0, 2)), "X": ((1, 2), (0, 3))}


def partitions(n, lo=1):
    if n == 0:
        yield ()
        return
    for x in range(lo, n + 1):
        for rest in partitions(n - x, x):
            yield (x,) + rest


def matchings(vs):
    if not vs:
        yield ()
        return
    a = vs[0]
    for j in range(1, len(vs)):
        for rest in matchings(vs[1:j] + vs[j + 1 :]):
            yield ((a, vs[j]),) + rest


def canonical(n, E, pins=()):
    # The multigraph adjacency counts are canonicalized by ordered
    # partition refinement and individualization of tied vertices.
    A = [[0] * n for i in range(n)]
    adj = [[] for _ in A]
    for i, j in E:
        A[i][j] += 1
        A[j][i] += 1
        adj[i].append(j)
        adj[j].append(i)
    start = tuple((i,) for i in pins) + ((tuple(i for i in range(n) if i not in pins)),)

    def visit(part):
        while len(part) < n:
            labels = {x: i for i, C in enumerate(part) for x in C}
            nex = []
            for C in part:
                groups = defaultdict(list)
                for v in C:
                    groups[tuple(sorted(labels[w] for w in adj[v]))].append(v)
                nex.extend(tuple(groups[x]) for x in sorted(groups))
            if len(nex) == len(part):
                break
            part = tuple(nex)
        if len(part) == n:
            order = [C[0] for C in part]
            return bytes(A[i][j] for i, j in combinations(order, 2))
        _, k = min((len(C), i) for i, C in enumerate(part) if len(C) > 1)
        C = part[k]
        return min(
            visit(part[:k] + ((x,), tuple(y for y in C if y != x)) + part[k + 1 :]) for x in C
        )

    return visit(tuple(c for c in start if c))


def cubic(n):
    # Two of the ordinary colours form vertex-disjoint even cycles.
    # A 2-cycle represents two parallel edges. The third is a matching.
    seen = set()
    for sizes in partitions(n // 2):
        C = []
        u = 0
        for s in sizes:
            C.extend((u + i, u + (i + 1) % (2 * s)) for i in range(2 * s))
            u += 2 * s
        for M in matchings(tuple(range(n))):
            E = tuple(C) + M
            reach = {0}
            while True:
                old = len(reach)
                for a, b in E:
                    if a in reach or b in reach:
                        reach.update((a, b))
                if len(reach) == old:
                    break
            if len(reach) != n:
                continue
            key = canonical(n, E)
            if key not in seen:
                seen.add(key)
                yield E


def rooted(n, G):
    # The first vertex in the canonical key is deleted. The chosen two
    # incidences are unordered, since all pattern types are closed under
    # transposition followed by a permutation of true colour names.
    seen = set()
    for x in range(n):
        ends = [b if a == x else a for a, b in G if x in (a, b)]
        for s, t in combinations(ends, 2):
            key = (
                s == t,
                canonical(n, G, (x, s))
                if s == t
                else min(canonical(n, G, (x, s, t)), canonical(n, G, (x, t, s))),
            )
            if key in seen:
                continue
            seen.add(key)
            pins = (0, 0) if s == t else (0, 1)
            order = ([s] if s == t else [s, t]) + [i for i in range(n) if i not in (s, t, x)]
            yield tuple((order.index(a), order.index(b)) for a, b in G if x not in (a, b)), pins


@cache
def terms(k):
    return [
        (p, (-1) ** sum(p[i] > p[j] for i, j in combinations(range(k), 2)))
        for p in permutations(range(k))
    ]


def allmatch(E, blocked=frozenset()):
    def rec(i, mask, used):
        if i == len(E):
            yield mask
            return
        yield from rec(i + 1, mask, used)
        a, b = E[i]
        if a not in used and b not in used:
            yield from rec(i + 1, mask | (1 << i), used | {a, b})

    return rec(0, 0, blocked)


@cache
def factors(row):
    # Compute inversion signs via Vandermonde numeric sign.
    out = []
    for p in permutations(range(len(row))):
        z = sum(a << (3 * i) for i, a in zip(row, p))
        sign = 1
        for a, b in combinations(p, 2):
            sign *= 1 if b > a else -1
        out.append((z, sign))
    return out


def witnesses(E, M, one, pins):
    # Remove the matching M and multiply the remaining star factors.
    # Three bits store each partial exponent, biased by 3 - U[i].
    # A legal digit is <= 3. Adding at most 2 can never carry to the
    # next digit. Its 4-bit is the exact overflow flag. After collecting
    # equal powers, digit 3 marks an edge at its upper bound U[i].
    m = len(E)
    active = [i for i in range(m) if not M >> i & 1]
    stars = [tuple(i for i in active if v in E[i]) for v in range(1 + max(map(max, E)))]
    rows = [r for r in stars if len(r) > 1]
    slack = {
        i: 3 - (2 - sum(v in E[i] for j, v in enumerate(pins) if not one >> j & 1)) for i in active
    }
    if sum(3 - x for x in slack.values()) < sum(len(r) * (len(r) - 1) // 2 for r in rows):
        return set()
    rows.sort(key=lambda r: sum(3 - slack[i] for i in r) - len(r) * (len(r) - 1) // 2)
    low = sum(1 << (3 * i) for i in active)
    forbid = 4 * low
    states = {sum(slack[i] << (3 * i) for i in active): 1}
    for r in rows:
        nxt = {}
        for base, w in states.items():
            if not w:
                continue
            for z, sg in factors(r):
                t = base + z
                if t & forbid:
                    continue
                nxt[t] = nxt.get(t, 0) + w * sg
        states = nxt
        if not states:
            return set()
    seen = {x & (x >> 1) & low for x, w in states.items() if w}
    return {sum(1 << i for i in active if y >> (3 * i) & 1) for y in seen}


def masks(E, one, pins):
    m = len(E)
    full = (1 << m) - 1
    allowed = set(range(1 << m))
    for M in allmatch(E, {v for i, v in enumerate(pins) if one >> i & 1}):
        if all((x & M) != M for x in allowed):
            continue
        B = witnesses(E, M, one, pins)
        for forbidden in B:
            avail = full ^ (M | forbidden)
            x = avail
            while True:
                allowed.discard(M | x)
                if not x:
                    break
                x = (x - 1) & avail
    return allowed


def family(E, pins):
    # An empty support for a completely absent colour must pass. If it
    # fails, we may short-circuit all four tests on sparse inputs.
    if witnesses(E, 0, 0, pins):
        return [set() for _ in range(4)]
    return [masks(E, x, pins) for x in range(4)]


def families(test, pattern):
    r = max(map(max, pattern)) + 1
    return [
        set.intersection(*(test[int(x == c) + 2 * int(y == c)] for x, y in pattern))
        for c in range(r + 1)
    ]


def leading(E, pins):
    # Exponents 1,0,2 at the two specified and third dangling slots.
    # Taking degree 2 at the third slot deletes the corresponding
    # Vandermonde factors. Sign is immaterial, only zero is tested.
    m = len(E)
    inc = [[i for i, e in enumerate(E) if v in e] for v in range(1 + max(map(max, E)))]
    for i, v in enumerate(pins):
        inc[v].append(m + i)
    (at,) = [j for j, L in enumerate(inc) if len(L) < 3]
    inc[at].append(m + 2)
    if not all(len(L) == 3 for L in inc):
        raise ArithmeticError("slot count")
    order = []
    touch = set(range(m, m + 3))
    todo = set(range(len(inc)))
    while todo:
        v = max(todo, key=lambda i: len(set(inc[i]) & touch))
        order.append(inc[v])
        touch.update(inc[v])
        todo.remove(v)

    def rec(pos):
        if pos == len(order):
            return 1
        row = order[pos]
        unfilled = [i for i in row if values[i] < 0]
        total = 0
        for power, sgn in terms(3):
            if any(values[i] >= 0 and x != values[i] for i, x in zip(row, power)):
                continue
            for i, x in zip(row, power):
                if i in unfilled:
                    values[i] = 2 - x
            total += sgn * rec(pos + 1)
            for i in unfilled:
                values[i] = -1
        return total

    values = [-1] * m + [1, 0, 2]
    return rec(0)


def taut(n, E):
    # A signed count of ordinary colourings up to global colour names.
    inc = [[i for i, e in enumerate(E) if v in e] for v in range(n)]
    used = [0] * n
    col = [-1] * len(E)
    for a, i in enumerate(inc[0]):
        col[i] = a
        for x in E[i]:
            used[x] |= 1 << a

    def visit(left):
        if not left:
            r = 1
            for i, j, _ in inc:
                x, y = col[i], col[j]
                if (y - x) % 3 != 1:
                    r = -r
            return r
        best = 4
        for i in left:
            a, b = E[i]
            mask = 7 & ~(used[a] | used[b])
            z = mask.bit_count()
            if z == 0:
                return 0
            if z < best:
                best, chosen, avail = z, i, mask
        a, b = E[chosen]
        out = 0
        while avail:
            bit = avail & -avail
            avail ^= bit
            col[chosen] = bit.bit_length() - 1
            used[a] |= bit
            used[b] |= bit
            out += visit(left - {chosen})
            used[a] ^= bit
            used[b] ^= bit
        return out

    return visit(set(range(len(E))) - set(inc[0]))


def shrink(E, pins):
    s, t = pins
    if s == t:
        return None
    nn = [[b if a == v else a for a, b in E if v in (a, b)] for v in pins]
    if any(len(L) == 2 and L[0] == L[1] for L in nn):
        return "double"
    if t in nn[0] and len(nn[0]) == len(nn[1]) == 2:
        return "direct"
    return None


def patterns(pins):
    if pins[0] == pins[1]:
        return {"C": ((0, 1),)}
    return dict(PATTERNS, R=((0, 1), (1, 0)), T=((0, 0), (0, 1), (1, 1)))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def covers(E, test, pairs):
    allowed = families(test, pairs)
    extra = sorted(allowed.pop() - {0})
    if any(not S for S in allowed):
        return
    m = len(E)
    full = (1 << m) - 1
    hits = [sum(1 << k for k, S in enumerate(extra) if S >> i & 1) for i in range(m)]

    @lru_cache(None)
    def touching(S):
        if not S:
            return 0
        first = S & -S
        return hits[first.bit_length() - 1] | touching(S ^ first)

    def visit(sets, one, two, three, domain):
        # Each set bit in one, two, three is covered at least that often.
        if len(sets) < len(allowed):
            for S in allowed[len(sets)]:
                if S & three:
                    continue
                allowed_next = domain & touching(S) & ~touching(two & S)
                yield from visit(
                    sets + (S,), one | S, two | (one & S), three | (two & S), allowed_next
                )
            return
        if three == full:
            yield sets
            return
        if not domain:
            return
        # Branch on the first occurrence of some still needed edge.
        ix = min(bits(full ^ three), key=lambda i: (domain & hits[i]).bit_count())
        for k in bits(domain & hits[ix]):
            S = extra[k]
            allowed_next = domain & touching(S) & ~touching(two & S)
            yield from visit(sets + (S,), one | S, two | (one & S), three | (two & S), allowed_next)
            # Include the chosen mask in its own subtree to allow repeated
            # supports. Exclude it in later sibling subtrees.
            domain ^= 1 << k

    yield from visit((), 0, 0, 0, (1 << len(extra)) - 1)


def possible(E, sets, pair, pins):
    used = [0] * (1 + max(map(max, E)))
    for v, c in zip(pins, pair):
        used[v] |= 1 << c
    lists = [sum((1 << c) for c, S in enumerate(sets) if S >> i & 1) for i in range(len(E))]
    if any(x.bit_count() != 3 for x in lists):
        raise ArithmeticError("list size")
    if pins[0] == pins[1] and pair[0] == pair[1]:
        return False
    chosen = [None] * len(E)

    def rec(left):
        if not left:
            return True
        best = 4
        for i in left:
            a, b = E[i]
            mask = lists[i] & ~(used[a] | used[b])
            n = mask.bit_count()
            if n == 0:
                return False
            if n < best:
                best, idx, z = n, i, mask
        rest = left - {idx}
        a, b = E[idx]
        while z:
            bit = z & -z
            z ^= bit
            used[a] |= bit
            used[b] |= bit
            chosen[idx] = bit.bit_length() - 1
            if rec(rest):
                return True
            used[a] ^= bit
            used[b] ^= bit
        return False

    if not rec(set(range(len(E)))):
        return False
    # Check the recovered colouring again using the original edge array.
    at = [set() for _ in used]
    for v, c in zip(pins, pair):
        at[v].add(c)
    for i, (u, v) in enumerate(E):
        c = chosen[i]
        if not sets[c] >> i & 1 or c in at[u] or c in at[v]:
            raise ArithmeticError("invalid extension")
        at[u].add(c)
        at[v].add(c)
    return True


def families_cpp(path, todo):
    from subprocess import PIPE, Popen

    with Popen([path], stdin=PIPE, stdout=PIPE, text=True) as child:
        for n, h, k, E, pins in todo:
            child.stdin.write(
                " ".join(map(str, [len(E), *pins, *[v for e in E for v in e]])) + "\n"
            )
            child.stdin.flush()
            masks = []
            for _ in range(4):
                parts = list(map(int, child.stdout.readline().split()))
                if not parts or len(set(parts[1:])) != parts[0]:
                    raise ArithmeticError("invalid output")
                masks.append(set(parts[1:]))
            yield masks
    if child.returncode:
        raise ArithmeticError("coefficient worker failed")


def sparse(todo):
    stats = Counter()
    seen = set()
    out = []
    for n, h, k, E, pins in todo:
        if n != 12 or len(E) != 15:
            raise ArithmeticError("wrong mother size")
        for i, j in combinations(range(len(E)), 2):
            keep = [e for x, e in enumerate(E) if x not in (i, j)]
            deg = [sum(v in e for e in keep) + pins.count(v) for v in range(11)]
            if deg.count(0) > 1 or min(deg[v] for v in pins) < 2:
                continue
            if 1 in deg:
                continue
            if any(deg[a] + deg[b] < 5 for a, b in keep):
                continue
            # A double between degree two and degree three is also greedy.
            if any(
                deg[a] + deg[b] == 5 and sum(set(e) == {a, b} for e in keep) > 1 for a, b in keep
            ):
                continue
            visible = [v for v in range(11) if deg[v]]
            reach = {0}
            for _ in visible:
                for a, b in keep:
                    if a in reach or b in reach:
                        reach.update((a, b))
            if len(reach) != len(visible):
                continue
            m = len(visible)
            if m not in (10, 11):
                raise ArithmeticError("wrong internal order")
            stats[f"raw{m}"] += 1
            G = [(visible.index(a), visible.index(b)) for a, b in keep]
            marks = (0,) if pins[0] == pins[1] else (0, 1)
            key = m, len(marks), min(canonical(m, G, marks), canonical(m, G, marks[::-1]))
            if key in seen:
                continue
            seen.add(key)
            stats[f"unique{m}"] += 1
            out.append((m, h, k, G, pins))
    print("sparse", dict(stats), flush=True)
    return out


def tasks(n):
    counter = Counter()
    todo = []
    for h, G in enumerate(cubic(n)):
        counter["unrooted"] += 1
        signed = abs(taut(n, G))
        zero = None
        for k, (E, pins) in enumerate(rooted(n, G)):
            counter["same" if pins[0] == pins[1] else "diff"] += 1
            if not E:
                if n != 2:
                    raise ArithmeticError("empty graph")
                continue
            cur = leading(E, pins)
            if abs(cur) != signed:
                raise ArithmeticError("ordinary sign count")
            if zero is None:
                zero = cur == 0
                if zero:
                    counter["zero"] += 1
            if zero != (cur == 0):
                raise ArithmeticError("leading discrepancy")
            if cur == 0:
                counter["same0" if pins[0] == pins[1] else "diff0"] += 1
                todo.append((n, h, k, E, pins))
    print("catalog", n, dict(counter), flush=True)
    return todo


def verify_batch(todo, label, cpp, small, compare, detail):
    retained = []
    stats = Counter()
    for item in todo:
        _, _, _, E, pins = item
        # Apply the two structural reductions only after all smaller
        # orders were handled, and only to the small saturated graphs.
        tag = shrink(E, pins) if small else None
        if tag:
            stats[tag] += 1
        else:
            retained.append(item)
    if cpp:
        iterator = families_cpp(cpp, retained)
    else:
        iterator = (family(E, pins) for _, _, _, E, pins in retained)
    digest = sha256()
    for idx, B in enumerate(iterator):
        n, h, k, E, pins = retained[idx]
        stats["roots"] += 1
        if cpp and compare:
            if 0 not in B[0]:
                if not witnesses(E, 0, 0, pins):
                    raise ArithmeticError("initial monomial disagreement")
            elif family(E, pins) != B:
                raise ArithmeticError("support families disagree")
        if 0 not in B[0]:
            stats["initial"] += 1
            digest.update(b"initial\n")
            continue
        any_pattern = False
        for typ, pairs in patterns(pins).items():
            stats["tests"] += 1
            S = families(B, pairs)
            if all(S[:-1]):
                any_pattern = True
                if detail and not small:
                    print("remaining", n, h, k, E, pins, typ, S)
            count = 0
            for sets in covers(E, B, pairs):
                count += 1
                if not any(possible(E, sets, p, pins) for p in pairs):
                    raise ArithmeticError(("witness", E, pins, pairs, sets))
                digest.update((typ + str(sets) + "\n").encode("ascii"))
            if count and detail:
                print("extensions", n, h, k, E, pins, typ, count)
            stats["extended_" + typ] += count
        stats["target" if any_pattern else "no_target"] += 1
        for X in B:
            digest.update((str(sorted(X)) + "\n").encode("ascii"))
    if stats["roots"] != len(retained):
        raise ArithmeticError("truncated check")
    print("checked", label, dict(sorted(stats.items())), digest.hexdigest(), flush=True)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpp", type=Path, help="optional compiled coefficient worker")
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--small-only", action="store_true")
    parser.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    if args.compare and not args.cpp:
        parser.error("--compare requires --cpp")
    cpp = str(args.cpp.resolve()) if args.cpp else None
    for n in (2, 4, 6, 8, 10):
        todo = tasks(n)
        if n == 2:
            continue
        verify_batch(todo, "small-" + str(n), cpp, True, args.compare, args.detail)
    if not args.small_only:
        todo = sparse(tasks(12))
        for n in (10, 11):
            group = [t for t in todo if t[0] == n]
            verify_batch(group, "sparse-" + str(n), cpp, False, args.compare, args.detail)
    print("No obstruction in the checked range.")


if __name__ == "__main__":
    main()
~~~

### LECC_U3_DIFF_PORT.cpp

~~~cpp
// Optional independent implementation of the four support families.
// C++17. Up to eleven internal vertices and fifteen internal edges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

struct Terms {
    unsigned test, inc;
    int sign;
};
struct Filter {
    int m,n;
    unsigned full;
    int left[15],right[15],port[2],limit[15];
    vector<uint8_t> allowed;
    vector<unsigned> matches;
    void generate(int i,unsigned mask,unsigned vs) {
        if(i==m){matches.push_back(mask);return;}
        generate(i+1,mask,vs);
        unsigned ends=(1u<<left[i])|(1u<<right[i]);
        if(!(vs&ends))generate(i+1,mask|(1u<<i),vs|ends);
    }
    void eliminate(unsigned mask) {
        const unsigned active=full^mask;
        unsigned sub=active;
        while(!allowed[mask|sub]){
            if(!sub)return;
            sub=(sub-1)&active;
        }
        vector<vector<int>> stars(n);
        int capacity=0;
        for(int i=0;i<m;++i) if(active>>i&1){
            stars[left[i]].push_back(i);
            stars[right[i]].push_back(i);
            capacity+=limit[i];
        }
        vector<pair<int,vector<Terms>>> factors;
        for(const auto &row: stars) {
            int k=int(row.size());
            if(k<2)continue;
            int degree=k*(k-1)/2;
            capacity-=degree;
            vector<int> perm={0,1,2};
            perm.resize(k);
            vector<Terms> terms;
            do{
                unsigned test=0,inc=0;
                int sign=1;
                for(int i=0;i<k;++i) {
                    int j=row[i],p=perm[i];
                    if(p>limit[j]) {sign=0;break;}
                    if(p) {
                        // The current value is already bounded by limit[j].
                        // For an increment by 1 at a limit-2 edge, its high
                        // bit must be zero. All other positive increments
                        // require a current value of zero.
                        test|=(p==1 && limit[j]==2?2u:3u)<<(2*j);
                        inc|=unsigned(p)<<(2*j);
                    }
                    for(int r=0;r<i;++r)if(perm[r]>p)sign=-sign;
                }
                if(sign)terms.push_back({test,inc,sign});
            }while(next_permutation(perm.begin(),perm.end()));
            if(terms.empty())return;
            int score=int(terms.size());
            factors.push_back({score,std::move(terms)});
        }
        if(capacity<0)return;
        sort(factors.begin(),factors.end(),[](auto const& a,auto const& b){
            return a.first < b.first;
        });
        unordered_map<unsigned,int64_t> dp,ndp;
        dp[0]=1;
        for(auto const &factor:factors){
            ndp.clear();
            for(auto [x,c]:dp) if(c)
                for(auto [test,inc,sign]:factor.second) if(!(x&test))
                    ndp[x+inc]+=sign*c;
            dp.swap(ndp);
            if(dp.empty())return;
        }
        for(auto [x,c]:dp) if(c){
            unsigned free=0;
            for(int i=0;i<m;++i)
                if((active>>i&1) && int(x>>(2*i)&3)<limit[i])free|=1u<<i;
            unsigned t=free;
            for(;;) {
                allowed[t|mask]=0;
                if(!t)break;
                t=(t-1)&free;
            }
        }
    }
    void family(unsigned pos) {
        unsigned used=0;
        for(int i=0;i<m;++i)limit[i]=2;
        for(int p=0;p<2;++p) {
            int v=port[p];
            if(pos>>p&1)used|=1u<<v;
            else for(int i=0;i<m;++i)if(left[i]==v||right[i]==v)--limit[i];
        }
        allowed.assign(1u<<m,1);
        matches.clear();
        generate(0,0,used);
        for(unsigned mask:matches)eliminate(mask);
        unsigned count=0;
        for(uint8_t b:allowed)count+=b;
        cout<<count;
        for(unsigned i=0;i<=full;++i)if(allowed[i])cout<<' '<<i;
        cout<<'\n';
    }
    void run(){
        while(cin>>m>>port[0]>>port[1]){
            if(m<1||m>15)throw runtime_error("edge count");
            n=0;full=(1u<<m)-1;
            for(int i=0;i<m;++i){
                if(!(cin>>left[i]>>right[i]))throw runtime_error("truncated record");
                n=max(n,1+max(left[i],right[i]));
                if(min(left[i],right[i])<0 || n>11 || left[i]==right[i])
                    throw runtime_error("invalid endpoints");
            }
            vector<int> degree(n);
            for(int i=0;i<m;++i){++degree[left[i]];++degree[right[i]];}
            for(int v:port)++degree.at(v);
            if(*max_element(degree.begin(),degree.end())>3)throw runtime_error("invalid degree");
            for(unsigned pos=0;pos<4;++pos)family(pos);
            cout.flush();
        }
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Filter f;
    f.run();
}
~~~

### LECC_U3_DIFF_PORT.lean

~~~lean
import Std

/-!
# Forbidden pairs at two ports

All relations in this file record impossibility. True colour names belong
to a common arbitrary type. The two operations are local and abstract.
-/

namespace LECC.DiffPort

variable {α : Type}

abbrev Rel (α : Type) := α → α → Prop
abbrev Pal (α : Type) := α → Prop

def Diag (D : Rel α) : Prop := ∀ x y, D x y → x = y
def Row (D : Rel α) (r : α) : Prop := ∀ x y, D x y → x = r
def Col (D : Rel α) (s : α) : Prop := ∀ x y, D x y → y = s

def Shape (D : Rel α) : Prop := Diag D ∨ (∃ r, Row D r) ∨ (∃ s, Col D s)

def F (D : Rel α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D b a ∧ D a c

def C (D : Rel α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D b b ∧ D a c

def X (D : Rel α) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ D b c ∧ D a d

def R (D : Rel α) : Prop :=
  ∃ a b, a ≠ b ∧ D a b ∧ D b a

def T (D : Rel α) : Prop :=
  ∃ a b, a ≠ b ∧ D a a ∧ D a b ∧ D b b

def Bad (D : Rel α) : Prop := F D ∨ C D ∨ X D ∨ R D ∨ T D

variable {D : Rel α} {x y u v : α}

theorem meet (h : ¬Bad D) (d : D x y) (ne : x ≠ y) (q : D u v) :
    x = u ∨ y = v := by
  by_cases hx : x = u
  · exact .inl hx
  by_cases hy : y = v
  · exact .inr hy
  exfalso
  apply h
  by_cases hu : u = v
  · subst v
    exact .inr (.inl ⟨x,u,y,hx,ne,Ne.symm hy,q,d⟩)
  by_cases h1 : y = u
  · subst u
    by_cases h2 : x = v
    · subst v
      exact .inr (.inr (.inr (.inl ⟨x,y,ne,d,q⟩)))
    exact .inl ⟨y,x,v,Ne.symm ne,hy,h2,d,q⟩
  by_cases h2 : x = v
  · subst v
    exact .inl ⟨x,u,y,hx,ne,Ne.symm h1,q,d⟩
  exact .inr (.inr (.inl ⟨u,x,y,v,Ne.symm hx,Ne.symm h1,hu,ne,h2,hy,d,q⟩))

theorem shape_of_no_bad (h : ¬Bad D) : Shape D := by
  by_cases hd : Diag D
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨d,ne⟩ := Classical.not_imp.mp hy
  by_cases hr : Row D x
  · exact .inr (.inl ⟨x,hr⟩)
  unfold Row at hr
  obtain ⟨u,hu⟩ := Classical.not_forall.mp hr
  obtain ⟨v,hv⟩ := Classical.not_forall.mp hu
  obtain ⟨q,ux⟩ := Classical.not_imp.mp hv
  have yv := (meet h d ne q).resolve_left (Ne.symm ux)
  subst v
  refine .inr (.inr ⟨y,?_⟩)
  intro r s p
  by_cases sy : s = y
  · exact sy
  have xr := (meet h d ne p).resolve_right (Ne.symm sy)
  subst r
  have uy : u = y := by
    apply Classical.byContradiction
    intro ht
    exact False.elim ((meet h q ht p).elim ux (Ne.symm sy))
  have xs : x = s := by
    apply Classical.byContradiction
    intro ht
    exact False.elim ((meet h p ht q).elim (Ne.symm ux) sy)
  subst u
  subst s
  exact False.elim (h (.inr (.inr (.inr (.inr ⟨x,y,ne,p,d,q⟩)))))

private theorem no_pair (h : Shape D) (d : D x y) (ne : x ≠ y) (q : D u v)
    (xu : x ≠ u) (yv : y ≠ v) : False := by
  rcases h with hd | ⟨a,ha⟩ | ⟨b,hb⟩
  · exact ne (hd x y d)
  · exact xu ((ha x y d).trans (ha u v q).symm)
  · exact yv ((hb x y d).trans (hb u v q).symm)

theorem shape_iff (D : Rel α) : Shape D ↔ ¬Bad D := by
  refine ⟨?_,shape_of_no_bad⟩
  intro h b
  rcases b with f | c | q | r | t
  · obtain ⟨_,_,_,ab,ac,_,d,p⟩ := f
    exact no_pair h d (Ne.symm ab) p (Ne.symm ab) ac
  · obtain ⟨_,_,_,ab,ac,bc,d,p⟩ := c
    exact no_pair h p ac d ab (Ne.symm bc)
  · obtain ⟨_,_,_,_,ab,_,_,bc,_,cd,d,p⟩ := q
    exact no_pair h d bc p (Ne.symm ab) cd
  · obtain ⟨_,_,ab,d,p⟩ := r
    exact no_pair h d ab p ab (Ne.symm ab)
  · obtain ⟨a,b,ab,d,p,q⟩ := t
    rcases h with hd | ⟨_,hr⟩ | ⟨_,hc⟩
    · exact ab (hd a b p)
    · exact ab ((hr a a d).trans (hr b b q).symm)
    · exact ab ((hc a a d).trans (hc b b q).symm)

def Trio (A : Pal α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z, A z ↔ z = a ∨ z = b ∨ z = c

variable {A B P Q : Pal α} {r : α}

theorem spare (a : Trio A) (x y : α) : ∃ z, A z ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := a
  have hi := (h i).mpr (.inl rfl)
  have hj := (h j).mpr (.inr (.inl rfl))
  have hk := (h k).mpr (.inr (.inr rfl))
  by_cases ci : i ≠ x ∧ i ≠ y
  · exact ⟨i,hi,ci⟩
  by_cases cj : j ≠ x ∧ j ≠ y
  · exact ⟨j,hj,cj⟩
  exact ⟨k,hk,by grind⟩

theorem forced (a : Trio A) (f : ∀ i, A i → i ≠ x → i ≠ y → i = r) :
    x ≠ y ∧ x ≠ r ∧ y ≠ r ∧ ∀ z, A z ↔ z = x ∨ z = y ∨ z = r := by
  obtain ⟨i,hi,ir,iy⟩ := spare a r y
  obtain ⟨j,hj,jr,jx⟩ := spare a r x
  obtain ⟨k,hk,kx,ky⟩ := spare a x y
  have ix : i = x := Classical.byContradiction fun h => ir (f i hi h iy)
  have jy : j = y := Classical.byContradiction fun h => jr (f j hj jx h)
  have kr := f k hk kx ky
  subst i
  subst j
  subst k
  refine ⟨iy,ir,jr,?_⟩
  intro z
  constructor
  · intro hz
    by_cases zx : z = x
    · exact .inl zx
    by_cases zy : z = y
    · exact .inr (.inl zy)
    exact .inr (.inr (f z hz zx zy))
  · rintro (rfl | rfl | rfl)
    · exact hi
    · exact hj
    · exact hk

/-! ## Adjacent distinct bases with one residual arm each -/

def Join (D : Rel α) (A B P : Pal α) (x y : α) : Prop :=
  ∀ z, P z → z ≠ x → z ≠ y →
    ∀ i, A i → i ≠ x → i ≠ z →
    ∀ j, B j → j ≠ y → j ≠ z → D i j

private theorem join_diag (a : Trio A) (b : Trio B) (p : Trio P) (d : Diag D)
    (h : Join D A B P x y) : ∀ w, (A w ∧ ¬B w) ↔ (w = x ∧ x ≠ y) := by
  obtain ⟨z,hz,zx,zy⟩ := spare p x y
  obtain ⟨i,hi,ix,iz⟩ := spare a x z
  obtain ⟨j,hj,jy,jz⟩ := spare b y z
  have e := d i j (h z hz zx zy i hi ix iz j hj jy jz)
  subst j
  obtain ⟨_,_,_,ha⟩ := forced a (x:=x) (y:=z) (r:=i)
    (fun k hk kx kz => d k i (h z hz zx zy k hk kx kz i hj jy jz))
  obtain ⟨_,_,_,hb⟩ := forced b (x:=y) (y:=z) (r:=i)
    (fun k hk ky kz => (d i k (h z hz zx zy i hi ix iz k hk ky kz)).symm)
  intro w
  rw [ha,hb]
  grind

private theorem join_row (a : Trio A) (b : Trio B) (p : Trio P) (d : Row D r)
    (h : Join D A B P x y) : ∀ w, (P w ∧ ¬(A w ∧ w ≠ r)) ↔ w = y := by
  obtain ⟨z,hz,zx,zy⟩ := spare p x y
  have eq (t : α) (ht : P t) (tx : t ≠ x) (ty : t ≠ y) :
      x ≠ t ∧ x ≠ r ∧ t ≠ r ∧ ∀ w, A w ↔ w = x ∨ w = t ∨ w = r := by
    obtain ⟨j,hj,jy,jt⟩ := spare b y t
    apply forced a
    exact fun i hi ix it => d i j (h t ht tx ty i hi ix it j hj jy jt)
  obtain ⟨_,xr,zr,ha⟩ := eq z hz zx zy
  have force (t : α) (ht : P t) (tx : t ≠ x) (ty : t ≠ y) : t = z := by
    obtain ⟨_,_,tr,ht'⟩ := eq t ht tx ty
    have hta := (ht' t).mpr (.inr (.inl rfl))
    exact ((ha t).mp hta).resolve_left tx |>.resolve_right tr
  obtain ⟨xy,_,_,hp⟩ := forced p force
  intro w
  rw [hp,ha]
  grind

theorem join_shape (a : Trio A) (b : Trio B) (p : Trio P) (d : Shape D) :
    Shape (Join D A B P) := by
  by_cases hd : Diag (Join D A B P)
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨h,ne⟩ := Classical.not_imp.mp hy
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hr⟩
  · have hx' := (join_diag a b p hd h x).mpr ⟨rfl,ne⟩
    refine .inr (.inl ⟨x,?_⟩)
    intro u v g
    exact ((join_diag a b p hd g x).mp hx').1.symm
  · have hy' := (join_row a b p hr h y).mpr rfl
    refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    exact ((join_row a b p hr g y).mp hy').symm
  · have flip {s t} (g : Join D A B P s t) :
        Join (fun i j => D j i) B A P t s :=
      fun z hz zt zs j hj jt jz i hi is' iz => g z hz zs zt i hi is' iz j hj jt jz
    have hrow : Row (fun i j => D j i) r := fun i j => hr j i
    have hx' := (join_row b a p hrow (flip h) x).mpr rfl
    refine .inr (.inl ⟨x,?_⟩)
    intro u v g
    exact ((join_row b a p hrow (flip g) x).mp hx').symm

/-! ## A double edge at one base

A supplies the connecting arm. P and Q supply the two parallel edges.
-/

def PairOK (P Q : Pal α) (y z : α) : Prop :=
  ∃ i j, P i ∧ Q j ∧ i ≠ y ∧ i ≠ z ∧ j ≠ y ∧ j ≠ z ∧ i ≠ j

private theorem blocked (p : Trio P) (q : Trio Q) (h : ¬PairOK P Q y x) :
    P y ∧ P x ∧ y ≠ x := by
  obtain ⟨j,hj,jy,jx⟩ := spare q y x
  have f : ∀ i, P i → i ≠ y → i ≠ x → i = j := by
    intro i hi iy ix
    apply Classical.byContradiction
    intro ij
    exact h ⟨i,j,hi,hj,iy,ix,jy,jx,ij⟩
  obtain ⟨yx,_,_,hp⟩ := forced p f
  exact ⟨(hp y).mpr (.inl rfl),(hp x).mpr (.inr (.inl rfl)),yx⟩

private theorem exhausted (a : Trio A) (ax : A x) (ay : A y) (ar : A r)
    (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r) (u : α) (au : A u) :
    u = x ∨ u = y ∨ u = r := by
  obtain ⟨i,j,k,_,_,_,ha⟩ := a
  rw [ha] at ax ay ar au
  clear ha
  grind

theorem active (a : Trio A) (p : Trio P) (q : Trio Q) (y : α) :
    ∃ z, A z ∧ PairOK P Q y z := by
  apply Classical.byContradiction
  intro fail
  have dead (z : α) (hz : A z) : P y ∧ P z ∧ y ≠ z :=
    blocked p q (fun ok => fail ⟨z,hz,ok⟩)
  obtain ⟨i,j,k,ij,ik,jk,ha⟩ := a
  obtain ⟨hy,hi,yi⟩ := dead i ((ha i).mpr (.inl rfl))
  obtain ⟨_,hj,yj⟩ := dead j ((ha j).mpr (.inr (.inl rfl)))
  obtain ⟨_,hk,yk⟩ := dead k ((ha k).mpr (.inr (.inr rfl)))
  exact (exhausted p hi hj hk ij ik jk y hy).elim yi (fun e => e.elim yj yk)

theorem rigid (a : Trio A) (p : Trio P) (q : Trio Q) (yv : y ≠ v)
    (f : ∀ z, A z → PairOK P Q y z → z = x)
    (g : ∀ z, A z → PairOK P Q v z → z = u) : x = y := by
  obtain ⟨t,ht,ok⟩ := active a p q y
  have tx := f t ht ok
  subst t
  obtain ⟨i,hi,ix,_⟩ := spare a x x
  obtain ⟨j,hj,jx,ji⟩ := spare a x i
  obtain ⟨py,pi',yi⟩ := blocked p q (y:=y) (x:=i) (fun e => ix (f i hi e))
  obtain ⟨_,pj,yj⟩ := blocked p q (y:=y) (x:=j) (fun e => jx (f j hj e))
  have hp := exhausted p py pi' pj yi yj (Ne.symm ji)
  by_cases px : P x
  · exact (hp x px).resolve_right (fun e => e.elim (Ne.symm ix) (Ne.symm jx))
  have vx : PairOK P Q v x := Classical.byContradiction fun h => px (blocked p q h).2.1
  have xu := g x ht vx
  subst u
  obtain ⟨pv,_,vi⟩ := blocked p q (y:=v) (x:=i) (fun e => ix (g i hi e))
  obtain ⟨_,_,vj⟩ := blocked p q (y:=v) (x:=j) (fun e => jx (g j hj e))
  exact False.elim ((hp v pv).elim (Ne.symm yv) (fun e => e.elim vi vj))

def Double (D : Rel α) (A P Q : Pal α) (x y : α) : Prop :=
  ∀ z, A z → PairOK P Q y z → D x z

theorem double_shape (a : Trio A) (p : Trio P) (q : Trio Q) (d : Shape D) :
    Shape (Double D A P Q) := by
  by_cases hd : Diag (Double D A P Q)
  · exact .inl hd
  unfold Diag at hd
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hd
  obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
  obtain ⟨h,ne⟩ := Classical.not_imp.mp hy
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hc⟩
  · refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    apply Classical.byContradiction
    intro vy
    exact ne (rigid a p q (Ne.symm vy) (u:=u)
      (fun z hz e => (hd x z (h z hz e)).symm) (fun z hz e => (hd u z (g z hz e)).symm))
  · refine .inr (.inl ⟨r,?_⟩)
    intro u v g
    obtain ⟨z,hz,e⟩ := active a p q v
    exact hr u z (g z hz e)
  · refine .inr (.inr ⟨y,?_⟩)
    intro u v g
    apply Classical.byContradiction
    intro vy
    have f := fun z hz e => hc x z (h z hz e)
    have w := fun z hz e => hc u z (g z hz e)
    exact vy ((rigid a p q vy w f).symm.trans (rigid a p q (Ne.symm vy) f w))

private theorem other (x y : α) (xy : x ≠ y) (r : α) :
    ∃ z, (z = x ∨ z = y) ∧ z ≠ r := by
  by_cases xr : x = r
  · exact ⟨y,.inr rfl,fun yr => xy (xr.trans yr.symm)⟩
  exact ⟨x,.inl rfl,xr⟩

/-- On two binary short lists there is a distinct pair outside any
forbidden relation having the asserted shape. -/
theorem binary_extension (d : Shape D) (x y u v : α) (xy : x ≠ y) (uv : u ≠ v) :
    ∃ a b, (a = x ∨ a = y) ∧ (b = u ∨ b = v) ∧ a ≠ b ∧ ¬D a b := by
  rcases d with hd | ⟨r,hr⟩ | ⟨r,hc⟩
  · obtain ⟨b,hb,bx⟩ := other u v uv x
    exact ⟨x,b,.inl rfl,hb,Ne.symm bx,fun h => bx (hd x b h).symm⟩
  · obtain ⟨a,ha,ar⟩ := other x y xy r
    obtain ⟨b,hb,ba⟩ := other u v uv a
    exact ⟨a,b,ha,hb,Ne.symm ba,fun h => ar (hr a b h)⟩
  · obtain ⟨b,hb,br⟩ := other u v uv r
    obtain ⟨a,ha,ab⟩ := other x y xy b
    exact ⟨a,b,ha,hb,ab,fun h => br (hc a b h)⟩

#print axioms meet
#print axioms shape_of_no_bad
#print axioms no_pair
#print axioms shape_iff
#print axioms spare
#print axioms forced
#print axioms join_diag
#print axioms join_row
#print axioms join_shape
#print axioms blocked
#print axioms exhausted
#print axioms active
#print axioms rigid
#print axioms double_shape

#print axioms other
#print axioms binary_extension

end LECC.DiffPort
~~~
