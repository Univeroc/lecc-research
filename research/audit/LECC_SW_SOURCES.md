# 两条强制输入与短表根的同时延拓

2027 年 1 月 1 日，北京时间。对象是固定列表、有限无自环多重图，平行边分别计数。$U_k$ 沿用项目的[缺度短表根定义](LECC_D4_DEPENDENCIES_2026-12-30.md)，不指旧方案中编号为 U3 的路径相容性测试。

在线检查　先读完所有列表，再按出边表的相等关系选匹配、定路径方向并指定请求。在线反例不适用。  
核定向检查　使用普通三行拆出的匹配和路圈、确定的边界关系、树上的两色选择，不要求线图有核完美定向。  
DP 检查　两个输入的传递直接比较真色名，根的两张表用同一个额外色并在相邻边上挡住它。任意对应约束不保留这些相等关系。

## 1　交给主线的结论

- **未检得一般静态 LECC 的可核实证明或反例。** Goldbach 的 LECC 子树与前次 GitHub 核查使用的快照逐项相同。Goel 两端口稿仍假设固定 $k$ 的 LECC。真正能绕开这个前提的是他另一篇[交叉与圈稿 §2](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L100-L144)的有序路径方法。
- **可直接筛查 $U_3$。** 选普通三行中经过根的一行做匹配，另一条根边所在的路从根出发。按 §2 检验标记边后，若内部标记交叉图的每个连通分量至多两个顶点，且外部标记通过顺序检查，则两张二元表能在同一份解中同时满足。允许根两臂平行、短表相同、未标记匹配边任意交叉。§3 给出完整接回。该结论可推广到若干根。只处理一个指定的普通分解即可，无须对所有分解都通过。
- **可直接筛查二口。** §4 的两项检查可以选不同的普通分解。第一项排除两个不同的强制输出改名，第二项排除两个强制输入合到同一输出。合起来就得到[项目 P0 §7.16 第 3 项](../A53/P0_FIRST_OBSTRUCTION.md)在所述范围内的结论。单独一行只准一个输出时没有给出同色定理。
- **核验层次。** 图上的接线和还原是手证。§5 的不交叉有序区间递推已在 Lean 4.14.0、Std 中证明。§6 对每个交叉分量大小至多二的情形独立执行了有限关系检查，任意大的互相交叉团仍依赖原预印本的计算。没有把一般图接入 Lean 的 `TargetWithWitness`，没有编译外部工程。§7 给出版本与查新细节。附录内嵌本轮两份源码。

## 2　如何选分解及检验它

对有普通三行的图选匹配 $M$，其余边 $F$ 构成路、孤点和偶圈，允许平行二圈。可以直接拿任一普通行当 $M$。给每条路和每个圈选一个方向。先按下文指定的方法处理短表或端口，其余边仍为原三元表。

1. 在三度点，若 $M$ 边的表等于 $F$ 出边表，称该点失配。任一端失配就给这条 $M$ 边作标记。若两端在同一个 $F$ 分量内，称为内部标记。按路或圈的次序，交替出现的两对端点算作一次交叉。以内部标记为点，以交叉为边。**本轮复算范围为这个交叉图最大度至多一**。无标记也通过。Goel 的完整版本放宽为每个交叉连通分量是团。
2. 把 $F$ 各分量缩成点，只画两端在不同分量中的标记边。两端都失配画无向边，只有一端失配则从正常端指向失配端。要求无向边构成森林，缩掉这座森林后有向图无环，不能有自环。平行无向边构成二圈，不能遗漏。未标记边不参与这两项检查。
3. 一条有序路可以在其首端有一条指定输入边，另一端是自由叶。准确地说，从该叶读入边色，再在余下各点沿路向前。路末尾允许添一条任意三元表的虚出边，完成后删去。没有指定输入的路可在首端同样补一条虚入边。**标记一律在补齐虚边之前计算**。度数低于三处的临时边不制造原图的失配。

**有序区间的工具。** 路的内部标记作为配对，各配对边有任意三元表。其余每个位置可以要求入边和出边中至少一条使用某个指定的出边表色，称为请求。任意列出的输入都能延伸。若长度即处理的点数为偶数，且输入输出表相同，还能选到某个输入使输出等于输入。第二条用于把切开的偶圈封口，并不允许指定这个共同色。此外，两种不同输入若强制两个不同的输出，就各自复制原来的真色。§5 单独证明最关键的路上传递，§6 检验包含偶圈闭合在内的较强版本。

**从区间到全图。** 这里复核并使用 [Goel 的外部顺序证明](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L689-L744)。要点是路上可以先固定输入，之后仍能任意提出这些请求。

- 在未标记边的每个三度端，以及有向标记边的正常三度端，请求出边表中不属于该匹配表的一色。两个路边至多占掉匹配表的一色。原度至多二时自动如此。
- 按缩图拓扑序处理各树。对从已处理树入射的有向标记边，若正常端占去匹配表的一色，失配端就请求该色，因其与出边同表而可办到。这样两端总共至多占掉两色。正常端未占色时不必请求。
- 在一棵无向树里从叶向根。每个子树能向父边提供至少两种分别可行的真色。证明时先从父边表任取两色，请求当前端的出边取这对以外的一色，或由入边满足同一请求。若此端原来只有一条路边则自动保住至少一项。故可行集合与每个二元子集相交，至少有两项。使用子树提供的两项时，在当前端同样提出对外请求，留下某个可选项，选用与它配套的那份子树解。不同请求落在不同点，因为 $M$ 是匹配。树根不用向上提供颜色。孤点只有至多一条匹配边，不需请求。
- 由此可在树内一次完成所有选择。跨树的有向标记边和最后的未标记边各自还有可选色，且彼此不相邻。删去所有临时边。若路上有指定输入，向上提供选择时的每个见证都已满足该输入。不同试探允许用不同见证，回填时只采用对应的一份。

**还能同时处理的要求。** 允许把任意多条属于 $M$ 的叶边限制到各自表内任一指定二元子集，做检查时将这些叶边从标记中豁免。其叶端无其他边，在基点若有两条路边，就请求一个出边表内且在这对以外的色，因出边表有三项必能取到。这样至多用掉一项。若只有一条路边则自动通过。若两端皆叶可直接选。于是可以同时指定若干条路的输入，并对匹配中的这些叶边分别限用两色。这个推论只用每个位置至多一次请求。

## 3　用于缺度短表根 $U_3$

**两臂。** 设根 $p$ 的两条边原表为 $A,B$，均有两色。取一条根边所在的普通行作 $M$，另一根边所在的 $F$ 路从 $p$ 出发。取全新色 $\omega$，两张根表分别补成 $A\cup\{\omega\}$ 和 $B\cup\{\omega\}$。在 $p$ 接一条新的入边，外端为新叶，给任一含 $\omega$ 的三元表，**在该入边指定 $\omega$**。加入的边属于 $F$，延长了一条路。普通颜色可以取根处第三行。

在加过这条指定边的图中做 §2 检验。此时 $p$ 是真三度点，$A=B$ 时要把根匹配边标记，不能漏掉。若检验通过，§2 保证延伸。删去指定边，两根边都不能用 $\omega$，且互异。全图已经用原表着色。只向两条短表加入了同一个新色，没有假定同一外图的两份分别避色解能合成。

**不等表时的简化。** 若两臂表不等，也可直接拆开根为两个叶。让一臂在 $F$ 中作输入并指定其表内不在另一表的色，让另一臂在 $M$ 中并按 §2 末段限用原二元表。两臂必不同色。该版本只需检查删去根部接触后的图。若在同一分解中还有若干个两臂根，每根各有一臂在 $M$，另一臂在不同的 $F$ 路首端，且没有实边同时接触两个根，则上面的加叶构造也可同时实行，各用自己的新色。两根占同一路两端时不能这样同时指定。

**一臂。** 取一个不含这条边的普通行作 $M$，让叶根成为 $F$ 路首端。将短表任补成三元表，在原二元表中任选一色作输入即可，仍须通过 §2 检验。也可由项目已有的小图权限处理这一支。

**具体应用。** 取路 $0,1,\ldots,7$，添 $04,15,26$ 三条弦及根边 $p0,p7$。这里 $ij$ 表示连接点 $i,j$ 的实边。令 $P,Q$ 为任意两个不同三元表。弦和 $01,12$ 给 $P$，余下五条路边给 $Q$。根表任意。取三条弦及 $p7$ 作 $M$，余路 $p,0,1,\ldots,7$ 可交替用另两行。$04,15$ 均有失配端且互相交叉，$26$ 两端的出边表都是 $Q$，未标记。$p7$ 即使标记也包住全部弦。全图只有一个 $F$ 分量，无外部标记。故任意两张根短表都能接回。图含五圈 $012340$。附录另以原表回溯核验，按 $|P\cap Q|=0,1,2$ 各固定一组规范表，再加入四个表外新名，枚举全部有序短表对，分别通过 2,025、1,296、784 例。任意两张短表至多再用四个新名，故全局换名后已覆盖这个例子的全部情形。若 $P=Q$，前三条弦成为三边交叉团，超出本轮小计算的范围。

**重合的范围。** 若希望改用 Goel 的全三表结论加复制构造，须另查适用条件。把三份加叶图的新增叶端合并为一个中心，三条新边用同一张含 $\omega$ 的表。两份原路可经中心合成一路，**其中一份会反向**，会改变沿途标记，故仅凭当前有向分解不能直接断言该合并图也通过原稿的检查。更稳妥的做法是直接用原稿已含的指定输入工具。这里也没有使用合并图的少边性。

## 4　部分强制行保真色的两个检查

两叶边的基点不同，真三元表为 $A,T$，$R\subseteq A\times T$ 是原实例全部可延伸对。记 $R(x)$ 为输入 $x$ 对应的所有输出。以下的条件基于普通分解和三元表，**无需先求出 $R$**。

**第一项，区分输出。** 两端口均在 $F$ 中，处于同一路的两端，按输入到输出的方向读取，§2 检验通过。若 $x\ne z$ 且 $R(x)=\{y\},R(z)=\{u\},y\ne u$，则 $y=x,u=z$。

证明时把这条路所在的无向树根选为该路。先固定拓扑序中所有较早的树、这棵树给根的各项两色选择及各处请求。它们与路的输入无关。指定路首边和路末边就是有序区间两条边界，端口的叶点不作为处理位置。每个区间见证都能完成后面的树和未标记边，故给出一张包含在 $R$ 中的子关系。这张子关系每个输入都有输出，强制行必然仍为相同单点。由 §5 或 §6 得证。若两端在不同的 $F$ 路且都能定向为输入并通过检查，则任意输入输出可同时指定，结论更强。

**第二项，排除合流。** 对同一个实例另选分解，要求两个端口都在 $M$，检验时按 §2 末段豁免它们，其余检查不变。则对每个 $X\subseteq A,Y\subseteq T$，$|X|=|Y|=2$，均有

$$
R\cap(X\times Y)\ne\varnothing .
$$

这是将 [Goel 的 square 检验](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L1054-L1074)用到真正的两条匹配叶边。给两边同时限用 $X,Y$ 并按 §2 完成即得。若 $x,z$ 都只能输出 $y$，取 $X=\{x,z\},Y=T\setminus\{y\}$ 立即矛盾。两项的见证可以不同，因为第一项约束的是**原关系全部解中的单点行**，第二项也只对这一原关系断言存在性。若一个端口在 $F$ 首端，另一个在 $M$ 且豁免，同一分解已支持指定一个输入并让输出落入任意一对，故该输入根本不强制。

**有实际强制行的例子。** 路 $0,1,2,3$ 添弦 $02,13$，在 $0,3$ 各接一叶。输入表 $\{1,2,4\}$，其余各边表 $P=\{1,2,3\}$。第一项取两弦作匹配，有一对交叉。第二项取两端口和 $12$ 作匹配，余下是四圈，只有一个内部标记。输入 $1,2$ 时，四个三度点各用满 $P$，逐色数奇偶可知输出分别为 $1,2$。输入 $4$ 时，把原来用 $1,2,3$ 中任何一色的普通同色口见证改掉输入，三个输出都能出现。附录直接枚举九种端色对，实际各行分别为 $\{1\},\{2\},\{1,2,3\}$，恰有两行强制。

**不能删掉一项。** 抽象常值关系通过第一项的关系结论却允许合流。一个交换两色的置换关系与每个二乘二方块相交却改名。二者只是区分两项推理，均未当作真实图反例。更要紧的是，若一行单值，其余两行全满，则抽象关系可同时满足两项关系结论而这一行改名。因此没有推出孤立单行的保真性。


## 5　不用 Goel 大枚举的路上传递证明

[Goel 原稿第 1893–1899 行](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L1893-L1899)已明确写出不同单值输出各自复制输入。本节是较小范围的另一证明。它允许内部两行强制同一色，不要求完美匹配或满射。项目 [P0 §7.16 两支路并联](../A53/P0_FIRST_OBSTRUCTION.md)曾对具更强约束的支路证明过保真性，不能把那里的完美匹配要求用于一个可能为常值的请求区间。

称关系满足条件 $S$，若每个允许输入至少有一个输出，且两种不同输入一旦分别只有单一而相异的输出，就各自复制输入。增添输出仍保持 $S$。相邻区间的中间表相同，关系合成保持 $S$。确实，若合成中两个输入各自强制不同输出，二者能到达的中间色集必不交，任取两边各一色，第二段即被迫复制它们。因此两边分别只能到达一个中间色，第一段也得复制。

空区间对应同一条边。单个请求色 $q$ 在出边表中。输入等于 $q$ 时另两种输出都可行，输入不等于 $q$ 时可直接输出 $q$。故两种基础关系均满足 $S$。

### 在外侧增加一条配对边

把满足 $S$ 的内段 $R$ 包在两个顶点之间。两点共用一条三元表 $P$ 的匹配边，内段首边表 $A$，整个区间末边表 $T$。外输入为 $x$，外输出为 $y$。选择匹配色 $m\in P\setminus\{x\}$，内输入 $a\in A\setminus\{x,m\}$，内输出 $b\in R(a)\setminus\{m\}$，最后选 $y\in T\setminus\{m,b\}$。

称 $m$ 在 $x$ 处被堵，若 $m\in P\setminus\{x\}$ 且内段没有上述 $a,b$。那么每个 $a\in A\setminus\{x,m\}$ 只输出 $m$。**不同试探也不能分别堵住两个不同色。** 若另有 $n\ne m$ 在 $z$ 处被堵，两边各取一个可用内输入。它们若相同则不能强制不同值，若不同则 $S$ 要求各自等于被堵色，与选法矛盾。由于 $P\setminus\{x\}$ 至少两个选择，外关系总有输出。

若 $x$ 只输出 $y$，令 $W_x=T\setminus\{y\}$。每个成功选择都满足 $\{m,b\}=W_x$。因此 $m\in P\setminus(\{x\}\cup W_x)$ 时 $m$ 被堵。此时一定有 $P=A$ 且 $x\in P$。证明是对任一 $a\in A\setminus\{x,m\}$，取 $j\in P\setminus\{m,a\}$。若 $j\ne x$，改用匹配色 $j$ 就能保留内输入 $a$ 及内输出 $m$，与 $m\notin W_x$ 矛盾。所以所有这样的 $j$ 只能等于 $x$，得 $x\in P$ 且 $a$ 是 $P$ 的第三色。故 $A\subseteq P$，二者等大。即使没有这样的被堵色，也有 $P\subseteq\{x\}\cup W_x$，仍得 $x\in P$。

现在 $x\ne z$ 分别只输出 $y,u$。先证 $z\in W_x$。否则 $z$ 在 $x$ 处被堵且 $A=P=\{x,z,n\}$。内输入 $n$ 只能输出 $z$，所以外输入 $z$ 时用匹配色 $x$、内输入 $n$ 可得 $W_z=\{x,z\}$。这会在 $z$ 处又堵住 $n$，矛盾。对称地 $x\in W_z$。

若 $y\ne u$ 但 $y\ne x$，因为 $z\ne y,x\ne u$，三元表 $T$ 只能为 $\{x,z,y\}$，且 $u=z$。写 $P=\{x,z,m\}$，则 $W_x=\{x,z\}$，$m$ 被堵，所以 $A=P$ 且 $R(z)=\{m\}$。考察 $R(m)$。其中不能含 $z$，否则外输入 $z$ 时选匹配色 $x$ 会使 $z\in W_z$。其余每个 $b\in R(m)$ 在外输入 $x$、匹配色 $z$ 下都可用，必为 $x$。于是 $R(m)=\{x\}$，与 $R(z)=\{m\}$ 共同违反 $S$。故 $y=x$，同理 $u=z$。

不交叉配对按首个位置递归，或处理一个请求，或处理一条包住内段的匹配边，再与后缀合成。故区间满足 $S$。这段证明单独足以处理 §2 中 $F$ 无圈且内部标记互不交叉的情形。**仅有 $S$ 不足以封偶圈**，例如三色间所有异色对组成的关系满足 $S$ 却无对角项。

### Lean 的准确范围

[本地文件](LECC_SW_SOURCES.lean)中 `Three` 以能避开任意两色、全表至多三色这两条性质为接口。`Interval` 由边、请求、合成及包入配对边生成。`intervalSafe` 对任意递归深度证明条件 $S$。`safeLarger` 允许把表中见证提升到原关系，`faithfulViaSquares` 把 $S$ 与方块条件合成保真结论。`shortEnclosure` 检验含指定输入的首个包围对，`shortPair` 排除两个输入互相强制对方的限制。后一条只给出一个末色不等于另一个根色的试探，**没有**断言末色本身就是根请求色。

未形式化从实图提取递归区间、交叉情形、偶圈、无向森林处理或把短表解还原到项目图规格。用 Lean 4.14.0、单线程编译退出码 0。八个公理打印项均无 `sorryAx`，只出现标准公理或无公理。

## 6　小交叉分量的独立复算

[Python 源码](LECC_SW_SOURCES_check.py)用标准库直接检验 [Goel 六型表及局部化](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L156-L397)，不调用作者代码。下表输入输出各自编号为 $0,1,2$，前 $b$ 个位置必须同真色。关系包含这些行即可，多出来的项保留。奇偶按区间的有序点数。

| 型 | 奇偶 | $b$ | 第 0 行 | 第 1 行 | 第 2 行 |
|---|---|---:|---|---|---|
| $I$ | 偶 | 3 | 0 | 1 | 2 |
| $E$ | 奇 | 3 | 01 | 12 | 2 |
| $D$ | 任意 | 2 | 0 | 1 | 01 |
| $K$ | 任意 | 0 | 0 | 0 | 0 |
| $R_0$ | 偶 | 1 | 0 | 12 | 12 |
| $R_1$ | 奇 | 1 | 12 | 0 | 0 |
| $R_0^+$ | 奇 | 1 | 0 | 012 | 12 |
| $R_1^+$ | 偶 | 1 | 12 | 012 | 0 |
| $N$ | 任意 | 2 | 12 | 01 | 02 |

$N$ 允许相同表，因为相同表时第三位也被迫同名，且该表在位置 $1,2$ 上包含 $D$。单个请求对应 $R_1$ 或 $K$。如果只要求不撞色，异表时可常值取出边独有色，同表时任选一个请求。程序分别枚举两边编号，去重后有 210 张带奇偶和同名要求的表，核对逐行非空、不同单点输出复制原名、偶长同表有对角项和全部 $44\,100$ 个有序合成。合成只保留沿中间位置确实传下来的同名要求。

**从任意三元表到七类列的手证。** 取最先出现的配对所在交叉分量。若两对交叉，顺序为 $1,2,1,2$，若仅一对则为 $1,1$。这些端点之间各段及最后后缀相互独立，因为各位置之间的未闭合对集合不同，跨段配对会再发生交叉。按区间长度归纳即可把间隙当成已有表。一条配对作为一列，两处的局部表记为入表 $T$、出表 $L$ 和共同匹配表 $P$。

1. 若两处都 $L\ne P$，各要求一个 $L\setminus P$ 色，最后补匹配。若只有一处如此且 $|(T\cup L)\cap P|\le1$，此处只需异色，在另一处请求这个可能共享的色，没有共享色则任取 $P$ 色。两处总共至多用掉两种 $P$ 色。两种情况下均去掉一对，保留两个独立的奇长单步。
2. 若 $r\in L\setminus(T\cup P)$，把该处出表临时改成 $P$。后面有间隙时，把间隙换成在原来 $r$ 行可达的一个常值，奇偶照旧。还原时将出色改成 $r$ 并恢复间隙见证。空隙原来是同一条边时也按恒等关系还原。若恰为最后出口，临时问题只用逐行可解，原题得到常值 $r$。这一步减少出表异于 $P$ 的位置数。
3. 可以把入表 $T$ 换成包含 $T\cap(P\cup L)$ 的三元表 $T'$。在前面合成一个偶长虚关系，公共名照抄，其余输入可取 $T'$ 任意色。这个关系按公共名数包含 $I,D$ 或 $K$。还原时若原入色不同于临时色，则它不在 $P\cup L$，不会冲突。外部输入也按这个规则处理。
4. 用 $012$ 表示 $P$。每列至少一处可化为 $(012,012)$。另一处出表在 $P$ 外的色都在其入表内，且入表、出表合并后至少接触两个 $P$ 色。若仅有一个外色，把出表写成 $312$，入表含 $3$。不含 $0$ 时可换成 $312$，含 $0$ 时交换 $1,2$ 的编号后可换成 $013$。若有两个外色，出表写作 $234$，入表只能归为 $034$。三个外色已经被步骤 1 处理。故得到全普通列或三类例外各在上、下两处之一，共七类。

**闭合检验。** 各列分别在自己的编号中检查上下两个顶点。若入色 $x,b$、出色 $v,y$，则要求 $x\ne v,b\ne y$，且 $P\setminus\{x,b,v,y\}$ 非空。两列时将两个独立间隙的关系作直积，前后各合成相应列的九乘九关系。末列上出口到首列下入口再接一个间隙。将这道间隙的同名要求反向后，与前两道间隙的同名要求合并。不同列之间只能按这些同名要求比较，若不是部分单射则实际不可能。每个剩余情况都检查外部三乘三关系包含一张奇偶正确且同名要求已保证的表。一列时同名要求直接按该列的真实编号核对。

本机完成 169 项一列闭合、665,526 项两列前缀和 23,118,391 项两列闭合，失败为零。这里不按原稿的包含关系剪枝，计数口径与原文不同。对任意长区间，只要交叉分量各至多两对，这一检查连同上面的归纳就适用。未重算原稿[任意长交叉团的全状态搜索](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/blob/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313/paper/three_list_edge_colouring_crossings_cycles_v1.tex#L627-L658)。

## 7　联网查新、重复工作和证据

检索日为北京 2027-01-01，服务器 UTC 仍为 2026-12-31。基线是[上一份 GitHub 核查](LECC_GITHUB_2026-12-31.md)、[单空深层稿](LECC_HOLE_DEEP.md)、[匹配缺席稿](LECC_MATCHING_OMISSIONS.md)和 P0 §7.16。以下“未见”只指本轮读到的公开版本。

### Goldbach 协作仓的目录核对

| 核对项 | 结果 |
|---|---|
| 快照 | [旧目录 e1b4cbd](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e1b4cbd11513e262776f5111cb145168ece46fd3/lean/Conjectures/ListEdgeColouring)与[本轮 b582518](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/ListEdgeColouring)顶层 118 项的名字和对象号逐项相同。仓库总提交号有变化 |
| 递归范围 | [子树 7252efc，递归 API](https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs/git/trees/7252efcfbef94c37340127aef9481de9716eb00f?recursive=1)未截断。含 15 个目录对象、275 个文件对象，均为 Lean。网页递归核对路径，再对主线已取回的 275 份源码重新计算文件和目录的 Git 对象号，与 API 全部一致。顶层 106 份，子目录 169 份。这里查全的是目录及源码版本，只对相关声明和证明抽读 |
| 最近三次目录提交 | 按仓库路径查得 [fdb79669](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fdb79669a423ab300b49b647704829b2013b3eac)、[13450429](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/13450429662f1cbd6bf333fa67b6e1281f55bcc0)、[5b2e3c42](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5b2e3c42067ce8f50dd8e7dfaaea51547e0f9e25)，均为北京 12 月 30 日。分别是双层圈图族、同余式、三乘五延拓，已在旧核查覆盖 |
| 直接适用性 | [OfflineParentConnector 第 267–272 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L267-L272)仍显式需要排除刚性及松动两类核心。[三乘五延拓](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/ListEdgeColouring/TwoEdgeExtensionAcrossThreeByFive.lean#L943-L970)在无平行边、最大度五、六元表和指定 $K_{3,5}$ 内部两边下保持外解，不能给这里的两臂性质 |

**另一个具体适用性检查。** [BkwBipartiteLocalDegreeList](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b58251873257f04342dfe9662fd8a56c02da9ee0/lean/Conjectures/ListEdgeColouring/BkwBipartiteLocalDegreeList.lean#L4-L20)要求二部，每条边表长至少为两端度数的最大值。故对二部 $U_k$，若每个根邻点也缺度，可以原表直用。邻点满度时短表少一项，这条直接调用失败。二部情形仍可用已有复制法，把每个根表加同一新色并在 $k$ 份根与同一新点之间接边，接边同用含该色的 $k$ 表。扩图仍二部，最大度至多 $k$，可用该定理或 Galvin。至少一份根见到新色，原短表随即满足。这个论证不能在非二部时调用，也没有减小边数。

### Goel 的四份原稿

- [两端口稿 d85b988，第 111–128 行](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L128)仍是原 HEAD，两个版本 TeX 字节相同。四个端点互异，普通见证两口同色，每边恰 $k$ 项。在**先有固定 $k$ 的 LECC** 时，若 $r\ge5,r>k/2$ 行强制，强制像是这组输入上的置换，非恒等只可能发生在 $r$ 偶、置换偶且 $2r-k\in\{1,2\}$。即使接受 LECC，$r=2,k=3$ 也不在此范围。另一结论要求 $|R|\le k+1$，两行强制加第三行全满已有五格。逆否构造通过[多副本和封口](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L480-L496)给出坏图，并无统一少边保证。旧核查对这一点仍适用。
- [交叉与圈稿 3d2766f](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/tree/3d2766f27ba7b596a475d7b2ac7c0eb7f5072313)与主线已提及的 [4edef65](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/tree/4edef65eb7eff20cd71583ea46e089a5bd43a8e9) 的 TeX 字节相同，[Zenodo v1](https://doi.org/10.5281/zenodo.25821582)。该稿已有有序路径、四方格及两种不同单点输出保真的工具。前次主线已提过论文，本轮补上对应的真实两口条件、短表根还原和局部核验。不能把原稿所举“同时好端”失败例当 LECC 反例。
- [局部限制 9b92e19](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/tree/9b92e191a4fe2de25604d84ff75965a989ef5b2b)与基线 7f37a7e 的 TeX 字节相同。[颜色支撑 70d09eb](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/tree/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac)提交号相同。局部限制稿[第 698–778 行](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions/blob/9b92e191a4fe2de25604d84ff75965a989ef5b2b/paper/list_edge_colouring_local_restrictions_v1.tex#L698-L778)的二选一失败模式涉及该文指定的请求、链头和配对，不能视为任意真实两口关系的定理。
- 上述四篇按作者公开预印本记录。此轮核对的两端口、交叉与圈两仓的 Lean 目录均仅见 README。没有把原稿宣称的全部计算计为独立复现。

### 其余新线索

- **新见的 Lean 提案。** [solved-conjectures PR 3945](https://github.com/1337isnot1337/solved-conjectures/pull/3945) 于查阅时开放且未合并。[源码第 339 行](https://github.com/1337isnot1337/solved-conjectures/blob/031faa0bc32e50f1c7c47e94fee98cd066a3d613/lean/Conjectures/KernelBarrier.lean#L339-L342)在有限简单图、线图容许双向弧、每个诱导子图有核、逐边 $2d^+(uv)+2\le d(u)+d(v)$ 时推出二部及相邻点度数同奇偶。[第 619 行](https://github.com/1337isnot1337/solved-conjectures/blob/031faa0bc32e50f1c7c47e94fee98cd066a3d613/lean/Conjectures/KernelBarrier.lean#L619-L625)给出正则推论。属于已有核方法限制的部分形式化。不能套到任意多重图，也不排除依据具体真色定请求的 §2。此处只读源码。
- [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean#L40)仍有占位，[R3.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.H2.R1.lean#L1305-L1318)仍需 H1、H2。另看 [333382](https://github.com/lefttosolve2/open-math-agents/pull/333382/files) 的小色集 Hall 抽取及 [376082](https://github.com/lefttosolve2/open-math-agents/pull/376082/files) 的偶圈二元表分支，分别为开放和关闭未合并。未据 PR 标题认定总证明。[formal-conjectures 10275](https://github.com/google-deepmind/formal-conjectures/pull/10275)仍开放。另一新命中的[树上列表边染色重配置稿](https://github.com/kolinhuang0427/open-math-results/blob/HEAD/targets/ito-2009-list-edge-coloring-trees/PROOF.md)问两份解间能否逐边过渡。
- [arXiv 英式](https://export.arxiv.org/api/query?search_query=all:%22list+edge+colouring%22)和[美式](https://export.arxiv.org/api/query?search_query=all:%22list+edge+coloring%22)及连字符、edge list、list chromatic index、edge choosability、两端口和预染延拓等检索，另查 [math.CO 12 月目录](https://arxiv.org/list/math.CO/2026-12?show=2000)及[后页](https://arxiv.org/list/math.CO/2026-12?skip=2000&show=2000)共 2,263 项标题和[近期页](https://arxiv.org/list/math.CO/recent?show=2000) 622 项，二者有重叠。[2608.22895v2](https://arxiv.org/abs/2608.22895v2)处理奇素数相关的完全图族。[1709.04027v3](https://arxiv.org/abs/1709.04027v3)预染延拓使用简单平面图、$\Delta+t$ 表、$t>0$ 等额外条件。[2612.44104](https://arxiv.org/abs/2612.44104)处理强边染色。这里对 arXiv 的适用性按作者题目与摘要筛查。
- [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)、[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)、预染及专项查询仍读到修订 4680。Kahn 渐近结果、完全图上界及[在线反例](https://github.com/truth-mines/online-list-edge-colouring-counterexample)各有自己的目标。GitHub 搜索包括仓库 README、提交、Issue、PR 和原始文件。目录 API 最初限流，恢复后补查成功。未认证代码检索返回 401，按用户名限定的一次检索返回 422。未覆盖全部分支、全部论文或索引外更新。

## 8　还差哪一步

**可执行的下一关。** 在两端口同普通色的非平凡块里，先尝试让两叶边都在匹配行，另试让它们处在一条交替路上，统计内部标记的交叉图和外部有向、无向边。若只在第二项出现障碍，优先研究如何在两个指定二元集之间同时延拓，特别是缩掉无向树后只剩一条有向圈的情形。试探中应保留所有已有根请求。若只改变一个见证的输出却无法覆盖另一输入，仍不能排除合流。

$U_3$ 方面，未证明每个极小坏例都可选到满足 §2 的分解。即使接受 Goel 的全部交叉团计算，也仍可能有非团交叉分量或外部有向圈。一般 $U_k$ 还缺三元外的同类延拓原理。没有待跑的本轮算例，没有一般静态 LECC 或项目总规格的证明。

## 附录　完整源码

以本节内嵌文本即可复算，不需要取得外部仓库。分别保存为下列同名文件，在含有这些文件的目录运行 `lean -j 1 LECC_SW_SOURCES.lean` 与 `python LECC_SW_SOURCES_check.py`。Lean 使用 4.14.0，Python 使用 3.11。程序无网络依赖。

### LECC_SW_SOURCES.lean

```lean
import Std

/-!
  Two distinct singleton outputs in an ordered interval.
  All predicates use the same type of actual colour names.
  No assumption of a perfect matching, surjectivity or injectivity of
  singleton rows. No graph-level encoding of the reduction.
-/

namespace LECC.SWSources

variable {C : Type} {A B P T : C → Prop} {R S : C → C → Prop}
  {x z y u m n a b : C}

/-- The two elementary counting facts about a three-element list. -/
structure Three (L : C → Prop) : Prop where
  pick : ∀ i j : C, ∃ t, L t ∧ t ≠ i ∧ t ≠ j
  cap : ∀ {i j k t}, L i → L j → L k → L t → i ≠ j → i ≠ k → j ≠ k →
    t = i ∨ t = j ∨ t = k

theorem Three.same (hA : Three A) (hB : Three B)
    (s : ∀ t, A t → B t) {i : C} (hi : B i) : A i := by
  obtain ⟨j,hj,hji,_⟩ := hA.pick i i
  obtain ⟨k,hk,hki,hkj⟩ := hA.pick i j
  obtain ⟨l,hl,hlj,hlk⟩ := hA.pick j k
  rcases hB.cap hi (s j hj) (s k hk) (s l hl) hji.symm hki.symm hkj.symm with e|e|e
  · exact e ▸ hl
  · exact False.elim (hlj e)
  · exact False.elim (hlk e)

def Only (R : C → C → Prop) (x y : C) := ∀ b, R x b → b = y

structure Safe (A : C → Prop) (R : C → C → Prop) : Prop where
  total : ∀ x, A x → ∃ b, R x b
  faithful : ∀ {x z y u}, A x → A z → x ≠ z → y ≠ u →
    Only R x y → Only R z u → y = x

def ProdRel (R S : C → C → Prop) (x y : C) := ∃ b, R x b ∧ S b y

theorem Safe.comp (r : Safe A R) (s : Safe B S) (fit : ∀ x b, A x → R x b → B b) :
    Safe A (ProdRel R S) := by
  constructor
  · intro x hx
    obtain ⟨a,ha⟩ := r.total x hx
    obtain ⟨b,hb⟩ := s.total a (fit x a hx ha)
    exact ⟨b,a,ha,hb⟩
  · intro x z y u hx hz xz yu h g
    have step : ∀ a b, R x a → R z b → y = a ∧ u = b := by
      intro a b ha hb
      have aa := fit x a hx ha
      have bb := fit z b hz hb
      have l : Only S a y := fun d hd => h d ⟨a,ha,hd⟩
      have k : Only S b u := fun d hd => g d ⟨b,hb,hd⟩
      have ab : a ≠ b := by
        rintro rfl
        obtain ⟨d,hd⟩ := s.total a aa
        exact yu ((l d hd).symm.trans (k d hd))
      exact ⟨s.faithful aa bb ab yu l k, s.faithful bb aa ab.symm yu.symm k l⟩
    obtain ⟨a,ha⟩ := r.total x hx
    obtain ⟨b,hb⟩ := r.total z hz
    exact r.faithful hx hz xz yu (fun c hc => (step c b hc hb).1.symm)
      (fun c hc => (step a c ha hc).2.symm)

def Ask (B : C → Prop) (q x b : C) := B b ∧ x ≠ b ∧ (x = q ∨ b = q)

theorem askSafe (A : C → Prop) (hB : Three B) (hq : B y) :
    Safe A (Ask B y) := by
  constructor
  · intro x _
    by_cases h : x = y
    · obtain ⟨b,hb,bx,_⟩ := hB.pick x x
      exact ⟨b,hb,bx.symm,.inl h⟩
    exact ⟨y,hq,h,.inr rfl⟩
  · intro x z i j _ _ _ ij l g
    have one : ∀ v w, Only (Ask B y) v w → y = w := by
      intro v w h
      by_cases vy : v = y
      · obtain ⟨b,hb,bv,bw⟩ := hB.pick v w
        exact False.elim (bw (h b ⟨hb,bv.symm,.inl vy⟩))
      exact h y ⟨hq,vy,.inr rfl⟩
    exact False.elim (ij ((one x i l).symm.trans (one z j g)))

def Hit (A P : C → Prop) (R : C → C → Prop) (x m b : C) :=
  P m ∧ m ≠ x ∧ b ≠ m ∧ ∃ a, A a ∧ a ≠ x ∧ a ≠ m ∧ R a b

def Wrap (A P T : C → Prop) (R : C → C → Prop) (x y : C) :=
  ∃ m b, Hit A P R x m b ∧ T y ∧ y ≠ m ∧ y ≠ b

def Dead (A P : C → Prop) (R : C → C → Prop) (x m : C) :=
  P m ∧ m ≠ x ∧ ∀ b, ¬Hit A P R x m b

theorem Dead.only (d : Dead A P R x m) (ha : A a) (ax : a ≠ x) (am : a ≠ m) :
    Only R a m := by
  intro b hb
  exact Classical.byContradiction fun bm => d.2.2 b ⟨d.1,d.2.1,bm,a,ha,ax,am,hb⟩

theorem noTwo (r : Safe A R) (hA : Three A)
    (d : Dead A P R x m) (e : Dead A P R z n) (mn : m ≠ n) : False := by
  obtain ⟨a,ha,ax,am⟩ := hA.pick x m
  obtain ⟨b,hb,bz,bn⟩ := hA.pick z n
  have l := d.only ha ax am
  have g := e.only hb bz bn
  by_cases ab : a = b
  · subst b
    obtain ⟨t,ht⟩ := r.total a ha
    exact mn ((l t ht).symm.trans (g t ht))
  exact am (r.faithful ha hb ab mn l g).symm

theorem wrapTotal (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (x : C) : ∃ y, Wrap A P T R x y := by
  apply Classical.byContradiction
  intro bad
  have dead : ∀ m, P m → m ≠ x → Dead A P R x m := by
    intro m hm mx
    refine ⟨hm,mx,?_⟩
    intro b hb
    obtain ⟨y,hy,ym,yb⟩ := hT.pick m b
    exact bad ⟨y,m,b,hb,hy,ym,yb⟩
  obtain ⟨m,hm,mx,_⟩ := hP.pick x x
  obtain ⟨n,hn,nx,nm⟩ := hP.pick x m
  exact noTwo r hA (dead n hn nx) (dead m hm mx) nm

def Block (T : C → Prop) (y i : C) := T i ∧ i ≠ y

theorem hitBlock (hT : Three T) (h : Only (Wrap A P T R) x y)
    (k : Hit A P R x m b) : Block T y m ∧ Block T y b := by
  obtain ⟨v,hv,vm,vb⟩ := hT.pick m b
  have vy := h v ⟨m,b,k,hv,vm,vb⟩
  subst v
  have cover : ∀ w, T w → w = m ∨ w = b ∨ w = y := by
    intro w hw
    by_cases wm : w = m
    · exact .inl wm
    by_cases wb : w = b
    · exact .inr (.inl wb)
    exact .inr (.inr (h w ⟨m,b,k,hw,wm,wb⟩))
  obtain ⟨s,hs,sb,sy⟩ := hT.pick b y
  obtain ⟨t,ht,tm,ty⟩ := hT.pick m y
  have sm := (cover s hs).resolve_right (fun e => e.elim sb sy)
  have tb := ((cover t ht).resolve_left tm).resolve_right ty
  exact ⟨⟨sm ▸ hs,vm.symm⟩,⟨tb ▸ ht,vb.symm⟩⟩

theorem deadOf (hT : Three T) (h : Only (Wrap A P T R) x y)
    (hm : P m) (mx : m ≠ x) (out : ¬Block T y m) : Dead A P R x m :=
  ⟨hm,mx,fun _ k => out (hitBlock hT h k).1⟩

theorem outFacts (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) (hm : P m) (mx : m ≠ x) (out : ¬Block T y m) :
    P x ∧ ∀ i, P i → A i := by
  have d := deadOf hT h hm mx out
  have cover : ∀ i j, A i → i ≠ x → i ≠ m → P j → j ≠ m → j ≠ i → j = x := by
    intro i j hi ix im hj jm ji
    obtain ⟨c,hc⟩ := r.total i hi
    have cm := d.only hi ix im c hc
    subst c
    apply Classical.byContradiction
    intro jx
    exact out (hitBlock hT h (m := j) (b := m) ⟨hj,jx,jm.symm,i,hi,ix,ji.symm,hc⟩).2
  obtain ⟨a,ha,ax,am⟩ := hA.pick x m
  obtain ⟨j,hj,jm,ja⟩ := hP.pick m a
  have px : P x := (cover a j ha ax am hj jm ja) ▸ hj
  have sub : ∀ i, A i → P i := by
    intro i hi
    by_cases ix : i = x
    · exact ix.symm ▸ px
    by_cases im : i = m
    · exact im.symm ▸ hm
    obtain ⟨l,hl,lx,lm⟩ := hP.pick x m
    have li : l = i := Classical.byContradiction (fun ne => lx (cover i l hi ix im hl lm ne))
    exact li ▸ hl
  exact ⟨px,fun _ hi => hA.same hP sub hi⟩

theorem forcedIn (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) : P x := by
  apply Classical.byContradiction
  intro no
  have inside : ∀ i, P i → Block T y i := by
    intro i hi
    have ix : i ≠ x := fun eq => no (eq ▸ hi)
    exact Classical.byContradiction fun out => no (outFacts r hA hP hT h hi ix out).1
  obtain ⟨t,ht⟩ := wrapTotal r hA hP hT x
  have ty := h t ht
  obtain ⟨m,b,_,tt,_⟩ := ht
  have py : P y := hP.same hT (fun i hi => (inside i hi).1) (ty ▸ tt)
  exact (inside y py).2 rfl

theorem crossBlock (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (h : Only (Wrap A P T R) x y) (g : Only (Wrap A P T R) z u)
    (xz : x ≠ z) : Block T y z := by
  have px := forcedIn r hA hP hT h
  have pz := forcedIn r hA hP hT g
  apply Classical.byContradiction
  intro out
  have d := deadOf hT h pz xz.symm out
  have sub := (outFacts r hA hP hT h pz xz.symm out).2
  obtain ⟨n,hn,nx,nz⟩ := hP.pick x z
  have an := sub n hn
  obtain ⟨c,hc⟩ := r.total n an
  have cz := d.only an nx nz c hc
  subst c
  have k : Hit A P R z x z := ⟨px,xz,xz.symm,n,an,nz,nx,hc⟩
  have bn : ¬Block T u n := by
    intro en
    obtain ⟨t,ht⟩ := wrapTotal r hA hP hT z
    have tu := g t ht
    obtain ⟨_,_,_,tt,_⟩ := ht
    obtain ⟨⟨tx,xu⟩,⟨tz,zu⟩⟩ := hitBlock hT g k
    exact (hT.cap tx tz (tu ▸ tt : T u) en.1 xz xu zu).elim nx (fun e => e.elim nz en.2)
  exact noTwo r hA (deadOf hT g hn nz bn) d nz

theorem wrapSafe (B : C → Prop) (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T) :
    Safe B (Wrap A P T R) := by
  refine ⟨fun x _ => wrapTotal r hA hP hT x,?_⟩
  intro x z y u _ _ xz yu h g
  have px := forcedIn r hA hP hT h
  have pz := forcedIn r hA hP hT g
  obtain ⟨tz,zy⟩ := crossBlock r hA hP hT h g xz
  obtain ⟨tx,xu⟩ := crossBlock r hA hP hT g h xz.symm
  obtain ⟨t,ht⟩ := wrapTotal r hA hP hT x
  have ty := h t ht
  obtain ⟨_,_,_,tt,_⟩ := ht
  have hy : T y := ty ▸ tt
  obtain ⟨s,hs⟩ := wrapTotal r hA hP hT z
  have su := g s hs
  obtain ⟨_,_,_,ts,_⟩ := hs
  have hu : T u := su ▸ ts
  apply Classical.byContradiction
  intro yx
  have uz := ((hT.cap tx tz hy hu xz (Ne.symm yx) zy).resolve_left xu.symm).resolve_right yu.symm
  have pair : ∀ i, Block T y i → i = x ∨ i = z := by
    intro i hi
    exact (hT.cap tx tz hy hi.1 xz (Ne.symm yx) zy).elim Or.inl
      (fun e => Or.inr (e.resolve_right hi.2))
  obtain ⟨m,hm,mx,mz⟩ := hP.pick x z
  have out : ¬ Block T y m := fun hw => (pair m hw).elim mx mz
  have d := deadOf hT h hm mx out
  have sub := (outFacts r hA hP hT h hm mx out).2
  have az := sub z pz
  have am := sub m hm
  have l := d.only az xz.symm mz.symm
  have k : Only R m x := by
    intro c hc
    have cz : c ≠ z := by
      rintro rfl
      have hit : Hit A P R c x c := ⟨px,xz,xz.symm,m,am,mz,mx,hc⟩
      exact (hitBlock hT g hit).2.2 uz.symm
    have hit : Hit A P R x z c := ⟨pz,xz.symm,cz,m,am,mx,mz,hc⟩
    exact (pair c (hitBlock hT h hit).2).resolve_right cz
  exact mz (r.faithful az am mz.symm mx l k)

/-- One can choose the input and the arrival together so the arrival
does not block the other root colour. -/
theorem shortPair (r : Safe A R) (hx : A x) (hz : A z) (xz : x ≠ z) :
    (∃ b, R x b ∧ b ≠ z) ∨ ∃ b, R z b ∧ b ≠ x := by
  apply Classical.byContradiction
  intro no
  have l : Only R x z := fun b hb => Classical.byContradiction fun ne => no (.inl ⟨b,hb,ne⟩)
  have k : Only R z x := fun b hb => Classical.byContradiction fun ne => no (.inr ⟨b,hb,ne⟩)
  exact xz.symm (r.faithful hx hz xz xz.symm l k)

/-- A marked first/last pair containing a short root. -/
theorem shortEnclosure (r : Safe A R) (hA : Three A) (hP : Three P) (hT : Three T)
    (dummy : C) :
    ∃ a m b y, A a ∧ P m ∧ a ≠ dummy ∧ m ≠ dummy ∧ a ≠ m ∧
      R a b ∧ b ≠ m ∧ T y ∧ y ≠ m ∧ y ≠ b := by
  obtain ⟨y,m,b,⟨pm,mx,bm,a,ha,ax,am,hab⟩,ty,ym,yb⟩ := wrapTotal r hA hP hT dummy
  exact ⟨a,m,b,y,ha,pm,ax,mx,am,hab,bm,ty,ym,yb⟩

/-- A second test meets every two by two square. It can come from
a different decomposition, provided its witnesses live in the SAME R. -/
def Squares (A T : C → Prop) (R : C → C → Prop) :=
  ∀ x z i j, A x → A z → x ≠ z → T i → T j → i ≠ j →
    R x i ∨ R x j ∨ R z i ∨ R z j

theorem faithfulViaSquares (r : Safe A R) (p : Squares A T R) (hT : Three T)
    (hx : A x) (hz : A z) (xz : x ≠ z) (h : Only R x y) (g : Only R z u) :
    y = x ∧ u = z := by
  have yu : y ≠ u := by
    intro eq
    subst u
    obtain ⟨i,hi,iy,_⟩ := hT.pick y y
    obtain ⟨j,hj,jy,ji⟩ := hT.pick y i
    rcases p x z i j hx hz xz hi hj ji.symm with xi|xj|zi|zj
    · exact iy (h i xi)
    · exact jy (h j xj)
    · exact iy (g i zi)
    · exact jy (g j zj)
  exact ⟨r.faithful hx hz xz yu h g, r.faithful hz hx xz.symm yu.symm g h⟩

theorem safeLarger (r : Safe A R) (sub : ∀ x y, R x y → S x y) : Safe A S := by
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := r.total x hx
    exact ⟨y,sub x y hy⟩
  · intro x z y u hx hz xz yu h g
    exact r.faithful hx hz xz yu (fun b hb => h b (sub x b hb))
      (fun b hb => g b (sub z b hb))

/-- A genuine identity of actual names may have different types
for the outgoing position numbers, here suppressed. -/
theorem idSafe (A : C → Prop) : Safe A (fun x y => x = y) :=
  ⟨fun x _ => ⟨x,rfl⟩, fun {_ _ _ _} _ _ _ _ l _ => (l _ rfl).symm⟩

/-- Graph-free syntax of independent noncrossing intervals. Any
composition of edges, requests and properly nested pairs is safe. -/
inductive Interval (C : Type) : (C → Prop) → (C → Prop) → (C → C → Prop) → Prop where
  | edge (A : C → Prop) : Interval C A A (fun x y => x = y ∧ A x)
  | req {A B : C → Prop} {q : C} : Three B → B q → Interval C A B (Ask B q)
  | join {A B D : C → Prop} {R S : C → C → Prop} : Interval C A B R →
      Interval C B D S → Interval C A D (ProdRel R S)
  | pair {A B P T Z : C → Prop} {R : C → C → Prop} : Interval C A Z R →
      Three A → Three P → Three T → Interval C B T (Wrap A P T R)

theorem intervalSafe (i : Interval C A B R) : Safe A R ∧ (∀ x y, A x → R x y → B y) := by
  induction i with
  | edge A =>
    exact ⟨⟨fun x hx => ⟨x,rfl,hx⟩, fun {_ _ _ _} hx _ _ _ l _ =>
      (l _ ⟨rfl,hx⟩).symm⟩,fun _ _ hx h => h.1 ▸ hx⟩
  | req hb hq => exact ⟨askSafe _ hb hq,fun _ _ _ h => h.1⟩
  | join _ _ h k =>
    refine ⟨h.1.comp k.1 h.2,?_⟩
    rintro x y hx ⟨m,hm,my⟩
    exact k.2 m y (h.2 x m hx hm) my
  | pair _ ha hp ht h =>
    refine ⟨wrapSafe _ h.1 ha hp ht,?_⟩
    rintro x y _ ⟨m,b,_,hy,_⟩
    exact hy

#print axioms intervalSafe
#print axioms faithfulViaSquares
#print axioms safeLarger

#print axioms Safe.comp
#print axioms askSafe
#print axioms wrapSafe
#print axioms shortPair
#print axioms shortEnclosure

end LECC.SWSources


```

### LECC_SW_SOURCES_check.py

```python
"""Small independent check of Dave Goel's six boundary forms for crossing
components of size at most two. Python 3.11+, standard library, no downloads.
All triples are represented by local name indices. Distinct columns never
compare their indices directly. Only the explicit ties are propagated.
"""
from itertools import permutations, product
from functools import lru_cache
from collections import Counter

I = range(3)
orders = list(permutations(I))
names = (0, 1, 2)
# parity (2 means both), number of tied positions, three row bit masks
forms = [(0, 3, (1, 2, 4)), (1, 3, (3, 6, 4)), (2, 2, (1, 2, 3)),
         (2, 0, (1, 1, 1)), (0, 1, (1, 6, 6)), (1, 1, (6, 1, 1)),
         (1, 1, (1, 7, 6)), (0, 1, (6, 7, 1)), (2, 2, (6, 3, 5))]

def check(b):
    if not b:
        raise RuntimeError("failed finite check")

def inject(q):
    return len(q) == len({a for a, b in q}) == len({b for a, b in q})

def pack(R):
    return R[0] | R[1] << 3 | R[2] << 6

def less(R, S):
    return all(not x & ~y for x, y in zip(R, S))

def tieproduct(d, t):
    return frozenset((a, c) for a, b in d for i, c in t if b == i)

@lru_cache(None)
def tables(A, B, reverse=False):
    raw = set()
    for (p, n, r), a, b in product(forms, orders, orders):
        edges = [0]*3
        for i, j in product(I, I):
            if r[i] >> j & 1:
                edges[a[i]] |= 1 << b[j]
        d = frozenset((B[b[i]], A[a[i]]) if reverse else (A[a[i]], B[b[i]])
                      for i in range(n))
        for e in I[:2] if p == 2 else [p]:
            raw.add((e, d, tuple(edges)))
    return tuple(sorted(raw))

@lru_cache(None)
def accept(e, d):
    # d here is between the exterior position sets, not the column labels
    mins = [pack(r) for p, q, r in tables(names, names) if p == e and q <= d]
    return tuple(any(u & v == v for v in mins) for u in range(512))

def elementary():
    T = tables(names, names)
    n = 0
    for e, d, R in T:
        check(all(R))
        for i, j in permutations(I, 2):
            if R[i].bit_count() == R[j].bit_count() == 1 and R[i] != R[j]:
                check((i, R[i].bit_length()-1) in d)
        if not e:
            for b in orders:
                if d <= frozenset(enumerate(b)):
                    check(any(R[i] >> b[i] & 1 for i in I))
        for f, t, S in T:
            bits = [0, S[0], S[1], S[0]|S[1], S[2], S[0]|S[2], S[1]|S[2], S[0]|S[1]|S[2]]
            check(accept(e^f, tieproduct(d,t))[pack([bits[v] for v in R])])
            n += 1
    print("forms incl. ordering and parity",len(T),"compositions",n,flush=True)

def columns():
    normal = (names,names)
    K = [normal+normal]
    for c in [((3,1,2),(3,1,2)), ((0,1,3),(3,1,2)), ((0,3,4),(2,3,4))]:
        K.extend([c+normal,normal+c])
    return K

def physical(col):
    A,V,B,Y = col
    return tuple(sum(1 << (3*v+y) for v,y in product(I,I)
                     if A[x] != V[v] and B[b] != Y[y]
                     and set(names)-{A[x], V[v], B[b], Y[y]})
                 for x,b in product(I,I))

@lru_cache(4096)
def unions(J):
    vals = [0]
    for r in J:
        vals += [v|r for v in vals]
    return vals

def matmul(M,N):
    u = unions(N)
    return tuple(u[v] for v in M)

@lru_cache(None)
def tensor(F,G):
    return tuple(sum(G[j] << (3*k) for k in I if F[i] >> k & 1)
                 for i,j in product(I,I))

@lru_cache(None)
def close(M,C):
    U = 0
    for b in I:
        mask = sum(7 << (3*v) for v in I if C[v] >> b & 1)
        for i in I:
            z = M[3*i+b] & mask
            U |= ((z|(z>>3)|(z>>6)) & 7) << (3*i)
    return U

@lru_cache(None)
def bridges(A,B,V,Y,t):
    out = []
    for f,d,C in tables(V,B,True):
        q = t | d
        if inject(q):
            ext = frozenset((i,j) for i,j in product(I,I) if (A[i],Y[j]) in q)
            out.append((f,ext,C))
    return out

def test():
    K = columns()
    n = Counter()
    for left in K:
        A,U,B,Z = left
        J = physical(left)
        for e,d,C in tables(U,B):
            if all(i == j for i,j in d):
                q = frozenset((i,j) for i,j in product(I,I) if A[i]==Z[j])
                check(accept(e,q)[close(J,C)])
                n["one"] += 1
        for right in K:
            D,V,H,Y = right
            N = physical(right)
            for (e,t,F),(g,u,G) in product(tables(U,D),tables(Z,H)):
                if not inject(t|u):
                    continue
                M = matmul(matmul(J,tensor(F,G)),N)
                n["prefix"] += 1
                for f,d,C in bridges(A,B,V,Y,t|u):
                    check(accept(e^g^f,d)[close(M,C)])
                    n["two"] += 1
        print("column",K.index(left)+1,dict(n),flush=True)
    return n

def examples():
    from itertools import combinations,product
    P=(1,2,3)
    def feasible(E,colors):
     if not E:return True
     edge=min(E,key=lambda e:len(set(E[e])-colors.get(e[0],set())-colors.get(e[1],set())))
     u,v=edge
     for c in E[edge]:
      if c in colors.get(u,set()) or c in colors.get(v,set()):continue
      if feasible({e:t for e,t in E.items() if e!=edge},{**colors,u:colors.get(u,set())|{c},v:colors.get(v,set())|{c}}):return True
     return False
    base={(0,1):P,(1,2):P,(2,3):P,(0,2):P,(1,3):P}
    R={a:[b for b in P if feasible({**base,(-1,0):[a],(3,4):[b]}, {})]for a in [1,2,4]}
    print('R',R)
    assert R=={1:[1],2:[2],4:[1,2,3]}
    # Simultaneous renaming reduces all P,Q intersections to sizes 0,1,2.
    # Four fresh names outside P union Q suffice for the two short lists.
    for k in range(3):
     Q=tuple(range(4-k,7-k))
     H={(i,i+1):P if i<2 else Q for i in range(7)}
     H.update({(i,i+4):P for i in range(3)})
     choices=list(combinations(range(1,11-k),2))
     cnt=0
     for A,B in product(choices,repeat=2):
      assert feasible({**H,(8,0):A,(8,7):B},{})
      cnt+=1
     print(k,Q,cnt)

if __name__ == "__main__":
    examples()
    elementary()
    print("passed",dict(test()))
```
