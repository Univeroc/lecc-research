# 真实三列表二口件离两行强制换位有多近

2026-12-31 主线委派，2027-01-01 本机完成。分支自查，未独立审查。全文和三个源码合装于本文件。附录另列全部 344 份带口解。下文不假设 LECC。

## 结果与边界

取连通无自环三正则 Class-1 母图 $H$，删去有身份的边 $01$，留下左右口。记内部图为 $G$，点数按 $H$ 计算，不计两片外叶。平行边各自有身份。内部每边均带任意静态三元表。下文 $12$ 作为端色对表示 $(1,2)$，作为点对表示边 $1$–$2$，作为色集表示 $\{1,2\}$，按上下文区分。$R(x,y)$ 表示一份内部正常着色同时在 0 避开 $x$、在 1 避开 $y$。可给两个口各接一条悬边，查询时各取指定表内色。规范三乘三矩阵使用端表 $P=123$，$M_{xy}$ 计固定这两个端色的内部解数。未固定端色时，同一内部解可能贡献多个格子。普通色与真色分开。所有普通三染两端缺行相同，因为每行覆盖的点数为偶数，而全图只有这两处缺行。母图普通见证可任意同步换名。

| 检验 | 所得结论 | 核验方式 |
|---|---|---|
| 同时禁 $11,22$ 最小需要多大 | 可有重边时恰六点，要求简单时恰十点。两种上界都用四色域。下界允许任意多真色 | §1 任意余表的充分证书，C++ 全部小阶筛查。§2 实例逐解核对 |
| 六点能否把第二个出口也压掉 | 所有命中都落在同一带根母图，配表有充要形式。仅禁 $11,22$，两行的换位解各至多占 $1/5$，可同时取等 | §2 手证及有限整数计数，一件由 Lean 核对九格 |
| 任意阶，两个对角格都禁时能否再禁任意一格 | 若 §3 的带符号多项式不恒零，不能。更一般地，对任意两端表均推出旧稿的 53 矩阵强判据 | 手证，六项代数后果以 Lean 检查 |
| 每行逃离换位的解能否有统一正比例 | 即使两端表相同、全部九格可用、母图简单且普通可染，两行的换位比例也能同时趋于 1 | §4 显式计数族，有限项复算 |

**没有找到真实强制换位或 LECC 反例。** 计数比例指固定入口后，均匀计带出口的完整解。§4 的族没有假定两对角格都禁。简单母图的十点见证有二边割。本文的小阶最小性不包括另有缺度的任意次三度图，也没有给三边连通母图的最小值。

### 证明前的三道检查

在线检查　先读完静态表，再按两个指定真色的整套出现位置选择接回哪一色。余图的递归充分条件不使原图获得在线策略。  
核定向检查　用普通分解、有限匹配、带符号求和。无须给非二部线图构造核完美定向。  
DP 检查　每条边两端和同一真色的所有出现共享名字与插值变量。不能将邻接约束逐对扭转。

### 已有结论和本轮改动

[旧 P0](../A53/P0.md) 的 Bip6 已经同时禁掉两格。[第一类稿 §7.16](../A53/P0_FIRST_OBSTRUCTION.md) 说明两个确定输出错名可导出反例，末尾的三口抽象数据没有真实实现。[一般稿 §5.3](LECC_RETHINK_GENERAL.md) 的四点关系有一行错名强制，唯一完美匹配为换位，但另一输入仍有三个输出。旧 [十点 D1 检验](../A53/D1_10_RESULTS.md) 是四色域、三边连通母图、两种不交禁对，不含这里允许的两个对角禁格。旧 [整图计数稿](../A53/P0_FULL_COUNTS.md) 研究了整图压缩前后的计数比较。下面分别检验最小阶、额外禁格和同一张表中的条件频数。

## 1　任意色域下的最小阶证书

**有限结论。** 若 $11,22$ 同时禁止，则至多六点的母图只能是下列六点型。按下列边序，两个目标色的支撑掩码只能为 63、207，允许两色交换。八点简单母图无例外。

$$
02,\ 03,\ 14,\ 15,\ 24,\ 24,\ 35,\ 35 .
$$

**为何可覆盖全部色域。** 先只给每条边记两个比特，分别表示是否含 1、2，写其支撑为 $S,T$。令 $D$ 为所有接触口点的内边。试接 $11$ 时，先在 $S\setminus D$ 上取匹配 $I$ 用 1，再在 $T\setminus I$ 上取匹配 $J$ 用 2。删去已染边，其余每边都禁用 1、2 后仍有恰好

$$
h_e=3-\mathbf1_{e\in S}-\mathbf1_{e\in T}
$$

项。只要能对任意这样的余表完成即可。试接 $22$ 时对调 $S,T$。枚举时只用极大匹配，每一处成功都是充分见证。程序没有从某一处失败断言不可染。

**余图检验。** 在余边冲突图中，$U$ 是余边集，$b,d$ 分别标记余量至少 2、至少 3。所有邻接按不同边身份计，平行边对只冲突一次。以下规则按余边数递归。

1. 若某项余量为一，先染该边，其每个邻边余量减一，降到零则放弃这次尝试。若某项余量严格多于当前邻边数，则删它，最后贪心补回。
2. 否则每项至少二。对每个非空子集 $F\subseteq U$，要能找到 $F$ 中一份非空匹配 $J$，删去 $J$、将 $F\setminus J$ 的余量各减一后递归通过。代码试遍 $F$ 中极大匹配。对每个 $F$ 可以各选不同的 $J$。

正确性用归纳。把实际剩余表缩至标记大小，任选一个还出现的真色，以它的全部出现位置作 $F$。取证书给的 $J$ 染此色，在其余表去掉它，递归即可。单项和贪心两条也只用余量下界。递归查询缓存时已无单项，故只须 $U,d$ 两掩码。**此处的全称量词正是下界无需固定调色板的理由。**

**母图覆盖。** 含根边的普通匹配重命名为 $01,23,45,\ldots$，枚举另两个点集完美匹配，允许重合。删根后检查连通，因根在两行交替圈上不会成桥。保留端点集 $\{0,1\}$ 的全部顶点排列取字典序最小边列，平行边在随后分配列表时仍逐条编号。八点时还要求含根的整图简单。$m=3n/2-1$ 条内边的两个支撑有 $2^m(2^m+1)/2$ 种无序选择，包含相等与空集。

| 内点数 | 允许母图 | 带根同构类 | 每类支撑对 | 两方向均未给证书的总数 |
|---:|---|---:|---:|---:|
| 2 | 可重边 | 1 | 10 | 0 |
| 4 | 可重边 | 3 | 528 | 0 |
| 6 | 可重边 | 12 | 32,896 | 1 |
| 8 | 简单 | 14 | 2,098,176 | 0 |

唯一剩项为上面的边列和掩码，最低位对应第一边。§2 证明这个剩项确实能同时禁两格。见附录 C++，没有依赖 SAT 的 UNSAT 结论。

## 2　实际配表和整套解

### 2.1　六点的全部双对角禁格配表

按 §1 的剩项，称 $02,14$ 为支路 1 的左右臂，$03,15$ 为支路 2 的左右臂。交换两目标色或两支使支路 $i$ 的中间双边都含 $i$、不含另一个目标色。两臂分别为 $12p_i,12q_i$，其中 $p_i,q_i$ 均在 $12$ 外。

**充要条件**为每个 $i$ 均满足
$$
p_i\ne q_i,\qquad L_{i,1}=L_{i,2}=\{i,p_i,q_i\}.
$$

必要性只需用 $11$ 被禁。任一支路若能在双臂分别用 $p_i,q_i$ 后补完，另一支路双臂都用 2，总能补完。一方面两口点各见互异的 $1,2$ 和一个外色，另一方面另一束两条余表各至少两项，能取不同色。故两支都不能如此补完。每束两条内边删去两臂颜色后至少各剩一项，不能取异色只可能同为单点。两臂外色须不同，且两张三表都含这两个外色及 $i$。

反过来，外口都取 1 时，支路 2 两臂只能在 $2,p_2$ 和 $2,q_2$ 内取值，均属中间束表。若不同，束内只剩一种色，故两臂必同为 2。这使支路 1 两臂分别取 $p_1,q_1$，同样冲突。同理交换两支和 1、2 排除 $22$。

**完整关系。** 每个束的两臂取 $u,v$ 时，记 $h=|\{i,p_i,q_i\}\setminus\{u,v\}|$，束内有 $h(h-1)$ 种有序取法。每格遍历四臂选择，在两口点分别筛掉冲突后，把两束取法数的积求和。第三个端色记 3，四个外色连同 3 至多五个外部名字，故逐一取 $p_1,q_1,p_2,q_2\in\{3,4,5,6,7\}$、每支两者不同，$20^2=400$ 次覆盖全部相等关系。附录 Python 直接逐边核查。仅 $11,22$ 为零，$M_{12}=M_{21}=4$，两行的第三列分别在 $\{16,20,24\}$ 中。因此每个换位比例都至多 $4/(4+16)=1/5$。用下例的左右反向即同时取等。

选与旧 Bip6 不同的配表，边序沿用 §1。此表按物理位置把含 2 的束写在前面，将两支互换即可按上文的 $i$ 编号。

~~~text
边        02   03   14   15   24   24   35   35
表       123  123  124  124  234  234  134  134
普通色     1    2    1    2    2    3    1    3
~~~

普通两端都缺 3。内部正常解 120 份，带口解 160 份。矩阵是
$$
M_6=\begin{pmatrix}0&4&20\\4&0&20\\16&16&80\end{pmatrix}.
$$
普通统一三表时每个对角格 8 份，非对角格全零。这里用到的双边图形与旧例同构，旧例两侧的外色各自不同，本例每一侧的外色相同。

### 2.2　最小简单母图见证

~~~text
边        05   06   53   54   67   68   32   79   21   24   34   78   89   91
表       123  123  123  123  123  123  134  234  123  134  124  124  234  123
普通色     1    2    2    3    1    3    3    3    1    2    1    2    1    2
~~~

补 $01$ 取普通色 3。母图简单三正则，$05,21$ 是分离 $2,3,4,5$ 的二边割。两口同时给 $P$，内部解、带口解均有 184 份。直接固定端色枚举和先染内部再投影得出的**每格解集合**相等。普通统一三表每个对角格 8 份。

还可手算。两条支路的四点内部各是 $K_4$ 删一边。左右接头分别为 $(05,21)$ 和 $(06,91)$。依次取两个接头色为行列，得到
$$
A=\begin{pmatrix}2&4&0\\2&8&2\\0&2&0\end{pmatrix},\quad
B=\begin{pmatrix}8&2&2\\4&2&0\\2&0&0\end{pmatrix}.
$$
例如第一支在左取 $x$，右取 $y$。对 $53,54$ 从 $123\setminus\{x\}$ 取有序异色 $i,j$，对 $23,24$ 从 $134\setminus\{y\}$ 取有序异色 $k,l$。要求 $i\ne k,j\ne l$，每种计 $|124\setminus\{i,j,k,l\}|$。第二支把 $134$ 改为 $234$。两支只在口点互相约束，故
$$
M_{xy}=\sum_{|\{x,a,b\}|=|\{y,c,d\}|=3} A_{ac}B_{bd},\quad a,b,c,d\in P,\qquad
M_{10}=\begin{pmatrix}0&4&24\\4&0&24\\20&20&88\end{pmatrix}.
$$
两张实例都满足原 53 强判据。补 $01$ 给表 $123$ 后，实际解数分别为 80、88。这排除了“简单母图至少保留两个对角格”的加强。

## 3　任意阶的二次多项式判据

**手证。** 将各真色视为代数独立变量 $z_c$，系数域取有理数。写 $a,b$ 等表示相应变量。端口可查询任意真色，包括未在内部出现的名字。每点固定三条关联位置的顺序，端口也占一个位置。记 $n=|V(H)|$，$m=|E(G)|=3n/2-1$。定义
$$
F=\prod_{v\in V(H)}\Delta(t_{v1},t_{v2},t_{v3}),\qquad
\Delta(i,j,k)=(j-i)(k-i)(k-j).
$$
每条内边两端用同一个变量 $t_e$，两个端口分别用 $X,Y$。内边泛函 $\ell_e$ 是除以 $\prod_{c\in L_e}(t_e-z_c)$ 取余后读二次项系数，作用在幂次 $0,1,2,3,4$ 上分别为
$$
0,\ 0,\ 1,\ s_e,\ s_e^2-\sigma_{2,e},\qquad
s_e=\sum_{c\in L_e} z_c,\quad \sigma_{2,e}=\sum_{\{c,d\}\subset L_e} z_c z_d.
$$
定义
$$
Q(X,Y)=(-1)^{n/2}\Big(\prod_{e\in E(G)}\ell_e\Big) F .
$$
由单变量拉格朗日插值，$\ell_e f=\sum_{c\in L_e} f(z_c)/\prod_{d\in L_e\setminus\{c\}}(z_c-z_d)$。所以禁对 $(x,y)$ 一定满足 $Q(z_x,z_y)=0$。这个等式是多项式恒等式，可以再令某些真色数值相同。逆向只用非零推出有解。不能从抵消推出无解。

### 3.1　对称性及线性项

给母图普通色 $-1,0,1$，根边固定 1。普通解的符号为各点相对于递增顺序的局部排列符号之积。$N$ 为这些解的符号和，$N_e$ 为其中 $e$ 也取 1 的符号和。整体换名在偶数个点同时作用，不改变乘积符号。则
$$
\boxed{Q(X,Y)=N(X^2+XY+Y^2)+B(X+Y)+C,\qquad
2B=\sum_e (3N_e-N)s_e.} \tag{1}
$$
$C$ 为真色的齐次二次多项式，允许为零。

**最高次。** $F$ 总次数 $3n=2m+2$。每个内变量最多四次，泛函至少消耗二次。故 $Q$ 的总次数为二或整体为零，$X,Y$ 的二次系数不随表变化，一次系数只能是各 $s_e$ 的线性组合。先把每条边的取余三次式都设为 $t^3-t$，可暂时不管实际表之间是否共享色名。此时在普通网格上，异色端对由奇偶性给零。同色端对 $(j,j)$ 对应根边普通色 $j$，内边插值分母是闭图分母去掉一项 $d_j=3j^2-1$。闭图中每色出现 $n/2$ 次，分母为 $(-4)^{n/2}$，分子为 $2^n$ 乘局部符号积，故归一化后为 $Nd_j$。九格唯一确定每变量次数至多二的多项式，得到 $N(X^2+XY+Y^2-1)$。

**一次项。** 只把内边 $e$ 的取余式改为 $t^3-\varepsilon t^2-t$，其二阶基本对称函数仍是 $-1$。取关于 $\varepsilon$ 的一次系数，这等于在 $e$ 读 $[t_e^3]$，因为四次的泛函值为 $1+\varepsilon^2$。由次数，这时端口只剩 $\alpha_e X+\beta_e Y$，没有常数项。其余内边均用普通网格。

给两个口设 $(1,-1)$，先不求和 $e$。对每项未直接撞色的赋色，在 $e$ 两端各用唯一缺色补作两个虚口。四个口的每色重数须为偶数。故新增两缺色为 $1,-1$，顺序未定。与 $t_e$ 相关的因子正比于 $t_e^2(t_e^2-1)$，没有三次项。这给出 $\alpha_e=\beta_e$。此处允许 $e$ 接触任一端口甚至与根平行，按关联位置计数仍成立。

改给 $(1,1)$，两缺色必相同，记为 $j$。这些赋色与普通闭图根色为 1 且 $e$ 色为 $j$ 的解一一对应。令
$$
l_j(t)=\prod_{i\in\{-1,0,1\}\setminus\{j\}}\frac{t-i}{j-i}.
$$
固定其余边后，$e$ 上的多项式恰为它在 $j$ 处的值乘 $l_j(t)^2$。原泛函给乘数 $1/d_j$，取三次项给 $2j/d_j^2$。两者之比为 $2j/d_j$，依次为 $-1,0,1$。原来每项的归一化贡献为 2 乘其符号。根为 1 时，交换另外两色给出 $j=-1,0$ 两类符号和都为 $(N-N_e)/2$。于是
$$
\alpha_e+\beta_e=2N_e-(N-N_e)=3N_e-N.
$$
这证明 (1)。这里只分析 $\ell_e$ 在独立参数下的线性项，最后再代入实际表之和。未要求实际列表能独立变动某个共享色。

### 3.2　从非零到所有端表的 53 判据

任取两张端表 $A,D$。令 $Z=(A\times D)\setminus R$，$d$ 为其中对角格数，$U$ 为所有禁格用到的名字。**若 $Q$ 不恒零，则满足下列三项之一。**

* $d=0,\ |U|\le3$。
* $d=1,\ |U|\le2$。
* $d=2$，只有这两个禁格。

这是旧 P0 的精确强判据。下证直接在全局真色上进行。$N=0$ 时，若 $B=0$ 则常数项非零，无禁格。若 $B\ne0$，任意两个零格要求两坐标之和相同，独立变量使它们只能是同一个无序对。

设 $N\ne0$。只要两格使用的名字不相交且至少一格异名，就不能同时为零。若一格为对角，令其名字取 0，另一格取 $1,-1$。若两格均异名，分别赋 $1,-1$ 和 $2,-2$。在两个多项式恒等式相减后，两坐标和相等，乘积不同，差非零，矛盾。赋值发生在取余完成以后，无分母问题。

若同名禁格有两个 $aa,bb$，相减并约去 $a-b$ 得
$$
2B=-3N(a+b),\qquad C=3Nab,\qquad 2Q(a,b)=-N(a-b)^2.
$$
第三个对角格会给 $2B$ 另一表达式，故无第三个。任何异名禁格都要同时接触 $a,b$，而最后一式恰排除它。特别地，换位格和两行的第三出口都必须真能延拓。

若只有 $aa$ 一个对角禁格，任何异名禁格都须接触 $a$。将 $Q(a,a)=Q(a,b)=0$ 相减得到 $B=-N(2a+b)$，所以另一个名字 $b$ 唯一。若无对角禁格，异名对作为无向边两两相交。两边 $ab,ac$ 迫使 $B=-N(a+b+c)$，故不能有同中心的第三个不同邻点。两两相交的边族要么共点，要么落在三角形内，结论成立。以上只借用了 $Q$ 的对称性，未声称 $R$ 总是对称。

### 3.3　真正未覆盖的输入

若 $11,22$ 被禁，比较 (1) 的逐色系数有
$$
\sum_{e:\,c\in L_e}(N-3N_e)=3N\,\mathbf1_{c\in\{1,2\}}. \tag{2}
$$
若再禁任意一格，则 $N=0$ 且 $B=C=0$。因此每种真色的支撑都要满足 (2) 左边为零。对任何没有接触两个口点中任一点的支撑连通分量，可以把该分量里的这一个名字单独换新，逐解可逆且不影响 $11,22$，再用 (2) 可知它单独的权重和也为零。

$N=0$ 不总使 (1) 失效。例取 $K_{3,3}-01$，边序 $02,03,14,15,24,25,34,35$。按边序排各点位置，根在最后。直接枚举普通解得 $N=0$，$N-3N_e$ 依次为 $0,0,0,0,6,-6,-6,6$。只把 $24$ 从 $123$ 改为 $124$ 时 $B\ne0$，九格实际计数为
$$
\begin{pmatrix}7&3&3\\3&7&3\\3&3&6\end{pmatrix}.
$$
若全同表，$Q$ 恒为零但实际关系是恒等。若在 §2 的任一见证中选一条内边，串入全同原边表的 $K_{3,3}$ 删边件，真解投影仍相同，每次延拓数乘 4。新图按原边两个位置接线，具体是用两条接头和该件的八条内边替换一条旧边。新件交换未触口的两个同岸点，另一岸三点各换两条关联边，所有列表保留，插值项变号且分母不变。故整体 $Q=0$ 也能与 $11,22$ 同禁共存。**零多项式不能判坏。** 这个例子可将同表件压回，不能充当不可约障碍。

## 4　两个条件比例同时趋于一

下面否定一条更强的定量设想。即使 $R=P^2$，也没有绝对常数 $\eta>0$ 保证两行中至少一行有 $\eta$ 比例的解不按 $1\leftrightarrow2$ 走。甚至可以取简单母图、四色域，所有内部点补口后满度。该结论不涉及先固定内部解再另选端色的分布。

以 $K_4-01$ 为底图，$02,12,23$ 及外口都给 $P=123$。将 $03,13$ 从 0 和 1 向 3 分别改为长度 $r$ 的独立链。取另一表 $D=124$。每条链从 $P$ 接线开始，逐节在 $P,D$ 间交替。若当前接线表为 $U$、下一接线表为 $V$，在两个新点之间放两条表均为 $V$ 的平行边，前后接线各接一个新点。连续两节共用中间那条接线。最后一条接到 3。

以 $1,2,$ 私有色为行列顺序。一节固定入口 $i$、出口 $j$，若 $i\in V$ 则必须 $j=i$，否则可任取 $j$。可行时恰有两种有序内解。故整链的计数矩阵为
$$
2^r T_r,\qquad
T_r=\begin{pmatrix}1&0&0\\0&1&0\\r&r&1\end{pmatrix}.
$$
也可把每一节的双边换成全表 $V$ 的 $K_4$ 删边件。右口取 $j$ 后左侧内部唯一缺 $j$，按 $K_4$ 普通三染每个 $j$ 恰有两份，故矩阵不变。这给出内点数 $4+8r$ 的简单版，多重版为 $4+4r$。普通时均沿原边同行延伸。可取两口同为 3，$02,12,23$ 依次为 $1,2,3$，两链分别一路传 2、1。

令 $r$ 是正偶数，两链出口表都是 $P$。记 $02,12,23$ 分别为 $b,c,g$，两条链的入口为 $a,d$，出口为 $e,f$。四个三元组
$$
(x,a,b),\quad (y,d,c),\quad (b,c,g),\quad (e,f,g)
$$
都须为 $P$ 的排列。最后两组给出 $\{e,f\}=\{b,c\}$。只有入口为 3 的链能改变名字，改变一次贡献因子 $r$。对九种 $x,y$，直接按 $b,c$ 的六个有序异色对、$(e,f)$ 的两个次序核对，$a,d,g$ 若存在就唯一。下表给出按改变次数分的全部选择数，附录也逐项核它。

| $x,y$ | 零次 | 一次 | 两次 |
|---|---:|---:|---:|
| $x=y$ | 2 | 0 | 0 |
| $\{x,y\}=\{1,2\}$ | 0 | 0 | 2 |
| 其余异名 | 0 | 1 | 0 |

因此
$$
M_r=4^r\begin{pmatrix}2&2r^2&r\\2r^2&2&r\\r&r&2\end{pmatrix},\qquad
\Pr(2\mid1)=\Pr(1\mid2)=\frac{2r^2}{2r^2+r+2}\longrightarrow1 .
$$
$r=2$ 时各为 $2/3$，$r=4$ 时各为 $16/19$。另取 $r=1$，此时出表为 $124$，直接代回四个点的同点异色要求，得到八点多重图或十二点简单图，矩阵对角及与 3 有关的格均为 8，$12,21$ 各为 24。两个条件比例都是 $3/5$。没有声称这是概率过半的最小例。

## 5　离强制换位还差什么

同端表 $P=123$ 时，若 $11,13,22,23$ 同时被禁，即使 $12,21$ 之一也不可行，仍足以导出坏表。给两口外端添点 $p,q$，再加边 $pq$，各留一个新悬口，全部新增表取 $P$。若左新口用 3，则旧左口与 $pq$ 分取 1、2。旧右口若有解只能取 $pq$ 的色，冲突。将三份这种件的左新口外叶合为一个顶点，右新口外叶另合为一个顶点。普通时每份旧两口同色、$pq$ 取另一色、两新口同取余色，三份整体换行使余色各异。真解在左汇点必用到 3，矛盾。这个全长表构造与 Goel 的强制大循环引理在 $k=3,m=2$ 的用法一致。

因此本轮的精确剩项可以限于 $Q\equiv0$，每个真色满足 (2) 的零和约束。**下一条可单独检验的缺口**是在无桥、两口点不相邻、删两口点后连通且不能压回同表件的核心中，能否排除 $11,22$ 同禁后再禁 $13$ 这一格。此处额外三项图形限制沿用旧稿极小违例的研究范围，未证明任意三禁格实例都可按此极小化。只禁 $11,22,13$ 未直接给强制换位。§4 不能把罕见出口当作不存在。本文没有一般静态 LECC 或其 Lean 总证明。

## 6　查新范围和核验等级

按本机日期 2027-01-01 实际联网，并复用主线 12 月 31 日 twin-ports 抓取的原稿。检索不能排除漏项，未找到可核实的一般静态解、反例或覆盖上述最小阶和带表二口公式的现成证明。未做首创权判断。

* [arXiv colouring](https://arxiv.org/search/?query=%22list%20edge%20colouring%22&searchtype=all) 和 [coloring](https://arxiv.org/search/?query=%22list%20edge%20coloring%22&searchtype=all)，另查 two-terminal、precolouring、cubic、multipoles、edge-choosability、interpolation、Alon–Tarsi。数个精确组合未命中。[Fiol 与 Vilaltella](https://arxiv.org/abs/1308.0480) 讨论普通端口奇偶性。[Goddyn 与 Spencer](https://arxiv.org/abs/1210.7944) 的适用条件涉及平面三正则及割边。[Jafari](https://arxiv.org/abs/2608.22895) 的预印本主张只覆盖特定完全图族。
* [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)及[美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)返回修订 4680。[GitHub 英式](https://api.github.com/search/repositories?q=%22list%20edge%20colouring%22&sort=updated&per_page=30)及[美式](https://api.github.com/search/repositories?q=%22list%20edge%20coloring%22&sort=updated&per_page=30)检索可读。Goldbach 目录 API 和 Goel 用户目录 API 返回 403，但可取 [Goldbach 离线连接源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[单空端色](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/PuncturedEndpointPalettes.lean)及[双色交换](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/TwoColorSwitch.lean)。第一项仍需排除 Rigid 和 Loose，第二项有极值和刚性假设，第三项只保正常性。
* 已发表的 [Galvin 定理](https://doi.org/10.1006/jctb.1995.1011)与[多重图 Lean 源码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean)有二部假设。[G8_separation](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean) 针对在线分离，[Bernshteyn 与 Kostochka](https://arxiv.org/abs/1705.04883)讨论 DP 屏障。查阅 [Ellingham 与 Goddyn 期刊记录](https://doi.org/10.1007/BF01261320)、[Schauz 的符号方法](https://arxiv.org/html/1705.00484v1)和 [Dvořák 的多项式方法](https://arxiv.org/html/2301.06571v1)。§3 直接推导所用插值和符号公式。
* Goel 的[两口预印本 v1](https://doi.org/10.5281/zenodo.25821372) 中强制多数一般定理有 $r\ge5$ 限制。§5 用的是文中单独的强制长循环构造，已经在此重证。其稀疏关系结论以 $\mathcal L_k$ 为假设。另读[异表稿](https://doi.org/10.5281/zenodo.25821409)和[交叉圈稿](https://doi.org/10.5281/zenodo.25821582)的相关限制。后者树上两口引理有内部标记和正则端假设。上述预印本按作者主张，未重编任何外部项目。

### 如何重放

在本报告同目录取 [C++](LECC_SW_REAL_PORTS.cpp)、[Python](LECC_SW_REAL_PORTS.py)、[Lean](LECC_SW_REAL_PORTS.lean)，或从下方同名代码块原样保存。Python 3.11.1 标准库，C++17 用 Clang 编译，均保持断言开启。示例为 PowerShell，输出放在自己的临时目录。

~~~powershell
clang++ -std=c++17 -O3 LECC_SW_REAL_PORTS.cpp -o "$env:TEMP\sw-real-check.exe"
& "$env:TEMP\sw-real-check.exe"
python -B LECC_SW_REAL_PORTS.py --dump
~~~

C++ 的 30 个代表仅有一行含 (207,63)，其余均报告 misses=0。Python 的 --dump 给出 160 加 184 条带口解，按实例、左右口色、依次列出的内边真色串排列。两个枚举器逐格比较整个解集。程序还在两组整数赋值下以有理数检验 (1) 含常数项的数值一致性，$C$ 由单独计算 $Q(0,0)$ 得到。链的多重版核到 $r=1,2,4$，简单版核到 $r=1,2$。发现实例时查阅 [PySAT 源码](https://github.com/pysathq/pysat/blob/master/pysat/solvers.py)，实际用 python-sat 1.9.dev27 的 CaDiCaL 逐步增加排除已有染色的子句。部分探索有时间限制，发现阶段无例或超时都未作为证明。最终验证不需要 SAT 求解器。

Lean 4.35.0，Mathlib 同版。将 Mathlib 及已编译依赖加入 LEAN_PATH，运行下行。

~~~powershell
lean -j1 -DwarningAsError=true LECC_SW_REAL_PORTS.lean
~~~

实际编译通过。equal_sum_test、shared_name、sum_constraint、two_loops、crossed、escape 处理已给定 (1) 形状后的代数步骤，公理打印为 propext、Classical.choice、Quot.sound。six_counts 用内核判定六点固定图四臂与两束的计数函数，公理仅 propext。文件没有占位。普通符号到 (1)、实际图到计数函数的翻译、最小阶程序可靠性、十点图和链族均未由 Lean 形式化。没有证明项目总目标。

## 附录　完整源码

### LECC_SW_REAL_PORTS.cpp

~~~cpp
// C++17. Rooted Class-1 cubic loopless multigraphs through six vertices,
// plus all rooted simple ones on eight. No bound on the actual palette.
// The closing edge is 01. A bit in a support denotes one labelled edge.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Edges = vector<int>; // 10*u+v, u<v

int low(int a){ return a & -a; }
int idx(int a){ int i=0; while((a>>i)!=1) ++i; return i; }
vector<Edges> matchings(int mask){
    if(!mask) return {{}};
    int a=low(mask);
    vector<Edges> out;
    for(int b=mask^a;b;b-=low(b))
        for(auto z:matchings(mask^a^low(b))){
            z.push_back(10*idx(a)+idx(low(b))); out.push_back(z);
        }
    return out;
}
set<Edges> graphs(int n){
    Edges base;
    for(int i=2;i<n;i+=2) base.push_back(10*i+i+1);
    auto m=matchings((1<<n)-1);
    set<Edges> out;
    for(auto a:m) for(auto b:m){
        if(a>b) continue;
        auto e=base;
        e.insert(e.end(),a.begin(),a.end());e.insert(e.end(),b.begin(),b.end());
        if(n==8){
            set<int> simple(e.begin(),e.end());
            if(simple.count(1) || simple.size()!=e.size()) continue;
        }
        int vis=1;
        for(int i=0;i<n;i++) for(int f:e){
            int ends=(1<<(f/10))|(1<<(f%10));
            if(vis&ends) vis|=ends;
        }
        if(vis!=(1<<n)-1) continue;
        vector<int> p(n); iota(p.begin(),p.end(),0);
        sort(e.begin(),e.end()); auto best=e;
        do{
            if(p[0]+p[1]!=1) continue;
            Edges g;
            for(int f:e){
                int u=p[f/10],v=p[f%10];
                g.push_back(10*min(u,v)+max(u,v));
            }
            sort(g.begin(),g.end());best=min(best,g);
        }while(next_permutation(p.begin(),p.end()));
        out.insert(best);
    }
    return out;
}

struct Filter {
    int m,all,arms=0,nb[2048]{};
    vector<int> match[2048];
    unordered_map<int,bool> cache;
    explicit Filter(const Edges &g):m(int(g.size())),all((1<<m)-1){
        for(int i=0;i<m;i++){
            int u=g[i]/10,v=g[i]%10;
            if(u<2) arms|=1<<i;
            for(int j=0;j<m;j++)if(i!=j && (g[j]/10==u||g[j]/10==v||g[j]%10==u||g[j]%10==v))
                nb[1<<i]|=1<<j;
        }
        match[0]={0};
        for(int s=1;s<=all;s++){
            nb[s]=nb[low(s)]|nb[s^low(s)];
            for(int r=s;r;r=(r-1)&s)
                if(!(r&nb[r]) && !(s&~(r|nb[r]))) match[s].push_back(r);
        }
    }
    // A sufficient test for arbitrary remaining lists of sizes 1,2,3.
    // U is the remaining set, b and d record >=2 and >=3 available.
    bool universal(int U,int b,int d){
        b&=U; d&=U;
        while(U){
            if(U&~b){
                int f=low(U&~b),h=nb[f]&U;
                if(h&~b)return false;
                U^=f;b&=~h|d;d&=~h;continue;
            }
            int free=0;
            for(int t=U;t;t-=low(t)){
                int f=low(t),h=U&nb[f];
                if(__builtin_popcount(h)<2+bool(d&f)){free=f;break;}
            }
            if(!free)break;
            U^=free; b&=U;d&=U;
        }
        if(!U)return true;
        // No singleton remains, so b == U. Nonempty subcalls decrease |U|.
        int key=U|(d<<11);
        if(auto it=cache.find(key);it!=cache.end())return it->second;
        for(int s=U;s;s=(s-1)&U){
            bool ok=false;
            for(int r:match[s])if(universal(U^r,U&(~s|d),d&~s)){ok=true;break;}
            if(!ok)return cache[key]=false;
        }
        return cache[key]=true;
    }
    bool one(int s,int t){
        // The first named colour is prescribed on both ports.
        for(int r:match[s&~arms]) for(int w:match[t&~r])
            if(universal(all^r^w,all&~(s&t),all&~(s|t)))return true;
        return false;
    }
    int run(){
        int misses=0;
        for(int s=0;s<=all;s++) for(int t=0;t<=s;t++)
            if(!one(s,t)&&!one(t,s)){ ++misses; cout<<"("<<s<<","<<t<<") "; assert(s==207 && t==63); }
        return misses;
    }
};
int main(){
    for(int n:{2,4,6,8}){
        auto gs=graphs(n); assert(gs.size()==(n==2?1u:n==4?3u:n==6?12u:14u)); cout<<"n="<<n<<" graphs="<<gs.size()<<endl;
        for(const auto &g:gs){
            for(int e:g) cout<<e/10<<e%10<<" ";
            Filter f(g); int z=f.run(); assert(z==int(g==Edges{2,3,14,15,24,24,35,35})); cout<<"misses="<<z<<endl;
        }
    }
}
~~~

### LECC_SW_REAL_PORTS.py

~~~python
"""Python 3.11+, no dependencies. Run with --dump for all six/ten solutions."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import sys

P = (1, 2, 3)
Q = (1, 2, 4)
W = tuple(product(P, repeat=2))

def read(edges, lists):
    return [(tuple(map(int, e)), tuple(map(int, L)))
            for e, L in zip(edges.split(), lists.split(), strict=True)]

six = read("02 03 14 15 24 24 35 35", "123 123 124 124 234 234 134 134")
ten = read("05 06 53 54 67 68 32 79 21 24 34 78 89 91",
           "123 123 123 123 123 123 134 234 123 134 124 124 234 123")
k33 = read("02 03 14 15 24 25 34 35", "123 123 123 123 124 123 123 123")

def structural(G):
    degree = Counter([0, 1])
    for (u,v), L in G:
        assert u != v and len(set(L)) == len(L) == 3
        degree.update([u,v])
    assert all(d == 3 for d in degree.values())
    reach = {0}
    for _ in degree:
        for e,_ in G:
            if reach.intersection(e):
                reach.update(e)
    assert reach == set(degree)

def states(G):
    """Generate every proper internal assignment and both sets of free names."""
    used = {u:set() for e,L in G for u in e}
    def rec(i, cols):
        if i == len(G):
            yield cols, sorted(set(P)-used[0]), sorted(set(P)-used[1])
            return
        (u,v), L = G[i]
        for z in L:
            if z not in used[u] and z not in used[v]:
                used[u].add(z)
                used[v].add(z)
                yield from rec(i+1, cols+(z,))
                used[u].remove(z)
                used[v].remove(z)
    yield from rec(0, ())

def fixed(G, x, y):
    """Precolour the ports, then use an independent edge conflict graph."""
    A = [set(e) for e,L in G]
    lists = [set(L)-({x} if 0 in e else set())-({y} if 1 in e else set())
             for e,L in G]
    nb = [{j for j,b in enumerate(A) if i!=j and a&b} for i,a in enumerate(A)]
    def rec(todo, phi):
        if not todo:
            yield tuple(phi[i] for i in range(len(G)))
            return
        options = {i: lists[i]-{phi[j] for j in nb[i] if j in phi} for i in todo}
        i = min(todo, key=lambda j: (len(options[j]), -j))
        for c in options[i]:
            yield from rec(todo-{i}, {**phi, i:c})
    return set(rec(set(range(len(G))), {}))

def matrix(G, name=None):
    structural(G)
    found = {p:set() for p in W}
    n = 0
    for col, left, right in states(G):
        n += 1
        for p in product(left,right):
            assert col not in found[p]
            found[p].add(col)
    if name:
        for p in W:
            assert fixed(G,*p) == found[p]
            if '--dump' in sys.argv and name in ('six','ten'):
                for col in sorted(found[p]):
                    print(name, *p, ''.join(map(str,col)))
    mat = [[len(found[x,y]) for y in P] for x in P]
    if name:
        print(name, "internal",n,"port-labelled",sum(map(sum,mat)),mat)
    return mat

def ordinary(G, word):
    H = [(e,P) for e,L in G]
    assert tuple(map(int,word)) in fixed(H,3,3)
    M = matrix(H)
    assert all(M[i][j] == (M[0][0] if i == j else 0)
               for i,j in product(range(3),repeat=2))
    return M[0][0]

def interpolation(G):
    """Exact numerical checks of the signed formula, independent of port counts."""
    n = (2*len(G)+2)//3
    inc = [[i for i,(e,L) in enumerate(G) if v in e] for v in range(n)]
    def delta(a,b,c):
        return (b-a)*(c-a)*(c-b)
    def num(col,x,y):
        return prod(delta(*([col[i] for i in row] + ([x] if v==0 else [y] if v==1 else [])))
                    for v,row in enumerate(inc))
    N = 0
    same = [0]*len(G)
    for c in fixed([(e,P) for e,L in G],3,3):
        sg = num(c,3,3)//(2**n)
        assert abs(sg)==1
        N += sg
        for i,z in enumerate(c):
            if z==3:
                same[i] += sg
    for z in ({1:1,2:4,3:9,4:16},{1:-5,2:1,3:3,4:8}):
        H = [(e,tuple(z[c] for c in L)) for e,L in G]
        terms = []
        for c,_,_ in states(H):
            den = prod(x-y for x,(_,L) in zip(c,H) for y in L if x!=y)
            terms.append((c,Fraction((-1)**(n//2),den)))
        def value(x,y):
            return sum(num(col,x,y)*wt for col,wt in terms)
        b2 = sum((3*d-N)*sum(L) for d,(_,L) in zip(same,H))
        K = value(0,0)
        for x,y in product([*z.values(),0], repeat=2):
            assert 2*value(x,y)==2*N*(x*x+x*y+y*y)+b2*(x+y)+2*K
        if G in (six,ten):
            assert b2 == -3*N*(z[1]+z[2])
    print("N",N,"W",[N-3*d for d in same])

def chain_graph(n, simple=False):
    # K4 minus 01, two spokes to 3 are replaced by n double-edge units.
    G = [((0,2),P),((1,2),P),((2,3),P)]
    nxt = 4
    for u in (0,1):
        prev, L = u,P
        for _ in range(n):
            G.append(((prev,nxt),L))
            L = Q if L==P else P
            if simple:
                G.extend([((nxt+i,nxt+j),L) for i,j in
                          ((0,2),(0,3),(1,2),(1,3),(2,3))])
            else:
                G.extend([((nxt,nxt+1),L)]*2)
            prev = nxt+1
            nxt += 4 if simple else 2
        G.append(((prev,3),L))
    return G

def skeleton():
    # Enumerate the 7 labelled positions of the compressed K4 minus 01.
    H = {p:Counter() for p in W}
    for x,y in W:
        for b,c,g,a,d,e,f in product(P,repeat=7):
            if any(len(set(t))!=3 for t in [(x,a,b),(y,d,c),(b,c,g),(e,f,g)]):
                continue
            if (a==3 or a==e) and (d==3 or d==f):
                H[x,y][int(a!=e)+int(d!=f)]+=1
    for x,y in W:
        expected = {0:2} if x==y else {1:1} if 3 in (x,y) else {2:2}
        assert H[x,y]==expected
    print("skeleton", [dict(H[p]) for p in W])

def family():
    # All equality patterns on p1,q1,p2,q2, including the distinguished 3.
    hist = Counter()
    for p,q,r,s in product(range(3,8),repeat=4):
        if p==q or r==s:
            continue
        G = list(zip((e for e,L in six),
            [(1,2,z) for z in (p,r,q,s)] + [(1,p,q)]*2 + [(2,r,s)]*2))
        M = matrix(G)
        assert M[0][0]==M[1][1]==0 and M[0][1]==M[1][0]==4
        assert min(M[2]) and M[0][2] and M[1][2]
        hist[M[0][2],M[1][2]]+=1
    print("six tight family",sorted(hist.items()))
    assert min(max(a,b) for a,b in hist)==16

def ten_branches():
    A = matrix(read("02 03 12 13 23","123 123 134 134 124"))
    B = matrix(read("02 03 12 13 23","123 123 234 234 124"))
    print("ten branches", A,B)
    return [[sum(A[a][c]*B[b][d] for a,b,c,d in product(range(3),repeat=4)
                 if len({i,a,b})==len({j,c,d})==3)
             for j in range(3)] for i in range(3)]

def main():
    for G,name,word,expected in [
        (six,"six","12122313",[[0,4,20],[4,0,20],[16,16,80]]),
        (ten,"ten","12231333121212",[[0,4,24],[4,0,24],[20,20,88]]),
        (k33,"k33","12122331",[[7,3,3],[3,7,3],[3,3,6]])]:
        print("ordinary per diagonal",ordinary(G,word))
        assert matrix(G,name)==expected
        interpolation(G)
    assert len({frozenset(e) for e,L in ten}|{frozenset((0,1))})==15
    assert ten_branches()==matrix(ten)
    family()
    skeleton()
    for n in (1,2,4):
        T = [[2,6,2],[6,2,2],[2,2,2]] if n==1 else [
             [2,2*n*n,n],[2*n*n,2,n],[n,n,2]]
        assert matrix(chain_graph(n),"chain"+str(n))==[[a*4**n for a in row] for row in T]
        if n<=2:
            G = chain_graph(n,True)
            assert len({frozenset(e) for e,L in G}|{frozenset((0,1))})==len(G)+1
            assert matrix(G,"simple"+str(n))==[[a*4**n for a in row] for row in T]
    print("OK")

if __name__ == "__main__":
    main()
~~~

### LECC_SW_REAL_PORTS.lean

~~~lean
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-! Local consequences of the signed interpolation formula, and a kernel
check for the six-internal-vertex witness. No unproved graph result is used
by the finite calculation. -/
namespace LECC.SWRealPorts
section
variable {K : Type} [CommRing K] [IsDomain K]

def q (A B C x y : K) := A * (x^2 + x*y + y^2) + B*(x+y) + C

theorem equal_sum_test {A B C x y u v : K} (nz : A ≠ 0)
    (s : x+y = u+v) (p : x*y ≠ u*v)
    (f : q A B C x y = 0) (g : q A B C u v = 0) : False := by
  have h : A*(x*y-u*v) = 0 := by
    calc
      _ = q A B C u v - q A B C x y +
          (A*(x+y+u+v)+B)*((x+y)-(u+v)) := by unfold q; ring
      _ = 0 := by rw [f,g,s]; ring
  exact mul_ne_zero nz (sub_ne_zero.mpr p) h

theorem shared_name {A B C a b c : K} (bc : b ≠ c)
    (ab : q A B C a b = 0) (ac : q A B C a c = 0) :
    A*(a+b+c) + B = 0 := by
  have h : (b-c) * (A*(a+b+c)+B) = 0 := by
    calc
      _ = q A B C a b - q A B C a c := by unfold q; ring
      _ = 0 := by rw [ab,ac,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr bc)

theorem sum_constraint {A B C a b : K} (ne : a ≠ b)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) :
    3*A*(a+b) + 2*B = 0 := by
  have h : (a-b) * (3*A*(a+b) + 2*B) = 0 := by
    calc
      _ = q A B C a a - q A B C b b := by unfold q; ring
      _ = 0 := by rw [ha,hb,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

theorem two_loops {A B C a b : K} (ne : a ≠ b)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) (x y : K) :
    2*q A B C x y =
    A*(2*(x^2+x*y+y^2) - 3*(a+b)*(x+y) + 6*a*b) := by
  have h := sum_constraint ne ha hb
  calc
    _ = A*(2*(x^2+x*y+y^2) - 3*(a+b)*(x+y) + 6*a*b) +
        2*q A B C a a + (x+y-2*a)*(3*A*(a+b)+2*B) := by unfold q; ring
    _ = _ := by rw [ha,h]; ring

theorem crossed {A B C a b : K} (ne : a ≠ b) (nz : A ≠ 0)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0) :
    q A B C a b ≠ 0 := by
  have eq : 2*q A B C a b = -A*(a-b)^2 := by
    rw [two_loops ne ha hb]; ring
  intro h
  rw [h,mul_zero] at eq
  exact mul_ne_zero (neg_ne_zero.mpr nz) (pow_ne_zero 2 (sub_ne_zero.mpr ne)) eq.symm

theorem escape {A B C a b c : K} (ne : a ≠ b) (nz : A ≠ 0)
    (ha : q A B C a a = 0) (hb : q A B C b b = 0)
    (ca : c ≠ a) (mid : 2*c ≠ 3*b-a) : q A B C a c ≠ 0 := by
  have eq : 2*q A B C a c = A*(c-a)*(2*c-(3*b-a)) := by
    rw [two_loops ne ha hb]; ring
  intro h
  rw [h,mul_zero] at eq
  exact mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr ca)) (sub_ne_zero.mpr mid) eq.symm
end

-- Each inner pair is a labelled pair of parallel edges with the same list.
def pairs (p : List Nat) (u v : Nat) : Nat :=
  ((p.filter fun z => z != u && z != v).flatMap fun z =>
    p.filter fun w => w != u && w != v && w != z).length

def count (x y : Nat) : Nat := Id.run do
  let mut total := 0
  for a in [1,2,3] do
    for b in [1,2,3] do
      for c in [1,2,4] do
        for d in [1,2,4] do
          if a != x && b != x && a != b && c != y && d != y && c != d then
            total := total + pairs [2,3,4] a c * pairs [1,3,4] b d
  return total

set_option maxHeartbeats 2000000 in
theorem six_counts :
    [1,2,3].map (fun x => [1,2,3].map (count x)) =
      [[0,4,20],[4,0,20],[16,16,80]] := by decide +kernel

#print axioms equal_sum_test
#print axioms shared_name
#print axioms sum_constraint
#print axioms two_loops
#print axioms crossed
#print axioms escape
#print axioms six_counts
end LECC.SWRealPorts
~~~

## 附录　六点和十点见证的全部带口解

每行依次为实例、左色、右色、按 §2 表头顺序排列的内边色串。平行边按表中的位置区分。

~~~text
six 1 2 32142413
six 1 2 32142431
six 1 2 32144213
six 1 2 32144231
six 1 3 23123414
six 1 3 23123441
six 1 3 23124314
six 1 3 23124341
six 1 3 32122413
six 1 3 32122414
six 1 3 32122431
six 1 3 32122434
six 1 3 32122441
six 1 3 32122443
six 1 3 32124213
six 1 3 32124214
six 1 3 32124231
six 1 3 32124234
six 1 3 32124241
six 1 3 32124243
six 1 3 32142413
six 1 3 32142431
six 1 3 32144213
six 1 3 32144231
six 2 1 13422314
six 2 1 13422341
six 2 1 13423214
six 2 1 13423241
six 2 3 13122314
six 2 3 13122341
six 2 3 13122414
six 2 3 13122441
six 2 3 13123214
six 2 3 13123241
six 2 3 13123414
six 2 3 13123441
six 2 3 13124214
six 2 3 13124241
six 2 3 13124314
six 2 3 13124341
six 2 3 13422314
six 2 3 13422341
six 2 3 13423214
six 2 3 13423241
six 2 3 31122434
six 2 3 31122443
six 2 3 31124234
six 2 3 31124243
six 3 1 12243413
six 3 1 12243431
six 3 1 12244313
six 3 1 12244331
six 3 1 12422313
six 3 1 12422314
six 3 1 12422331
six 3 1 12422334
six 3 1 12422341
six 3 1 12422343
six 3 1 12423213
six 3 1 12423214
six 3 1 12423231
six 3 1 12423234
six 3 1 12423241
six 3 1 12423243
six 3 2 12142313
six 3 2 12142331
six 3 2 12142413
six 3 2 12142431
six 3 2 12143213
six 3 2 12143231
six 3 2 12143413
six 3 2 12143431
six 3 2 12144213
six 3 2 12144231
six 3 2 12144313
six 3 2 12144331
six 3 2 12412334
six 3 2 12412343
six 3 2 12413234
six 3 2 12413243
six 3 3 12122313
six 3 3 12122314
six 3 3 12122331
six 3 3 12122334
six 3 3 12122341
six 3 3 12122343
six 3 3 12122413
six 3 3 12122414
six 3 3 12122431
six 3 3 12122434
six 3 3 12122441
six 3 3 12122443
six 3 3 12123213
six 3 3 12123214
six 3 3 12123231
six 3 3 12123234
six 3 3 12123241
six 3 3 12123243
six 3 3 12123413
six 3 3 12123414
six 3 3 12123431
six 3 3 12123434
six 3 3 12123441
six 3 3 12123443
six 3 3 12124213
six 3 3 12124214
six 3 3 12124231
six 3 3 12124234
six 3 3 12124241
six 3 3 12124243
six 3 3 12124313
six 3 3 12124314
six 3 3 12124331
six 3 3 12124334
six 3 3 12124341
six 3 3 12124343
six 3 3 12142313
six 3 3 12142331
six 3 3 12142413
six 3 3 12142431
six 3 3 12143213
six 3 3 12143231
six 3 3 12143413
six 3 3 12143431
six 3 3 12144213
six 3 3 12144231
six 3 3 12144313
six 3 3 12144331
six 3 3 12213434
six 3 3 12213443
six 3 3 12214334
six 3 3 12214343
six 3 3 12243413
six 3 3 12243431
six 3 3 12244313
six 3 3 12244331
six 3 3 12412334
six 3 3 12412343
six 3 3 12413234
six 3 3 12413243
six 3 3 12422313
six 3 3 12422314
six 3 3 12422331
six 3 3 12422334
six 3 3 12422341
six 3 3 12422343
six 3 3 12423213
six 3 3 12423214
six 3 3 12423231
six 3 3 12423234
six 3 3 12423241
six 3 3 12423243
six 3 3 21123434
six 3 3 21123443
six 3 3 21124334
six 3 3 21124343
six 3 3 21213434
six 3 3 21213443
six 3 3 21214334
six 3 3 21214343
ten 1 2 23131242312431
ten 1 2 23132143312421
ten 1 2 23311212342431
ten 1 2 23312113342421
ten 1 3 23131232212431
ten 1 3 23131232214431
ten 1 3 23131232242431
ten 1 3 23131242212431
ten 1 3 23132133212421
ten 1 3 23132133214421
ten 1 3 23132133242421
ten 1 3 23132143212421
ten 1 3 23311212232431
ten 1 3 23311212234431
ten 1 3 23311212242431
ten 1 3 23311242232431
ten 1 3 23312113232421
ten 1 3 23312113234421
ten 1 3 23312113242421
ten 1 3 23312143232421
ten 1 3 32121333214241
ten 1 3 32121333214421
ten 1 3 32123132214431
ten 1 3 32123134214231
ten 1 3 32211313234241
ten 1 3 32211313234421
ten 1 3 32213112234431
ten 1 3 32213114234231
ten 2 1 31122334214123
ten 2 1 31123232214143
ten 2 1 31212314234123
ten 2 1 31213212234143
ten 2 3 13231232214431
ten 2 3 13231232241431
ten 2 3 13232133214421
ten 2 3 13232133241421
ten 2 3 13321212234431
ten 2 3 13321242231431
ten 2 3 13322113234421
ten 2 3 13322143231421
ten 2 3 31122333214121
ten 2 3 31122333214141
ten 2 3 31122333214421
ten 2 3 31122334214121
ten 2 3 31123232214131
ten 2 3 31123232214141
ten 2 3 31123232214431
ten 2 3 31123234214131
ten 2 3 31212313234121
ten 2 3 31212313234141
ten 2 3 31212313234421
ten 2 3 31212314234121
ten 2 3 31213212234131
ten 2 3 31213212234141
ten 2 3 31213212234431
ten 2 3 31213214234131
ten 3 1 21132334212123
ten 3 1 21132334214123
ten 3 1 21132334242123
ten 3 1 21132343312142
ten 3 1 21132344212123
ten 3 1 21133232212143
ten 3 1 21133232214143
ten 3 1 21133232242143
ten 3 1 21133242212143
ten 3 1 21133244312132
ten 3 1 21312313342142
ten 3 1 21312314232123
ten 3 1 21312314234123
ten 3 1 21312314242123
ten 3 1 21312344232123
ten 3 1 21313212232143
ten 3 1 21313212234143
ten 3 1 21313212242143
ten 3 1 21313214342132
ten 3 1 21313242232143
ten 3 2 21132334142123
ten 3 2 21132343312121
ten 3 2 21132343312141
ten 3 2 21132343312421
ten 3 2 21132344312121
ten 3 2 21133232142143
ten 3 2 21133242312131
ten 3 2 21133242312141
ten 3 2 21133242312431
ten 3 2 21133244312131
ten 3 2 21312313342121
ten 3 2 21312313342141
ten 3 2 21312313342421
ten 3 2 21312314342121
ten 3 2 21312344132123
ten 3 2 21313212342131
ten 3 2 21313212342141
ten 3 2 21313212342431
ten 3 2 21313214342131
ten 3 2 21313242132143
ten 3 3 12231333141242
ten 3 3 12231333214241
ten 3 3 12231333214421
ten 3 3 12231333241241
ten 3 3 12231333241421
ten 3 3 12233132214431
ten 3 3 12233132241431
ten 3 3 12233134141232
ten 3 3 12233134214231
ten 3 3 12233134241231
ten 3 3 12321313234241
ten 3 3 12321313234421
ten 3 3 12321343131242
ten 3 3 12321343231241
ten 3 3 12321343231421
ten 3 3 12323112234431
ten 3 3 12323114234231
ten 3 3 12323142231431
ten 3 3 12323144131232
ten 3 3 12323144231231
ten 3 3 21132333142142
ten 3 3 21132333212121
ten 3 3 21132333212141
ten 3 3 21132333212421
ten 3 3 21132333214121
ten 3 3 21132333214141
ten 3 3 21132333214421
ten 3 3 21132333242121
ten 3 3 21132333242141
ten 3 3 21132333242421
ten 3 3 21132334212121
ten 3 3 21132334214121
ten 3 3 21132334242121
ten 3 3 21132343212121
ten 3 3 21132343212141
ten 3 3 21132343212421
ten 3 3 21132344212121
ten 3 3 21133232212131
ten 3 3 21133232212141
ten 3 3 21133232212431
ten 3 3 21133232214131
ten 3 3 21133232214141
ten 3 3 21133232214431
ten 3 3 21133232242131
ten 3 3 21133232242141
ten 3 3 21133232242431
ten 3 3 21133234142132
ten 3 3 21133234212131
ten 3 3 21133234214131
ten 3 3 21133234242131
ten 3 3 21133242212131
ten 3 3 21133242212141
ten 3 3 21133242212431
ten 3 3 21133244212131
ten 3 3 21312313232121
ten 3 3 21312313232141
ten 3 3 21312313232421
ten 3 3 21312313234121
ten 3 3 21312313234141
ten 3 3 21312313234421
ten 3 3 21312313242121
ten 3 3 21312313242141
ten 3 3 21312313242421
ten 3 3 21312314232121
ten 3 3 21312314234121
ten 3 3 21312314242121
ten 3 3 21312343132142
ten 3 3 21312343232121
ten 3 3 21312343232141
ten 3 3 21312343232421
ten 3 3 21312344232121
ten 3 3 21313212232131
ten 3 3 21313212232141
ten 3 3 21313212232431
ten 3 3 21313212234131
ten 3 3 21313212234141
ten 3 3 21313212234431
ten 3 3 21313212242131
ten 3 3 21313212242141
ten 3 3 21313212242431
ten 3 3 21313214232131
ten 3 3 21313214234131
ten 3 3 21313214242131
ten 3 3 21313242232131
ten 3 3 21313242232141
ten 3 3 21313242232431
ten 3 3 21313244132132
ten 3 3 21313244232131
~~~
