# 普通行、相交圈与局部行列式

本稿独立稿，接 [普通行 §§15–18](LECC_ROW_RESERVE.md#cycleheight)。目标为 [TargetWithWitness](GeneralListEdgeColoringSpec.lean)。手证自查，未独立复核。以下只给充分条件，一般静态猜想未闭合。

## 结论速览

| 范围 | 本稿得到的结论 |
|---|---|
| [相交圈](#binary) | 每边至多两种秩时有精确乘积 (7)。包括任意图逐边至少细分一次的情形。[三路同端点](#theta)按奇偶及单边情形完整分类。 |
| [二部块](#bip)、[平面块](#disc)、[共同 Pfaffian 定向](#pf) | 任意分支数可用逐行匹配、复数基变换和边界符号控制，均有明确适用条件。 |
| [替换比较因子](#cuts) | 按真色划分分别同步权重，即使原先所有边不可拆、原系数相消，也有可解的无界例族。 |
| [替换星上的行](#mds)和[精确检验](#exact) | 在项目旧 §19 插值框架上得到分割最小值 (12)，精确判断一个高位能否只在剩余候选中固定。可以按任意次序只固定部分边，余块用前面的相交圈判据。 |
| [整对保留](#wholepair)和[短表根](#short) | 不一定要逐边固定。可同时保留两个方向，亦可在入口避开三对端色。 |
| [方法上限](#limit) | 非二部、无非平凡紧割、每点见三张不同表的可染例族仍令全部指定高位插值相消。 |
| [验收和源码](#gap) | 11 个局部 Lean 定理通过。一般静态 LECC 和整图形式化仍待解决。 |

独立稿内含完整复算与 Lean 源码。各节编号均为本稿编号，旧稿链接用作出处或对照。

## 1　查新与输入

已查 [arXiv 美式](https://arxiv.org/search/?query=%22list+edge+coloring%22&searchtype=all)及[英式](https://arxiv.org/search/?query=%22list+edge+colouring%22&searchtype=all)、theta graph、Pfaffian orientation、oddly oriented、1-factorizations、Alon–Tarsi、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)及[英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)和近期目录，所读检索接口修订号 4680。GitHub 双拼写查询后核对 [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)仍有占位，[在线分离的实现](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)中八点图的静态指标为三，[Sonntag](https://github.com/sebthedoc/list-edge-coloring-gp/blob/main/ListEdge.lean)为特定图族。[Goel 仓库说明](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions)和 [Jafari 预印本](https://arxiv.org/abs/2608.22895)均有附加条件。未重编外部代码，未找到一般证明或以下全部带边界结论，不据此声称首创。

具体使用 [Fischer–Little, Corollary 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r45/pdf) 及 [Zhang–Li 的二部表述](https://arxiv.org/abs/1010.1113)。与 [Schauz, Theorem 2](https://arxiv.org/abs/1705.00484)、[Cimasoni–Reshetikhin §5.1](https://arxiv.org/abs/math-ph/0608070) 的匹配符号比较。对照 [Ellingham–Goddyn 题录](https://doi.org/10.1007/BF01261320)、[Dvořák](https://arxiv.org/abs/2301.06571) 和 [Gossett](https://arxiv.org/abs/2308.12706)。未用后两篇声称非零。

在线检查　必须先读整个静态表系，才能决定哪些端点分开赋权。  
核定向检查　奇定向只比较交替圈上的匹配符号，未要求线图核完美。  
DP 检查　两处同名真色须由同一编号恢复，任意对应不满足此条件。

取有限无自环多重图、普通正常 $k$ 行见证，$k\ge2$，每边表长至少 $k$。允许一个指定度 $d$ 的根，其根边只需至少 $d$ 项。无短表时可添孤根。固定所有真色的同一单射整数编号。若 $e=uv$ 上的编号可写作 $p(c)+q(c)$，其中 $p$ 在本表与 $u$ 处每张邻表的交集上分别恒定，$q$ 在 $v$ 处同理，就称该边可拆。令 $R$ 包含所有不可拆边，可多收。

**从原图到秩求和的接口。** 把根用到的行编号为末 $d$ 项。配对 $i,\bar i=k-1-i$，沿每对普通行构成的各路、偶圈一致取向，出入分别取这一对中较小、较大的秩。中间自补行保持不动。根只见一行的对令根取大秩。非根缺度点加私有叶边补齐全部漏秩，新表彼此与旧表全不交。根秩先减 $k-d$，新叶秩零，各点秩恰为从零起的连续排列。令 $t_e$ 为两端和，均小于表长。

给 $R$ 外各边端独立元 $Z_{v,e}$，在 $R$ 内置一。可拆边编码 $Y_e(c)=Z_{u,e}q(c)+Z_{v,e}p(c)$，$R$ 内直接用色号。置所有参数一恢复单射。每点每两边用 $X_e/Z_{v,e}-X_f/Z_{v,f}+b$，选常数使同真色消失，这由交集上差值相同保证。全部因子乘积的总次数为 $\sum t_e$，最高次是各点 Vandermonde 的积。取 $X^t$，再按 $R$ 外每一端的参考负秩取 Laurent 单项式，等于固定这些端秩后的局部排列号乘积之和。非零即由组合零点定理给出原图解。平行边按两端各比较一次。

下文在比较项时一律把根秩加回 $k-d$。删去 $R$ 中的桥后按连通分量 $H$ 独立处理。确实，同组两项的差在每点和零，每条边异号，桥一侧求和即知桥端秩不变。逐点固定剩在 $H$ 中的参考秩集 $S_v$，固定端口贡献的符号只差全局常数。所需各因子为
\[
 A(H,S)=\sum_{r}\prod_{v\in V(H)}\operatorname{sgn}(r_v),\qquad
 r_v:E_H(v)\overset{\sim}{\longrightarrow}S_v,\quad r_u(e)=\overline{r_v(e)} . \tag{1}
\]
点内边序与秩集顺序可任意固定。每个因子有参考项。这里删桥只用于求和，不改变实际列表。不同分量可混用下述各条。凡给出 (1) 非零的结论也可代回[原稿 §18](LECC_ROW_RESERVE.md#threepoints) 的三对插值，须在入口缩表后按该稿选择度一根。

<a id="bip"></a>
## 2　二部相交圈的充分条件

**定理 1。** 若 $H$ 二部且不含同一对端点之间三条两两内部点不交的正偶长路，则 (1) 非零。允许任意多个分支点、任意缺秩。更一般地，在一岸取补后，令 $V_i$ 为还含秩 $i$ 的点集。只需存在同一个定向，使每个 $H[V_i]$ 中每条可由两个完美匹配之对称差产生的圈，沿圈顺行的边数为奇数。

**证明。** 在一岸同时取补只是每点的固定换标。两端秩于是相同，每项是一组按秩编号的匹配 $M_i$，分别完美覆盖 $V_i$。各点的局部号之积相对参考项的变化，等于各 $M_i$ 作为两岸间双射的符号变化之积。为见此，将每岸的全部边端先按顶点分组再按秩分组，组间重排固定。两岸按实边对接的双射固定，按秩对接时正是这些匹配双射的直和。平行实边也保留身份。

对一个长度 $2s$ 的交替圈，相应匹配双射改变 $(-1)^{s-1}$。记 $\epsilon_e$ 为定向与从左到右同向时取 $1$，反之取 $-1$。顺行边数奇等价于 $\prod_{e\in C}\epsilon_e=(-1)^{s-1}$，因为沿圈恰有 $s$ 次从右至左。故每个匹配符号比等于对称差上的 $\epsilon_e$ 之积。再乘遍所有秩，每条换秩边恰出现两次，故总比为一。

无三条偶路时，按 Fischer–Little 的二部情形，简单底图有一个定向使每个圈皆奇定向。其禁形是 $K_{2,3}$ 每边插偶数个点，正好是这里的三条偶路。所有平行副本一致定向，平行二圈也满足，任一更长简单圈投影仍是简单圈。证毕。

例如可将任意多条奇长路并在两端，或取任意二部外平面图。前者的内点度二，只有原两端可能形成三路。后者无 $K_{2,3}$ 细分。原图无需二部。若 $H$ 二部平面且所有 $S_v$ 不满的点共一面，也可用一般条件。取该面为外面，每个有界面边界沿面绕行奇次同向，这可在对偶生成树上自叶向根依次定向。长偶圈包住 $n$ 个内点时，顺行数模二等于 $1+n$，由内部面求和再用欧拉公式得到。可交替的圈内所有点都在 $V_i$，且被圈内匹配覆盖，所以 $n$ 偶。

<a id="disc"></a>
## 3　非二部平面块的边界分组

**定理 2。** 设 $H$ 有平面嵌入，所有 $\deg_H(v)<k$ 的点共一面。在此面为每个缺秩置一根短线通到一个外圆，短线两两不交且不穿过图。每对非中间行 $P=\{i,\bar i\}$ 写作 $0,1$，只看 $|S_v\cap P|=1$ 的点，按这对行的缺秩短线在圆上的顺序记下该点**已有**的秩 $s_j\in\{0,1\}$。若每对行的这个循环字都交替，则 (1) 非零。每个分量可分别选择外面。只对实际构造出的同一份参考秩检查，不允许逐块独立翻转已固定的外边。

这允许三角形、任意多相交圈与有奇圈的分支块。当每对行至多两个这样的点时，交替自动成立。因为该行对在 $H$ 内的参考边一端为 0、一端为 1，每个用齐这两秩的点也各占一个，余下的单秩点两种等多。

**证明第一步，作复数基变换。** 在每个二元对上取
\[
 B=\frac1{\sqrt2}
 \begin{pmatrix}1&\mathrm i\\1&-\mathrm i\end{pmatrix},\qquad
 BB^{\mathsf T}=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
中间自补秩用一阶单位阵，合并为分块对角阵。这里转置不取共轭。把 (1) 写作各端独立排列求和，在每条边插入 $\mathbf1_{r_u=\bar r_v}=\sum_c B_{r_u,c}B_{r_v,c}$，先固定边标 $c_e$ 再逐点求和，得到
\[
 A(H,S)=\sum_{c:E(H)\to[k]}\prod_v\det B[S_v,(c_e:e\ni v)].\tag{2}
\]
$[k]$ 从零编号，列按本点边序排列。非零项恰好是普通正常行染色，且每点每个行对的使用数与参考项一致，中间行也相同。原普通行限制到 $H$ 就是一项，因为构造互补秩不会改变行对。满二元块贡献固定的 $-\mathrm i$，单元块贡献 $2^{-1/2}\mathrm i^{c_j}(-1)^{s_j c_j}$，这里 $c_j$ 为该点实际用到的本对普通行的 0 或 1。还要乘把列放回指定顺序的局部排列号。

对每一普通着色，用缺少的行填补各短线。同一行对两秩都缺时按固定顺序填，只有一秩缺时填 $1-c_j$。这样各点恰有全体 $k$ 行，定义 $\Sigma(c)$ 为各点完整局部排列号之积。把行对相邻排序，满行与缺行的位置先按组固定后再排组内。单秩点的完整排列比内部列排序多出一个可变因子 $(-1)^{c_j}$。每对行上 $w=\sum c_j$ 的奇偶固定，因为标 1 的边给出偶数个关联位置，满对点贡献数固定。于是 (2) 每个非零项为同一个非零常数乘
\[
 \Sigma(c)\prod_P \mathrm i^{w_P}(-1)^{\sum_j s_j c_j}.\tag{3}
\]

**第二步，确定平面图的边界符号。** 令 $W$ 为按圆周固定起点读得的全部短线颜色字，则
\[
 \Sigma(c)=C(-1)^{\operatorname{inv}(W)},\qquad C\in\{1,-1\}\text{ 固定}.\tag{4}
\]
以下给出含非满点的理由。将各点换成小圆盘，另从外圆一段空白区引向每个点一条窄带，带中按固定顺序平行走全部 $k$ 种行。窄带可横穿图和其他带，避开其他小圆盘，处于一般位置。小圆盘内按颜色把带的各线与各边端、短线相接。盘内不同色曲线的交叉总数奇偶给局部排列号，视两侧读序至多差一个固定符号。盘外两带相穿贡献 $k(k-1)$ 次异色交叉，一带穿一条边或短线贡献 $k-1$ 次，均不依赖选色。

合成后的曲线在大圆上的端点字为固定带端字接 $W$，每色总出现偶数次。两种不同色的总交叉奇偶只由端点交错决定。确实两弧交数模二是一个端点对之间落入另一对端点的数目模二，画弦即得，变形中交点成对改变。对两色各自的所有配对弧计和，即后一色端点在前一色端点之前的总数模二，因前一色每条弧有两个端点。再对各色对求和即整个端点字的逆序奇偶。固定带端字内部贡献不变，它与 $W$ 的交叉逆序只用各行出现数奇偶，也固定。这就证明了 (4)。

**第三步，消去边界符号。** 行对之间的逆序数固定。一个行对两项都缺时，把对应两条短线放相邻，二者各出现一次，它们和其余单项之间的逆序数之和模二固定。若某单项在双项前，贡献该单项的比特，在双项后则贡献一减该比特。所有单项合计模二只用到 $w$ 的奇偶与固定位置。双项间贡献固定。故只需算单项字 $1-c_1,\ldots,1-c_n$，把它换成 $c_1,\ldots,c_n$ 时差 $w(n-w)$ 模二，恒定。又
\[
 \operatorname{inv}(c_1\cdots c_n)
 =\sum_j(n-j)c_j-\binom w2 .
\]
由于 $n$ 偶且 $w$ 奇偶固定，
$\mathrm i^w(-1)^{\binom w2}$ 固定。于是 (3) 的全部可变部分只剩
\[
 \prod_P (-1)^{\sum_{j=1}^{n_P}(j+s_j)c_j}.\tag{5}
\]
交替时 $j+s_j$ 在本对内模二恒定，所以所有非零项相同。至少有原普通行那一项，故 (1) 非零。证毕。

**如何预先检验。** 固定普通行配对和各平面嵌入后，每对行在原图上每一条路或偶圈的定向只有一个翻转比特。各单项 $s_j$ 等于已知比特加该分量的翻转比特，根处的单行方向也只是固定一个比特。相邻两项异值是一条二元异或方程。联立全图这些方程，无矛盾即直接给出同一份参考项。此处不必计算 (1) 的任何系数。

<a id="cuts"></a>
## 4　替换比较因子，允许原先的不可拆边遍布全图

又查 arXiv 的 list edge colouring / coloring 与 Vandermonde、determinant、affine、pseudoforest、colour supports、gain graphs，核对 [Goel 颜色支撑预印本原文](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/main/paper/list_edge_colouring_colour_supports_v1.pdf) 的摘要、方法和定理范围。该稿定理 3.1 的主张已允许各非二部支撑分量为单圈，且有其他放宽。本文不把单圈支撑本身当作新覆盖范围。GitHub 目录接口曾限流，改读原仓库源码包。未独立复现该稿。

在线检查　先看清每张表及每次交集才确定权重同步的位置。  
核定向检查　只用普通行给出秩预算。  
DP 检查　同一对真色在两张表的交集上取同一特征差，任意对应时没有这条保证。

这里重新选择 $R$，**不要求它包含原稿意义的不可拆边**。$R$ 内的端权为一，外面每一处端权 $Z_{v,e}$ 独立。只需每边分别有单射编码 $Y_e$，使
\[
 \frac{Y_e(c)-Y_e(d)}{Z_{v,e}}=
 \frac{Y_f(c)-Y_f(d)}{Z_{v,f}}\qquad
 (c,d\in L(e)\cap L(f),\ e,f\ni v).\tag{6}
\]
因为这足以选择 §1 线性比较中的常数，最高次完全不变。编码不必在参数代一时还原为同一个色号，只需能在各自表上唯一读回。下述两个方法直接构造编码。$R$ 空时 (1) 是空积，不需要任何符号判别。

### 4.1　按颜色的二分划分同步差值

**定理 3。** 给每个表中每对异色 $c,d$ 各选一个函数 $h$，定义在所有真色上，取值 $0,1$，使 $h(c)\ne h(d)$。各次可以选不同函数。对这次选择建立辅助多重图 $F_h$。

* 把 $h$ 在表上非常值的实边收进来。对每个原点 $v$，这些关联边之间按“交集上 $h$ 非常值”连线，取其连通分量作为 $v$ 的各个副本。
* 每条收进来的实边仍是一条边，两端接到对应副本。只保留本次要分开的色对所在实边的连通分量。

若**每次保留的分量中每个圈都只用 $R$ 边**，则 (6) 可实现。因而当 $R$ 的各去桥分量分别满足 §2、§3 或旧稿 §17 的条件时，有完整列表解。特别地各保留分量为树时，原图和原不可拆部分的分支均无上限。

**证明。** 对每次选择 $j$ 的保留分量，给每个点副本 $w$ 取非零有理函数 $a_w$，使每条边上
\[
 D_{j,e}=Z_{u,e}a_{u'}=Z_{v,e}a_{v'} .
\]
先缩去 $R$ 内的连通部分，余下是树。从任意一点赋一，逐边乘端权之比即可。分量外令 $D_{j,e}=0$。令 $T_j$ 为各次选择独立的不定元，置
\[
 Y_e(c)=\sum_j T_jD_{j,e} h_j(c).
\]
每对异色在为自己选的那一项上有非零差。任一交集上，若 $h_j$ 为常值，它对两边差值均无贡献。否则两边在同一副本处相接，或一同在所保留的分量外，故除以端权后差值一致。证毕。

**范围。** 可先挑少数几个划分同时服务多对异色。直接取单色指标时，若每张表除了至多一个色外，其他每色在本边所处的支撑分量中所有圈都只用 $R$ 边，即满足。实际上即使本色支撑稠密，若许多相邻交集只有该色，分副本时也会断开。为一个色对服务时，别处同一划分的坏分量无妨。

### 4.2　用同一条边的平移量处理单圈

**定理 4（本稿编号）。** 对真色 $c$，在列有 $c$ 的实边组成的图中，先只缩去其中的 $R$ 边。保留剩余边身份、自环和平行边。若各所得分量至多单圈，且对同一表中两种不同真色，若对应分量都有圈，则两圈使用的未缩实边集合不同，就能实现 (6)。

**证明。** 给每条外边 $e=u v$ 随意定向 $u\to v$。令 $a_e=Z_{u,e}/Z_{v,e}$，再给一个独立平移元 $b_e$。同一边上所有色共用同一个仿射式
\[
 x_{v,c}=a_e x_{u,c}+b_e .
\]
在 $R$ 内令两端的 $x$ 相同。树分量任取一个独立起始元传播。单圈分量绕圈复合为 $x\mapsto A x+B$，$A$ 是圈上各边独立权比的正负一次幂乘积，不等于一。故唯一固定点 $B/(1-A)$ 给出一致坐标。沿树枝传播到任一点，作为各 $b_e$ 的线性式，非零系数的边集恰为该圈加上从圈到该点的唯一路。原因是绕圈时每个 $b_e$ 恰出现一次，系数为非零带号单项式。除以 $1-A$ 后沿枝传播只将旧项同乘非零数，每走一步新增一个先前未出现的平移元。

比较同一原点的两个色。只要一个来自树，私有起始元即区分。两者都来自单圈时，若缩图不同，仅凭“非零系数边集不同”不能直接比较两个缩图里的圈。可以直接看分母。每个圈上 $b_e$ 的系数均为非零 Laurent 单项式除以 $1-A$，枝边上的系数为 Laurent 单项式，其他边为零。前一种系数不可能是 Laurent 单项式，因为 $1-A$ 有两个不同项且不是单位。选在两个圈边集对称差中的一条边，即得两个坐标不同。取 $Y_e(c)=Z_{u,e}x_{u,c}$，另一端的归一化编码与该端 $x$ 相差同一常数，于是 (6) 成立。$R$ 内直接用共有坐标。证毕。

### 4.3　旧分组全部相消时的一个无界例族

对奇数 $k\ge5$，取 $K_{k,k}$，每点给关联边任一循环顺序。给每条实边 $f$ 私有名字 $x_f$，令它出现于 $f$、左端顺序紧接其后的 $k-3$ 条边及右端下一条边。每张表恰含 $k-1$ 个这样的名字，再共同放入 $0$。每个 $x_f$ 的支撑是两颗共用中心边 $f$ 的星的并，是树。由 §4.1 可取 $R$ 空。原定义却令每条 $f$ 不可拆，因为 $0,x_f$ 在两端分别都有一张邻表同时列出。原式 (17.1) 因互换同岸两点而反号，所有项相消。此族只说明新因子可以绕过旧零和，图本身二部，且直接取各自的 $x_f$ 也给出解。

更一般地，这种赋表可直接用于任意无三角形简单 $k$ 正则图，先定向每条边指定哪一头多送时需注意逐边表长。一个不需要这种平衡的版本是两头各送一条，再把每边补以 $k-4$ 个从未出现过的名字。此时任意 $k\ge4$，每个非零色支撑仍是树，旧不可拆边仍是全图。旧符号和是否为零另看图形。

<a id="binary"></a>
## 5　任意分支数的精确乘积和三路结论

### 5.1　每条边至多有一种改法

对 (1) 给每条边 $e=uv$ 一张秩表 $S_u\cap\overline{S_v}$，在另一端取补。保留参考秩。若某项被同点另一条已固定的边占用，就在本边及对端删掉这一选项，反复做完。此操作只删不可能出现的项。

**定理 5。** 当每条余下秩表大小至多二，有以下乘积公式。特别适用于任意多重图的每条边至少细分一次后形成的不可拆部分，原图里的其他实边不受此限制。

在每点用参考秩为关联边命名，若一条边有另一个可选秩，画一条从该边指向占有此秩的边的弧。出度至多一。把不在该点有向圈上的边标为固定。将每个局部有向圈上的全部实边归为一组，同一实边在两端的组取传递合并。含任何固定边的组一律不选。其余组为自由组。记 $n_B$ 为自由组 $B$ 中的局部有向圈个数，点相同但圈不同时分开计。则
\[
 \frac{A(H,S)}{\prod_v\operatorname{sgn}(r^0_v)}
 =\prod_{B\ \mathrm{自由}}\big(1+(-1)^{n_B}\big). \tag{7}
\]
没有入圈的固定边可作单边组。因而只要每个自由组的局部圈数为偶数就有完整解，这里的局部检查不涉及实际列表解。

**证明。** 一份排列改变的边所对应的弧必须在改变边上形成置换，故是若干整有向圈之并。每点每条边至多有一条出弧，两个这样的圈不会争用一条边。反过来任选若干自由组，把其中每条边换到另一秩，每点都是若干不交轮换，两端的另一秩仍互补，恰是一项。各组独立。组 $B$ 的变号指数为各局部圈长减一之和，即 $2|B|-n_B$。证毕。

与[旧稿 §13](LECC_ROW_RESERVE.md#switches)不同，这里不需要三色独有色标记，也没有另加冲突对。因此得到的是乘积和相消的充要判断。若三项以上的边仍在，可暂固定其两端秩后分别用 (7)，不同固定结果间不能默认同号。

### 5.2　支路怎样传递改变

设一条长 $\ell$ 的支路内部在 $H$ 中度二，两端可接任意多臂。若一边改变，整路改变，所有内点必交换。写首端的秩变化为 $a\to b$，则末端变化及内部符号分别为
\[
 \begin{array}{c|c|c}
 \ell&\text{末端}&\text{内部符号}\\\hline
 \text{奇}&\bar a\to\bar b&+1\\
 \text{偶}&b\to a&-1
 \end{array} \tag{8}
\]
沿前进方向读各边出端的参考秩，序列必须是 $a,\bar b,a,\bar b,\ldots$。确实经过一条实边先取补，到内点再交换，两步的变换为 $(a,b)\mapsto(\bar b,\bar a)$，做两次恒等。反过来序列满足时，在各内点交换就能实现该变化。长至少二时 $b$ 已由第二条边唯一确定。若某条支路上同奇偶位置的两个普通行既不同也不配对，便整路固定。

**选行的一个推论。** 全长表下，挑若干内部度二支路，使把它们从 $H$ 去掉后只剩森林或各圈点不交。每条所挑支路上指定一对同奇偶位置、普通行不同的边。若行号能配对而避开全部指定对，便有完整解。只须在允许配对的行号图里找覆盖偶数个全部行或奇数个除一行外全部行的匹配。随后用 (8) 固定这些支路，再用 §1 的桥及旧稿圈论证。特别地偶数 $k$ 时指定的不同禁对少于 $k-1$、奇数 $k$ 时少于 $k$ 即够，因为均匀随机配对中每个指定对出现的概率分别为 $1/(k-1),1/k$。这条推论没把短表根的行排序限制省去后再用于短表。

### 5.3　同一对端点的任意多支路

* 若全是奇长，则 (8) 使两端的变化置换互为取补换标，故同号，内部也全为正。允许长度一与平行边。
* 若全是偶长，则在首端画出所有可变化支路的 $a\to b$，要求序列合格且两端所需秩都可用。首端选择若干整有向圈即可，末端自动是反向轮换。每个长 $m$ 的有向圈给因子 $1+(-1)^m$，因为仅内部的 $m$ 个负号保留。出现奇长有向圈恰好相消。不同支路可有任意偶长。
* 更一般地，只要分支点不直接相邻，混合任意奇偶长、任意多个分支点，用 (7) 即可。

<a id="theta"></a>
### 5.4　恰三条内部不交路的完整分类

设 $H$ 就是这三路构成的 theta。改两路时只有整个简单圈交换，若为奇圈，沿圈的两秩对逐边取补，绕回后只可能为同一个互补对。于是整圈全来自同一对普通行，与两匹配的并没有奇圈矛盾。改两路只贡献正号。改三路时两端都是三轮换，符号均正，故总号只看偶路数的奇偶。

1. **零条或两条偶路**必非零。
2. **三条偶路**恰在三条可变且首端的强制变化组成三轮换时为零。这是 §5.3 的特例。
3. **一条偶路**时，若两条奇路中至少一条为单边，则必非零。两条奇路都长至少三时，恰在改三路可行时为零。可行性只查 (8) 的参考序列及两端是否均为三轮换。

证明最后一条。偶路长至少二，首端改向已确定，三轮换至多一种。若这种变化存在，设偶路为 $a\to b$，另两路依次为 $b\to c,c\to a$。末端三弧为 $b\to a,\bar b\to\bar c,\bar c\to\bar a$，必有 $b=\bar a$。于是偶路全是同一对行。$b\to c$ 那条奇路若为单边，就和偶路组成同一对普通行的奇圈，矛盾。若 $c\to a$ 为单边，则可只改两条奇路，令这条单边改成 $c\to b$，两端都交换且长奇路不变其改法。因此除参考正项和至多一个负项外另有正项。若两条奇路都不是单边，则任何改两路的变化只能改两奇路，但 $c\to b$ 已不可能，负项存在时正好完全相消。证毕。

全长表时若只有一个这种一偶两奇的困难分量，其偶路前两边在普通染色下各不相同。禁止这两行配对即可排除负项。多个分量时合并禁对，用 §5.2 的同一个匹配。这里不推论三条偶路也能如此处理。

<a id="pf"></a>
## 6　任意图上的共同 Pfaffian 定向检验

本节把 §3 的平面边界改成按行对分别检查的辅助图。沿用 §1 的查新与三行检查。所有定向仅用于匹配符号。这里必须对原实边用同一组方向，不能从若干图各自有 Pfaffian 定向直接推断。

**定理 6。** 对 (1) 中的 $H$ 任取一个定向。给定向边按所列顺序遍历，方向一致记 $+1$，相反记 $-1$。若满足下述各项，则 (1) 非零。平面嵌入不是假设。

* 中间自补行如存在，取它在 $S_v$ 中出现的点所诱导的图。要求定向在其上为 Pfaffian，即每个删去圈点后仍有完美匹配的偶圈，顺行边数为奇。
* 对每对行 $P$，令 $F$ 为有全对的点，$S=(s_1,\ldots,s_n)$ 为只有其中一个秩的点，按已有秩交替排成一列。这次 $s_j$ 表示点，已有秩比特记作 $\sigma_j$。$n$ 为偶数。取 $H[F\cup S]$，添加以下辅助结构。对扩图要求指定的定向为 Pfaffian。
* 新点顺序为
\[
 [x_0],t_1,x_1,t_2,x_2,\ldots,t_n,x_n .
\]
仅当 $|F|$ 为奇数时保留 $x_0$。相邻新点连边，另连存在的 $x_{j-1}x_j$，全部由前向后。加 $s_j\to t_j$。当 $n=0$，普通行见证使 $|F|$ 偶，只检验原诱导图。

**证明。** 有序点集上的匹配符号 $\eta(M)$ 定义为写出各匹配对后所得排列号乘各对的定向号。交换一对内的两点或交换两对都不改它。更换匹配时每个交替圈贡献负的沿圈方向号之积，因沿圈列出旧配对再循环移动一位便是新配对。故 Pfaffian 定向下所有完美匹配的 $\eta$ 一致。平行边按带身份的匹配对处理。

对 (2) 的一个非零项，每个普通行给出一个匹配。在某对行内，分别覆盖 $F\cup T$ 和 $F\cup U$，其中 $T\sqcup U=S$，不要求等大。匹配符号按 $F$ 固定顺序在前、所用单项按 $S$ 子序列在后计算。取第一行的匹配，将未用的 $s_j\in U$ 接到 $t_j$，其余新点按剩余顺序相邻配对。这合法，因为剩余个数为偶，删掉的 $t_j$ 不相邻，跨越删点的两个 $x$ 已连边。此处只需存在该补法。

用 $F,S$、新点的顺序计算扩图匹配号。把 $T$ 提到 $U$ 前所给的逆序数为 $I(U,T)=\#\{(u,t):u\in U,t\in T,\ u\text{ 在 }t\text{ 前}\}$。剩余 $U$ 与新点按直线顺序画配对弧，方向均正，匹配号由交叉奇偶给出。接线之间相交 $\binom{|U|}2$ 次。第 $j$ 条被使用的接线与新点内部配对的交数模二，等于其 $t_j$ 之前剩余新点数模二，即 $[x_0\text{ 存在}]-\#\{i<j:s_i\in U\}$ 模二。合计两项二项式抵消。故扩图匹配号为
\[
 \eta(M)(-1)^{I(U,T)+[x_0\text{ 存在}]|U|}.
\]
第二行对换 $T,U$。两个修正指数之和模二为 $|T||U|+[x_0\text{ 存在}]n$，固定，因为 $|T|,|U|$ 都与 $|F|$ 同奇偶。由扩图的 Pfaffian 性，两行原匹配号的乘积固定。

最后核对局部符号。从固定的全部实边端位顺序出发，按点归组并在点内按行对及行排序，所得排列号正是 (2) 中的列重排号之积，略去固定因子。再按行对集中，在每个行对内将所有 $F$ 的位置放在前面并依行排好，再排 $S$ 的位置。这几步用到的点集和每点每对占位数固定。剩下把单项的 0、1 行分开的重排号就是 $(-1)^{\operatorname{inv}(c_1\cdots c_n)}$，把整段单项 0 越过 $F$ 的 1 行产生 $|T||F|$ 次，奇偶固定。最后按各行的实边成对，再合回最初的固定边序。每条实边方向号只乘一次，边对互换为偶排列，所以局部列重排号的可变部分等于匹配号乘积再乘各单项字的逆序号。匹配号乘积上面已证固定。把单项处 $B$ 的因子乘回，正如 §3 得 (5)，现 $\sigma_j$ 交替，故不相消。证毕。

**两项简化。** 若每对行只有零或两个单项，则不必造辅助图。零项时只检查 $H[F]$。两项且 $|F|$ 偶时只检查 $H[F]$ 和 $H[F\cup S]$，奇时只检查两个 $H[F\cup\{s_j\}]$。两行的覆盖点集仅可能互换，上述匹配乘积仍固定。一般情况下可将所有指定偶圈的方向条件写成同一批边方向变量上的模二线性方程。列全这些圈不保证多项式时间。这个检验不要求先求 (1) 的值。

特别地，若 $H$ 是满度的整块，只须它有 Pfaffian 定向。此特例是普通完美匹配符号判据的应用。这里增加的是单项端点可变的接法。

<a id="mds"></a>
## 7　更换星上的若干行，直接得到任意 k 的表并集条件

本节独立于 §2–§6。补检 arXiv 双拼写加 GM–MDS、Reed–Solomon、determinant，Palomar 的 GM–MDS 项，核对 [Lovett 作者稿 Theorem 1.7](https://arxiv.org/pdf/1803.02523#page=5)、[Goel 局部限制原 TeX](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions) 和 [Mathlib 组合零点定理源码](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Nullstellensatz.lean)。检索不穷尽。下述充分条件由多项式线性无关定理推出，未要求某个符号和非零。

在线检查　替换哪几行及插值函数都依赖完整的静态列表。  
核定向检查　普通行的方向只指定希望占据高次位置的实边。  
DP 检查　顶点内同名真色的整列函数值须相同，任意两两对应不保证。

### 7.1　直接可查的条件

先设 $k\ge3$，全长表，各取恰 $k$ 项。可在缺度点接私有叶边补至 $k$，每条新边取全新互异的 $k$ 项表，只在旧点形成星。每处缺的普通行各用一次。取
\[
 h=\lfloor(k-1)/2\rfloor .
\]
将 $h$ 对普通行分别编号为第 $j$ 对，$0\le j<h$，余下奇数情形一行、偶数情形两行。每对行沿各路和偶圈一致定向。对每个旧点 $v$，记 $p_{v,j}$ 为第 $j$ 对的出边，$U_{v,j}$ 为该点扣去前 $j$ 对行之后的关联边集，含 $k-2j$ 条边。用 $L(I)=\bigcup_{e\in I}L(e)$。

**定理 7。** 若对每个旧点 $v$、每个 $j<h$ 及每个含 $p_{v,j}$ 的关联边子集 $I$ 都有
\[
 |L(I)|\ \ge\ k+j(|I|-1)+|I\cap U_{v,j}|-1,\tag{9}
\]
则有完整列表解。允许平行边，原图的不可拆部分、围长、相交圈和符号和均不受限制。**只检验含本次指定出边的子集。** 若不同旧点的表有共同真色，仍用同一个色号。

一个与行选择无关的简单版本是每个非空星子集都有 $|L(I)|\ge k+h(|I|-1)$，任取配对即可。因 $j+1\le h$，此式蕴含 (9)。原图满足这个简单版本时，添叶边也保持。若 $k=3,4$，(9) 只要检查一条出边在每个含它的 $I$ 里满足 $|L(I)|\ge k+|I|-1$。若新边补度，只需在新边已加入的旧点星上要求 (9)，新叶一端不查。

### 7.2　插值行的自由度

在特征零域令所有真色 $c$ 取代数独立数 $z_c$。对一个旧点暂略下标 $v$，设 $D=L(E(v))$，$n=|D|$。置
\[
 P_e(X)=\prod_{c\in L(e)}(X-z_c),\quad
 P(X)=\prod_{c\in D}(X-z_c),\quad Q_e=P/P_e .
\]
给 $D$ 上任意函数 $f$，在各 $L(e)$ 上分别插值为次数小于 $k$ 的 $F_e$。定义
\[
 m_{e,b}=\sum_{c\in L(e)}\frac{z_c^b f(c)}{P'_e(z_c)}
 =\lambda_f(X^b Q_e),\qquad
 \lambda_f(q)=\sum_{c\in D}\frac{q(z_c) f(c)}{P'(z_c)}.
\]
把 $f$ 在 $c$ 的值理解为在 $z_c$ 处的函数值。$\lambda_f$ 遍历次数小于 $n$ 的多项式空间的全部线性泛函，因为 $n$ 个取值是坐标且分母非零。$m_{e,b}$ 是 $X^b F_e$ 除以 $P_e$ 后余式的 $X^{k-1}$ 系数，由拉格朗日插值即得。故若 $m_{e,b}=0$ 对 $0\le b<j$ 成立，则 $\deg F_e\le k-1-j$，且 $[X^{k-1-j}]F_e=m_{e,j}$。逐次乘 $X$，在前一最高项为零后没有回卷，归纳即可。

因而第 $j$ 次只需让
\[
 X^jQ_p\notin\operatorname{span}\bigl(
 \{X^b Q_e:e\in E(v),\,0\le b<j\}
 \cup\{X^jQ_e:e\in U_{v,j}\setminus\{p\}\}\bigr),
 \qquad p=p_{v,j}. \tag{10}
\]
所得该行所有列的次数都不超过 $k-1-j$，在 $U_{v,j}$ 中仅 $p$ 列取到此次数，首项系数可定为一。前面已剥去的行对在此次数可以有任意系数。

### 7.3　由 (9) 推出 (10)

记 $K=n-k+j+1\le n$。在次数小于 $K$ 的空间做可逆反序 $q(X)\mapsto X^{K-1}q(1/X)$。每列 $e$ 的整族 $X^b Q_e$ 于是按非零公因子倍数变为下列空间的基。
\[
 W_e=\prod_{a\in S_e}(X-a)\,\{q:\deg q<K-|S_e|\},\quad
 S_e=\{1/z_c:c\in D\setminus L(e)\}
 \ \cup\ \begin{cases}\varnothing&e\in U_{v,j},\\\{0\}&e\notin U_{v,j}.\end{cases}
\]
对 $U$ 内的边包含 $b=0,\ldots,j$，对外面的边只到 $j-1$。因此 $W_e$ 的维数分别为 $j+1,j$，第零次没有外面的边。对含 $p$ 的 $I$，没有公共的额外零根，故 (9) 等价于
\[
 \sum_{e\in I}(K-|S_e|)\le K-\left|\bigcap_{e\in I}S_e\right|.\tag{11}
\]

以下说明为何只检查含 $p$ 的子族足够。若有违反 (11) 的子族，它必不含 $p$。以其根集的交替换整个子族，取对应的整个倍式空间。它包含原来各空间，维数严格小于被换掉的维数之和。含 $p$ 的任何新子族若使用此块，就在旧子族中展开此块，公共根集不变，左侧只会减少。因此 (11) 仍对含 $p$ 的子族成立。每次违反至少涉及两块，故终止。

此时全族满足 (11)，每块根集大小至多 $K-1$。按 Lovett 定理 1.7，取根集的零一指标向量，条件正是其 Definition 1.4 的 V$(K)$，且满足 Definition 1.6 的 V$^*(K)$。各空间的标准倍式基合起来线性无关。额外根 $0$ 不妨碍使用代数独立的根。可先取一组代数独立根并同时平移，使指定的一根变零，其他根与它的差代数独立。平移是总空间的可逆线性变换，且将每个倍式空间整块映到相应的新空间。再把这些独立差换名为 $1/z_c$ 即可。没有额外零根时直接使用。于是 $W_p$ 与所有其他原空间之和交零，其内部标准基也独立，(10) 得证。

### 7.4　为什么一定有非零项

在每个旧点作 $k$ 阶行列式，列为关联实边，行从零到 $k-1$。第 $k-1-j$ 行放 §7.2 所构造的插值行 $F_e(X_e)$，每个 $j<h$ 分别选函数。其余行 $r$ 放 $X_e^r$。若两边同取一个真色，整列相同，故此行列式为零。所有星相乘，总次数至多各旧点的 $\binom k2$ 之和。每条旧边目标次数 $k-1$，叶边取其旧点的参考秩。参考秩规定第 $j$ 对出边取 $k-1-j$，入边取 $j$，剩余一行取中间秩，两行则一致定向取剩余两秩。总目标次数等于前述上界。

取该项，每一行都只能用其规定的最高次。第零次时每个旧点最高秩只能落在 $p_{v,0}$。所有原实边上另一端因此被迫取零。若本点这一对的入边是叶边，其目标指数已经固定。于是两个秩及两处边位全都固定。依次做第 $j$ 次，剩下的位置恰是 $U_{v,j}$，同样强制高秩及其对端的低秩。直到剩一行或两行。剩一行只有一个选择。剩两行时，与参考项不同只能沿整条无叶偶圈交换，两行是普通匹配，故圈确为偶长。整圈交换不变号。非零项全部同号，参考项存在且各所选首项系数为一。组合零点定理给出原表解。证毕。

**区别于只按独有色固定最高秩。** 即使所选边的每种色都在同星别处出现，也能满足检验。例如 $k=4$ 的四张表 $1234,1256,3457,2467$，任两张并至少五、任三张并至少六、总并七，且没有一项在全星仅出现一次。定理在整图每星都符合时适用。这里没有假定各星的函数必须彼此相同，跨点统一的是每个真色所对应的数。

<a id="exact"></a>
## 8　精确的局部条件，允许只固定足够多的位置

**与项目旧证的关系。** [P0_FULL_COUNTS §19](../A53/P0_FULL_COUNTS.md#lecc-list-specific-determinants) 已有按表插值、变更高秩函数和 Lovett 定理的整族独立性用法。§7.2 采用了同一个机制，不能另算新方法。旧稿的直接并集系数为 $\lfloor k/2\rfloor$，并要求每个高位对其他全部列取零。§7 在偶数度保留最后两行，将已固定的边从等阶条件中删去，并只检查含指定边的子族。本节给出再放宽后的必要且充分检验。Lovett 原文按有限基域表述时，以下只使用零一根集向量。在素域不恒为零的子式是整系数多项式，故在特征零也不恒为零。

### 8.1　分割最小值

仍在一个补足到度 $k$ 的旧点，记全星边集为 $B$。第 $k-1-j$ 行需要的等阶限制现在只在一个任意子集 $U\subseteq B$ 上施加，$p\in U$。令
\[
 d_j(I,U)=|L(I)|-k+j+\mathbf1_{I\cap U\ne\varnothing},\qquad
 D_j(U)=\min_{\pi\ \text{分割 }B}\ \sum_{I\in\pi}d_j(I,U). \tag{12}
\]
这里 $\pi$ 为非空块组成的集合分割，不要求块大小相同。

**定理 8。** 式 (10) 中以此 $U$ 代替 $U_{v,j}$ 后成立，当且仅当
\[
 D_j(U)-D_j(U\setminus\{p\})=1. \tag{13}
\]
等价地，在 $D_j(U)$ 的某个最优分割中，$p$ 所在的块没有其他 $U$ 边。无须遍历任何整图选色。此处只称式 (10) 的充要条件，不称列表可染的充要条件。

**证明。** 用 §7.3 的反序，保留 $K=n-k+j+1$。$j=0$ 时允许 $U$ 外的零维空间，额外零根仍加入。对任一非空 $I$，有
\[
 K-|\bigcap_{e\in I}S_e|=d_j(I,U).
\]
所有 $W_e$ 之和的维数不超过 (12)，因为每块都落在以公共根集定义的整个倍式空间内。以下证明等号。

若某些块违反 (11)，取按包含极小的违反子族 $J$，今以这些块为当前元素。记 $d_i=K-|S_i|$，$D=K-|\cap_{i\in J}S_i|$，超额为 $a=\sum_{i\in J}d_i-D>0$。对任一 $i\in J$，真子族不违反，故 $\sum_{h\ne i}d_h\le D$，即 $a\le d_i$。违反族至少有两块且不含零维块。

若 $a=d_i$，去掉 $i$ 后由 Lovett 独立性已达 $D$ 维。若 $a<d_i$，只给 $S_i$ 添加 $a$ 个不在其余根集中的代数独立新根。整个 $J$ 的公共根集不变，左侧恰减到 $D$。含 $i$ 的非单元真子族也没有增加公共根，单元条件恒等。因此在新根集上，Lovett 定理给 $D$ 个独立向量，全部位于原来的空间之和里。扩域不变原矩阵的秩。两种情形均证得这些空间之和**等于**公共根的整个倍式空间。于是可等维合并为一块。

反复合并直到余族满足 (11)。零维块可单列，正维块由 Lovett 定理独立，所得维数正是某个分割的代价。因此秩为 (12)。从 $U$ 删除 $p$ 恰删除原空间中的向量 $X^jQ_p$，故得 (13)。任一分割的代价只在 $p$ 单独代表其块里的 $U$ 时减一，其余不变，给出最后的等价判据。证毕。

例如 $k=4,j=0$，另三条臂全为 $1234$，指定臂为 $1235$。取全星 $U$ 时，(9) 失败，(13) 成立，因另外三条可并为代价一的块。对于 $j>0$，先前列仍贡献低次限制，不能将它们从 $B$ 直接删掉。

### 8.2　不同点、不同秩可交替固定，余下部分允许相交

**定理 9。** 用 §7 的补度与参考秩，暂不对原表作任何并集假设。把叶边在旧点的秩视为已固定，余边未定。每个点记尚未使用的参考秩集 $S_v$。反复任选下列操作，务必保持同一份参考赋值。

1. 对一条未定边 $e=vu$，若 $S_v\cap\overline{S_u}$ 为单元，就固定它和对端的参考秩。
2. 在一点 $v$ 选任一未定高秩 $r=k-1-j>(k-1)/2$。令 $p$ 为其参考边，把所有未定的 $e=vu$ 中满足 $\bar r\in S_u$ 的边组成 $U$。若 (13) 成立，就在 $v$ 用 §7.2 的函数替换第 $r$ 行，固定 $p$ 在两端的参考秩。
3. 可固定当前未定子图中任何桥的两端参考秩。

每次固定后更新未定边和 $S_v$。若最后每个未定分量满足 §2、§3、§5 的非零判据、§6 或旧稿 §17，便得到完整列表解。空余图直接成功。这里没有要求先统一完成一对行再开始下一对。§5 使用单独的二选一检查时，可进一步删去已不可能采用的选项。

**证明。** 先把操作序列定下，只在第二种操作真正用到的行上替换函数，其他行都放幂函数。每一行仍有本行的次数上界，参考项的最高系数始终为一。全部新行列式的任一目标项必须每点用每个秩一次，且每边秩互补。按操作顺序归纳，第一种操作由余秩集强制。第二种操作这行只可能在 $U$ 上取最高次，在 $U$ 内又只允许 $p$，因而强制两端。第三种操作用 §1 的差值守恒。这样每个替换函数的行最终恰落在指定边，其余未定位置全为原幂函数，最后的系数除去固定排列号恰是各余分量 (1) 的乘积。参考普通行在余分量中仍保持行对使用数。旧稿偶圈和各节条件继续适用。证毕。

若某次能选的操作继续做，其他原可用的操作除被一并解决外不会失效。理由是操作二只缩小 $U$，(10) 的竞争向量没有增加，低阶条件仍以全星为准。单元及桥也都保持。这里的单调性只关于固定同一参考项的操作。更换普通分解或更换参考方向不在此断言内。

**两种编码的边界。** 定理 9 用实际色的公共坐标，§4 用分边的特殊编码。未经额外证明不能把 (12) 的真色根集公式直接套到 §4 的坐标。定理 9 没有依赖这样的混用。

<a id="join"></a>
### 8.3　和独立端权同时使用的情形

这里给一个允许两种做法同时生效的条件。选一批要保留在最终求和中的边 $R$。若对每个真色 $c$，所有列出 $c$ 的边所成子图中**每个圈都在 $R$ 内**，则可以先在全图执行 §8.2 三种操作，再直接固定所有 $R$ 外端秩，最后在余块使用 §2、§3、§5、§6。还允许有一种真色完全不受上述支撑条件约束。

证明时令 $R$ 外的端权独立，$R$ 内为一。对例外色各点取零。其余每色的各个支撑分量缩掉 $R$ 内的边后为树，在一点赋该分量私有的独立新元，沿树给其余点赋值，保持 $Z_{u,e}x_{u,c}=Z_{v,e}x_{v,c}$。于是每点不同色坐标在端权域上代数独立，至多有一个固定的零坐标，§7 的秩结论仍成立。若星内有零坐标，可将整颗星的坐标先平移同一个独立元再做 §7；这样全星坐标代数独立，插值多项式代回时以 $X_e/Z_{v,e}$ 加该平移元为自变量，首项不变。

给 $X_e$ 用上述两端共值作编码。在每个星上用局部坐标做 §7–§8 的行列式。每行首项除原有系数外只多 $Z_{v,e}^{-r}$。在 Laurent 分组**之前**先执行 §8.2 的操作，所有被替换行的首项系数因此都已被迫为一或该项为零，未替换行的首项系数本来就是一，这才可以抽取参考端权项。故先前的插值系数即使依赖端权，也不会串组。最后对 $R$ 内余项作 (1) 的检查。没有断言抽取参考端权之后还能任意增加依赖这些参数的新插值行。

<a id="limit"></a>
## 9　一个全图障碍，允许所有高位插值行任意联动

本节核对本稿的方法界限，不是静态反例。对照[原稿 §12](LECC_ROW_RESERVE.md#zero)、[旧 §19.3](../A53/P0_FULL_COUNTS.md#lecc-list-specific-determinants)与[监督反向构造](LECC_SPLIT_SCOPE.md)。三列表 $K_{3,3}$ 同表时旧系数确实为零。旧稿 §12 的每条表都含 1、2，故 §4 也不能给任何同一真色对形成的圈上的边独立端权。其局部相消结论并未否定所有别的因子。

这里给出无界的非二部例族。**没有全图共同颜色，没有非平凡紧 $k$ 割，每处都恰有三张不同的表**。不仅 (9) 失败，连每个旧点任取全部符合低次消失条件的插值行也全消。

### 9.1　图与表

取任意奇数 $t\ge3$，$k=3t$，$m=k-2$。底图为奇棱柱 $C_m\square K_2$。两个奇圈按同一份正常三边染色排列，每根连接两圈的辐条用所在点漏掉的第三行，得到三个完美匹配，各有 $m$ 条边。把每个点换成 $t$ 个独立点，每条边换成两组间的全部 $K_{t,t}$ 边。图简单、非二部、$k$ 正则。每个底行拆成 $t$ 行，在每个完全二部块按两端下标和模 $t$ 即可。

取 $k+1$ 色分成三类，大小 $t,t,t+1$。将第 $i$ 个底匹配的 $m$ 条边满射到第 $i$ 类，边 $f$ 的像记为 $b_f$。其完全二部块的所有边都给同一张表 $D\setminus\{b_f\}$。因是满射，没有全图共同颜色。每点恰有三张不同的表，各重复 $t$ 次。图有实际解，三类各取 $t$ 色，循环错位分给三个底匹配各自的 $t$ 个普通行即可。

记割的一侧在第 $v$ 组内有 $x_v$ 点，割大小为
\[
 3\sum_v x_v(t-x_v)+\sum_{uv\in E(\mathrm{底图})}(x_u-x_v)^2.
\]
若至少两组不满不空，第一项至少 $6(t-1)>3t$。若没有部分组，非空真割至少有两条底边横跨，大小至少 $2t^2>3t$。若恰一组部分占用，其他各组中有全有空时，底图删一顶点仍连通，有一条全空交界底边，贡献 $t^2$，再加部分组的第一项就超过 $3t$。其他组同为全或同为空时，割大小为 $3t$ 只可能是单点或其补。故无非平凡紧割。

### 9.2　线性比较无独立端权

即使允许每对相邻边有自己的线性比较 $A X_e-B X_f+C$，且任意选择各表单射编码，只要每次同名真色都使该比较消失，最高次也无法拆开。此处用特征零，在每对相邻边上只取一个比较，不引入更高次局部项。

每两张表共享至少两色，非零的合规因子必有 $A B\ne0$。同星任意三张表共有至少 $k-2$ 色，取其中两个做差，三对的斜率比传递相乘，故可写成星上端权之比。于是每个因子首部都是某个非零倍数的 $X_e/Z_{v,e}-X_f/Z_{v,f}$。全圈各表共有一对不同色时，把这对色的编码差绕一圈相乘消去，端权满足
\[
 \prod_{e=uv\ \mathrm{沿圈}}Z_{u,e}/Z_{v,e}=1.
\]
本图每个完全二部块的四圈都满足，取每组一个代表所得底图副本的方形及两个 $m$ 圈也满足，因为漏色合计至多 $m=k-2$。还须检查换组内代表造成的跨块四圈。它们只经过两个底边块，仍有公共色对。具体地任意闭游走可以逐次把某处顶点换成本组代表。该处的两步路与替换后的两步路组成四圈或回头，乘积不变。最后在棱柱上用各方形把下圈的步移到上圈，消去辐条往返后只剩上圈的幂。故所有闭游走的乘积都为一。

因此可给每点一个势 $a_v$ 使 $Z_{u,e}/Z_{v,e}=a_u/a_v$，从而 $Z_{v,e}=a_v d_e$。全星首部除公共倍数外只是用 $X_e/d_e$ 的 Vandermonde。正则全长表只能取各边 $k-1$ 次，$d_e$ 只乘共同常数。同组两点互换翻转恰 $k$ 个邻点各一次换位，故总和为零。

### 9.3　任意高位插值仍相消

在共同真色坐标上用 §7.2 及旧 §19 所允许的所有行函数，低行保持原幂，高行只要求在每张星表上满足相应低次消失条件，不要求它成功固定某边。这里 $Q_e=X-z_{b_f}$。当 $j\ge1$ 时，全部 $X^aQ_e$（$0\le a<j$）张成所有次数不超过 $j$ 的多项式。只需两个不同漏色相减就得到各 $X^a$，再得 $X^j$。故第 $k-1-j$ 行的最高系数对全星各边相同。唯一能变化的是第 $k-1$ 行，首项必有形式
\[
 A_v+B_v z_{b_f}.
\]
每星的其他行常数可以整体提出。归一后，目标系数对每一点的二元向量 $(A_v,B_v)$ 分别线性。在同组任两点之间交换这两个向量，并同时交换相应实边，是求和项的双射。两点自身的局部号乘积不变，恰有 $k$ 个邻点各翻号，邻点所见的同一块内漏色未变。因此对每组的 $t$ 个二元向量，这是一个交替多线性式。$t>2$，必为零。若一开始某个提出的常数为零，结论也直接成立。

这个例族排除了“没有非平凡紧割且每点异表，所以原端权或任意高位插值必能过关”的推论。每点仍有重复表，且有许多可交换的点。没有证明同类抵消必然出现在最少边坏例里，也没有否定其他非线性因子或严格缩图。

<a id="wholepair"></a>
## 10　可以同时保留一对边，处理重复表和没有固定起点的圈

这一节继续使用 §7–§8 的同名插值与普通行，沿用其中三行检查。以补度后的旧点为准。仍取 $h=\lfloor(k-1)/2\rfloor$ 对。对第 $j$ 对普通行所成的各路、偶圈，任选一个参考方向。记一点的同对出入边分别为 $p,q$，本次其余活跃边为 $B_0=U_{v,j}\setminus\{p,q\}$。定义
\[
 \operatorname{sep}_j(p;B_0)\quad\Longleftrightarrow\quad
 D_j(B_0\cup\{p\})=D_j(B_0)+1 .
\]
这里 $D_j$ 始终以**全星**提供低次条件。

**定理 10。** 若每次各旧点都有 $\operatorname{sep}_j(p;B_0)$，且每个不带叶端的整圈满足下列至少一项，则有完整列表解。

* 圈上有一点还满足 $\operatorname{sep}_j(p;B_0\cup\{q\})$。
* 整圈各边表相同。
* 各点可以把 $p$ 的首项系数取一、$B_0$ 的取零，并使 $q$ 的首项系数沿圈之积不等于 $-1$。此项可用下面的有理式检验。

前两项都不要求计算系数。第一项只需要每圈有一个这样的点，第二项允许每点都不能单独固定一条边。没有整圈的路无需附加条件。

**证明。** 用 (13) 在每点挑第 $k-1-j$ 行的函数，使 $B_0$ 的等阶首项为零，$p$ 的为一。第一种整圈在指定点把 $q$ 也取零。令余下的 $q$ 系数为 $\alpha_v$。第二种整圈同一列表的插值列一致，故 $\alpha_v=1$。

按 $j$ 归纳。每点的高秩只能放在本对的两条边上。每条这样的旧边至多有一端取该高秩。若是整圈，边数即点数，每条边必恰有一个高端，另一端取对应的低秩，故只有正反两个一致方向。若是路，叶边的旧点端指数已固定，一端的叶边恰占一个高位，路内余下的高位数恰等于路内旧边数，也迫使每条旧边恰用一次，方向唯一。两种情况下，被用掉的**边集**与参考项完全相同，故下一次仍以指定的 $U_{v,j+1}$ 工作，与前一圈是否反向无关。反转一圈每点交换两个秩，圈长偶，置换号不变。该圈的相对因子为 $1+\prod_v\alpha_v$。各对各圈的因子独立相乘。剩下一行或两行按 §7.4 收尾。证毕。

**第三项的局部算法。** 在次数小于 $K$ 的空间中模掉 §7.2 的低次向量和 $B_0$ 的等阶向量。记 $X^jQ_p,X^jQ_q$ 的像为 $P,Q$，已知 $P\ne0$。若 $Q$ 不是 $P$ 的非零倍数，便能取 $\alpha_v=0$。否则 $Q=\alpha_v P$，从此处任一非零坐标的比值取得唯一 $\alpha_v$。特别地若 $P=Q$，该处不会引起相消。对所有真正剩下的圈用同一套代数独立真色检验有理函数乘积。这只比较单个圈的两种方向。还可以直接对共同色号作一次互异有理数代入，若所有所需行在代入后实际求出并通过检查，同样足够。

**与逐边固定的严格差别。** 四行图中假设有一对普通行构成的各圈分别同表。每点把本圈表记为 $A$，另两表记作 $B,C$。若 $A$ 同时不同于 $B,C$，并且 $B=C$ 和 $|A\cup B\cup C|\ge6$ 中至少一项成立，则第零次 $\operatorname{sep}_0(p;\{B,C\})$ 成立。$B=C$ 时直接用两个不同的等度首一根多项式。三表互异时用 (11) 的三列条件。故四列表可染。允许 $A=1234,B=1256,C=3456$，这时没有独有色。若所有点都为两对相同表，且各对恰为两组普通行，则 §8.2 初始不能单点固定任何高位，但本节可通过。结论只说明两种充分检验不同，未判断其他文献方法是否能覆盖同一例。

<a id="short"></a>
## 11　短表根与三对端色

**定理 11。** §7 的 (9)、§8.1–8.2、§10 可按如下改法用于一个度 $d$ 的短表根。根边取恰 $d$ 项，余边取 $k$ 项。非根旧点仍补叶到度 $k$，根不补。根使用编号最大的 $d$ 个普通行。若一对行在根只有一条，令该条在根取大秩，称为出边。各路、圈的方向须与此一致。

* 根处的星大小取 $b_v=d$，其余旧点取 $b_v=k$。各点单独给本星各表补至 $b_v$ 项，仅非根旧点的根边需要补入私有符号。表并集和 (12) 的局部计算都按这些补过的表，式中减去或加上的表长参数 $k$ 在本星改为 $b_v$。普通行的配对、$h$、先后次序及用于传递的秩 $r,\bar r$ 仍按全局 $k$。
* 根点只检验实际存在的高秩 $k-1-j$，即 $j<d$ 且在所处理的行对内。$U_{v,j}$ 仍是删去此前各对所剩的边，根上其大小未必为 $k-2j$。§10 中若根恰是该对的一端，只有一条 $p$，没有 $q$，须在 $U_{v,j}\setminus\{p\}$ 上把本行等阶首项置零。§8.2 中的 $S_v$ 均记录恢复后的全局秩。

**证明。** 全局秩在 $v$ 处先减 $k-b_v$ 才是本星行列式的实际次数。局部次序为 $0,\ldots,b_v-1$。对全局高秩 $k-1-j$，本星实际次数恰为 $b_v-1-j$，故低次消失条件仍至 $j-1$，§7.2–§8.1 的局部证明逐字适用。根边目标指数为 $d-1$，非根实边 $k-1$，叶边仍取旧点端参考秩。归纳各项前把秩恢复，即仍是同一互补条件。只在旧点给根边加入插值用的色号，不向实际选色网格加入任何色。根边在实际网格上的真色都属于两端各自的插值表，故同点同色仍消去。孤根直接略去。

对 §10 的整路计数，若一端为只见一行的根，该端唯一的边必须取根处高秩，另一端必为专用叶，叶边在旧点取低秩。每个旧点仍要给出一个高秩，每条旧边仍至多承担一个，故按路的顺序唯一。若最后余两行，改变只能发生在一个不碰度一端的整偶圈。证毕。

**三对端色推论。** 在[原稿 §18](LECC_ROW_RESERVE.md#threepoints) 的入口叶边 $a$ 及出口 $b\ne a$ 上，入口实际网格取三项 $x,u,w$，其他边至少 $k\ge3$ 项。令入口叶为短表根，度一，根处行列式恒为一，毋须限制入口三项为一项。另一端插值表取包含这三项的 $k$ 项表，不足时添私有符号。执行上述任一充分检验，成功即有目标系数非零、$a$ 的目标次数为零的多项式 $P$。所有真色统一取不同的代数独立号。若三对禁点为 $(x,y),(u,v),(w,z)$ 且按原数计算的
\[
 D=(z-y)(u-x)-(w-x)(v-y)
\]
非零，改成独立色号后仍非零，因为代回原数会得到非零值。以下字母指代改过的色号。令 $X=X_a,Y=X_b$，取
\[
 Q=D(X-x)(X-u)-(w-x)(w-u)
 \big((Y-y)(u-x)-(X-x)(v-y)\big).
\]
三个禁止点上 $Q$ 为零，最高部分恰为 $D X^2$。于是 $P Q$ 在目标次数仅将 $a$ 加二的系数非零，次数仍低于各实际网格大小。取到一份同时避开三对的正常列表解。若某个禁止的出口数原本不在出口表，也可照样引入其色号。这给[三对跳出循环](LECC_ROW_RESERVE.md#threepoints)另一组充分条件，未给所有两端口块的无条件结论。


<a id="gap"></a>
## 12　验收范围、尚缺量词和复算

**本稿对旧圈判据的依赖。** 若未定图仅余点不交圈及桥，桥由差值守恒固定。在一个改变的圈上每点交换两秩，相邻两点的秩对互补。若圈长奇，绕一周逼这对秩自补，必是一对相配的普通行，两个匹配不能组成奇圈。故全部改变均为整偶圈交换，符号不变。这同时解释 §5 在改两路时使用的限制。

**全称缺口。** 目标量词仍为任意有限实边集、任意无自环端点映射、任意 $k$、任意给定普通正常 $k$ 行见证、任意每表至少 $k$ 项的有限自然数表，存在一份同时满足全部邻接不等和列表隶属的选色。顶点类型不必有限，可先限制到有限多个实边端点。$k=0$ 时无边，$k=1$ 时是匹配，$k=2$ 时为路或偶圈，路可贪心，偶圈若二表不全同，从一条边挑相邻表没有的色后沿另一方向贪心，全同时交替即可。

对 $k\ge3$，本稿给出的成功操作都只要求某一套共同选择成功。尚未证明的一个足够强的蕴含如下。对每个 $k$，假定所有严格少边的带普通见证实例都已可染。对任意本阶实例，能否找到一套子表、普通行和配对方向，使本稿任一完整判据成功，或者证明该实例可直接着色或可用严格少边的操作一致读回。若只限本稿的插值系数恒能非零，§9 已否定该加强。若只问最少边坏例能否同时避开所有判据和缩图，仍无一般矛盾。没有主张这些操作穷尽正确证明的方法。

具体到 §8.2，固定任一普通参考项，把三种操作用尽。如果剩有一个会使当前证明失效的分量，则它无桥、没有强制单元边，每个尚未固定的高位所对应的 (13) 差值均为零，且至少有一个分量未能通过余块符号检查。此条件仅针对该参考项和该程序。换参考项可改变它，完整解也不一定对应某个成功的秩证书。表并集、方向、相消障碍都没有给出静态反例。

**形式化核对。** [独立 Lean 源文件](LECC_ROW_INTERSECTIONS.lean) 可在 Lean 4.14.0、对应 Mathlib 环境以下列命令检查。本机直接设置已编译 Mathlib 的搜索路径，使用同版本 Lean 加警告视为错误复查。未在项目较新的 4.35.0 环境重编此文件。末附源码与独立文件一致。

```text
lake env lean -DwarningAsError=true LECC_ROW_INTERSECTIONS.lean
```

* §4.1 的 propagate、oneCut、combine、scalarLabels、factors 处理任意非零端权、森林插入证书、每对分开的编码以及同一无限域上的联合单射与线性比较常数。Built 以从空图逐次接叶或加入单位自环表示缩去同权边后的证书。输入 Cut 记录活跃边及必须同步的关联位置，允许比二值划分更一般的域值。Lean 只要求给出这个插入证书，未从图上“每个圈都只用 $R$ 边”的定义自动构造它。真色类型取有限型，可取所有列表之并。
* §5 的 far_even_interior、far_odd_interior、along 验证任意对合下经过任意多个内点的首末端秩对计算，theta_one_even 验证三轮换闭合后的取补推论。内点交换来自两条边上的局部排列这一前提，未把整张图的全部排列号与乘积公式 (7) 形式化。
* §8 的 cost_change、optimal_split 验证一类分割代价的精确变化和最优分割单独保留指定活跃边的等价条件。代入 $|L(I)|-k+j$ 或短表版作为非负基值即可。Lovett 定理、空间合并和整图应用仍为手证。
* 上述 11 个列名定理的公理输出仅见标准的 propext、Classical.choice、Quot.sound 或无公理。无占位证明。文件未声称证明 TargetWithWitness。平面边界、Pfaffian 辅助图、全图负例均为手证，未作独立外部复核。

**定向复算。** 为核对 (12) 的额外零根和低次项是否有偏移，独立地从拉格朗日分母生成实际行向量，在素域消元，与集合分割动态规划比较。固定种子在 $k=3,\ldots,8$ 各 64 次，共 384 颗星。每次检查一个活跃集及删除一条指定边后的集合，768 个秩均相符，差一 199 次、差零 185 次。有限域取值只是交叉检查，不构成一般证明。另曾在小星上试算低次矩空间辅助选择推导方向，结论不依赖这些探查。无待跑程序。

## 附录 A　Python 复算源码

```python
# Independent numerical check of the dimension formula on reproducible stars.
from random import Random
from functools import lru_cache
rng=Random(314159)
p=1000000007

def rank_mod(rows):
    pivots={}
    for a in rows:
        for i in range(len(a)):
            q=a[i]%p
            if q==0: continue
            if i not in pivots:
                pivots[i]=[u*pow(q,-1,p)%p for u in a]
                break
            a=[(u-q*v)%p for u,v in zip(a,pivots[i])]
    return len(pivots)

def check(k, L, j, U):
    D=sorted(set().union(*L))
    z={x:rng.randrange(1,p) for x in D}
    assert len(set(z.values()))==len(D)
    rows=[]
    for i,l in enumerate(L):
        for b in range(j+int(bool(U&(1<<i)))):
            row=[]
            for c in D:
                if c not in l: row.append(0); continue
                w=pow(z[c],b,p)
                for d in l-{c}:
                    w=w*pow((z[c]-z[d])%p,-1,p)%p
                row.append(w)
            rows.append(row)
    @lru_cache(None)
    def best(S):
        if S==0: return 0
        T=S
        answer=k*k+1
        while T:
            if T&(S&-S):
                union=set().union(*(l for i,l in enumerate(L) if T&(1<<i)))
                answer=min(answer, len(union)-k+j+int(bool(T&U))+best(S^T))
            T=(T-1)&S
        return answer
    got=rank_mod(rows)
    expect=best((1<<k)-1)
    assert got==expect,(k,L,j,U,got,expect)
    return got

num=pins=0
for k in range(3,9):
    for rep in range(64):
        n=rng.randrange(k,k+2*k+1)
        L=[]
        for i in range(k):
            L.append(rng.choice(L) if i and rng.randrange(5)==0 else set(rng.sample(range(n),k)))
        j=rng.randrange(k//2)
        U=rng.randrange(1,1<<k)
        r=check(k,L,j,U)
        q=check(k,L,j,U^(U&-U))
        assert 0<=r-q<=1
        pins+=r-q
        num+=2
print('rank tests',num,'positive one-step gaps',pins,'zero gaps',num//2-pins)
```

## 附录 B　Lean 源码

```lean
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
Encoding by colour cuts on the original incidence relation.
After contracting the links of weight one in each certificate, the rest
of its links must be insertible in a forest order. We allow the contracted
links to be kept as loops with unit gain. The theorem constructs a single
scalar labelling on each list for arbitrary nonzero incidence weights.
-/
namespace LECC.RowIntersections
open Finset
open scoped Classical
variable {I N V E C K : Type} [Field K]

inductive Built (a b : I → N) (g : I → K) : Finset I → Prop
| nil : Built a b g ∅
| left {s : Finset I} {i : I} (old : Built a b g s) (ne : a i ≠ b i)
    (fresh : ∀ j ∈ s, a j ≠ a i ∧ b j ≠ a i) :
    Built a b g (insert i s)
| right {s : Finset I} {i : I} (old : Built a b g s) (ne : a i ≠ b i)
    (fresh : ∀ j ∈ s, a j ≠ b i ∧ b j ≠ b i) :
    Built a b g (insert i s)
| unitLink {s : Finset I} {i : I} (old : Built a b g s)
    (eq : a i = b i) (one : g i = 1) : Built a b g (insert i s)

theorem propagate {a b : I → N} {g : I → K} {s : Finset I}
    (tree : Built a b g s) (nz : ∀ i ∈ s, g i ≠ 0) :
    ∃ x : N → K, (∀ n, x n ≠ 0) ∧ ∀ i ∈ s, x (a i) = g i * x (b i) := by
  induction tree with
  | nil => exact ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩
  | @left s i _ ne fresh ih =>
    obtain ⟨x, pos, eq⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    refine ⟨fun n => if n = a i then g i * x (b i) else x n, ?_, ?_⟩
    · intro n
      dsimp only
      split
      · exact mul_ne_zero (nz i (mem_insert_self ..)) (pos _)
      · exact pos _
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simp [ne.symm]
      · simp [(fresh j h).1, (fresh j h).2, eq j h]
  | @right s i _ ne fresh ih =>
    obtain ⟨x, pos, eq⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    have hi := nz i (mem_insert_self ..)
    refine ⟨fun n => if n = b i then x (a i) / g i else x n, ?_, ?_⟩
    · intro n
      dsimp only
      split
      · exact div_ne_zero (pos _) hi
      · exact pos _
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simp [ne, mul_div_cancel₀ _ hi]
      · simp [(fresh j h).1, (fresh j h).2, eq j h]
  | @unitLink s i _ eq one ih =>
    obtain ⟨x, pos, hold⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    refine ⟨x, pos, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · simp [eq, one]
    · exact hold j h

#print axioms propagate


variable (inc : V → E → Prop) (L : E → Finset C) (Z : V → E → K)

def Aligned (y : E → C → K) : Prop :=
  ∀ v e f, inc v e → inc v f → e ≠ f →
  ∀ c ∈ L e, c ∈ L f → ∀ d ∈ L e, d ∈ L f →
    (y e c - y e d) * Z v f = (y f c - y f d) * Z v e

def Cut (N : Type) (e : E) (c d : C) : Prop :=
  ∃ (h : C → K) (use : E → Prop) (a : E → N) (b : V → E → N) (s : Finset (V × E)),
    h c ≠ h d ∧ use e ∧
    Built (fun i => a i.2) (fun i => b i.1 i.2) (fun i => Z i.1 i.2) s ∧
    (∀ i ∈ s, inc i.1 i.2) ∧
    ∀ v p q, inc v p → inc v q → p ≠ q →
      ∀ t ∈ L p, t ∈ L q → ∀ u ∈ L p, u ∈ L q → h t ≠ h u →
      (use p ↔ use q) ∧ (use p → (v,p) ∈ s ∧ (v,q) ∈ s ∧ b v p = b v q)

variable {inc L Z}

theorem oneCut {e : E} {c d : C}
    (nz : ∀ v p, inc v p → Z v p ≠ 0) (cut : Cut inc L Z N e c d) :
    ∃ y, Aligned inc L Z y ∧ y e c ≠ y e d := by
  obtain ⟨h, use, a, b, s, hcd, he, built, valid, share⟩ := cut
  obtain ⟨x, pos, step⟩ := propagate built (fun i hi => nz _ _ (valid i hi))
  let D (p : E) := if use p then x (a p) else 0
  refine ⟨fun p t => D p * h t, ?_, ?_⟩
  · intro v p q hp hq ne t htp htq u hup huq
    dsimp only
    by_cases same : h t = h u
    · simp [same]
    obtain ⟨iffu, link⟩ := share v p q hp hq ne t htp htq u hup huq same
    by_cases act : use p
    · obtain ⟨ip, iq, agree⟩ := link act
      have A : D p = Z v p * x (b v p) := by
        simp only [D, if_pos act]
        exact step (v,p) ip
      have B : D q = Z v q * x (b v q) := by
        simp only [D, if_pos (iffu.mp act)]
        exact step (v,q) iq
      rw [A, B, agree]
      ring
    · simp [D, act, mt iffu.mpr act]
  · dsimp only
    exact mul_left_cancel₀ (by simpa [D, he] using pos (a e) : D e ≠ 0) |>.mt hcd

def gap (y : E → C → K) (i : E × C × C) := y i.1 i.2.1 - y i.1 i.2.2

theorem combine [Infinite K] (s : Finset (E × C × C))
    (sep : ∀ i ∈ s, ∃ y, Aligned inc L Z y ∧ gap y i ≠ 0) :
    ∃ y, Aligned inc L Z y ∧ ∀ i ∈ s, gap y i ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp [Aligned], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w, aw, wi⟩ := sep i (mem_insert_self ..)
    obtain ⟨y, ay, ys⟩ := ih (fun j hj => sep j (mem_insert_of_mem hj))
    obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset
      ((insert i s).image (fun j => -gap y j / gap w j))
    refine ⟨fun e c => y e c + t * w e c, ?_, ?_⟩
    · intro v p q hp hq ne c cp cq d dp dq
      dsimp only
      have A := ay v p q hp hq ne c cp cq d dp dq
      have B := aw v p q hp hq ne c cp cq d dp dq
      calc
        _ = (y p c - y p d) * Z v q + t * ((w p c - w p d) * Z v q) := by ring
        _ = _ := by rw [A, B]; ring
    · intro j hj
      have form : gap (fun e c => y e c + t * w e c) j = gap y j + t * gap w j := by
        unfold gap
        ring
      rw [form]
      intro bad
      by_cases zero : gap w j = 0
      · rcases mem_insert.mp hj with rfl | h
        · exact wi zero
        · exact ys j h (by simpa [zero] using bad)
      · apply ht
        refine mem_image.mpr ⟨j, hj, ?_⟩
        exact ((eq_div_iff zero).mpr (eq_neg_of_add_eq_zero_left
          (by rw [add_comm]; exact bad))).symm

#print axioms oneCut
#print axioms combine

theorem scalarLabels [Infinite K] [Fintype E] [Fintype C]
    (nz : ∀ v p, inc v p → Z v p ≠ 0)
    (cuts : ∀ e, ∀ c ∈ L e, ∀ d ∈ L e, c ≠ d → Cut inc L Z N e c d) :
    ∃ y, Aligned inc L Z y ∧ ∀ e, Set.InjOn (y e) (L e : Set C) := by
  let ok (i : E × C × C) := i.2.1 ∈ L i.1 ∧ i.2.2 ∈ L i.1 ∧ i.2.1 ≠ i.2.2
  let s := univ.filter ok
  have sep : ∀ i ∈ s, ∃ y, Aligned inc L Z y ∧ gap y i ≠ 0 := by
    intro i hi
    obtain ⟨hc, hd, ne⟩ := (mem_filter.mp hi).2
    obtain ⟨y, ay, hy⟩ := oneCut nz (cuts _ _ hc _ hd ne)
    exact ⟨y, ay, sub_ne_zero.mpr hy⟩
  obtain ⟨y, ay, good⟩ := combine s sep
  refine ⟨y, ay, ?_⟩
  intro e c hc d hd eq
  by_contra ne
  exact good (e,c,d) (mem_filter.mpr ⟨mem_univ _, hc, hd, ne⟩) (sub_eq_zero.mpr eq)

theorem factors [Infinite K] [Fintype E] [Fintype C]
    (nz : ∀ v p, inc v p → Z v p ≠ 0)
    (cuts : ∀ e, ∀ c ∈ L e, ∀ d ∈ L e, c ≠ d → Cut inc L Z N e c d) :
    ∃ y : E → C → K, (∀ e, Set.InjOn (y e) (L e : Set C)) ∧
      ∀ v e f, inc v e → inc v f → e ≠ f →
      ∃ q : K, ∀ c ∈ L e, c ∈ L f → y e c / Z v e - y f c / Z v f + q = 0 := by
  obtain ⟨y, ay, inj⟩ := scalarLabels nz cuts
  refine ⟨y, inj, ?_⟩
  intro v e f he hf ne
  by_cases common : ∃ d ∈ L e, d ∈ L f
  · obtain ⟨d, de, df⟩ := common
    refine ⟨-(y e d / Z v e - y f d / Z v f), ?_⟩
    intro c ce cf
    have H : (y e c - y e d) / Z v e = (y f c - y f d) / Z v f :=
      (div_eq_div_iff (nz v e he) (nz v f hf)).mpr (ay v e f he hf ne c ce cf d de df)
    rw [sub_div, sub_div] at H
    calc
      _ = (y e c / Z v e - y e d / Z v e) - (y f c / Z v f - y f d / Z v f) := by ring
      _ = 0 := sub_eq_zero.mpr H
  · exact ⟨0, fun c ce cf => False.elim (common ⟨c, ce, cf⟩)⟩

#print axioms scalarLabels
#print axioms factors

end LECC.RowIntersections

namespace LECC.RowIntersections
section Paths

variable {R : Type} (bar : R → R)

/-- The output is the ordered pair of old and new ranks at the *far* end.
The first edge contributes a complement. Further edges have an internal
degree-two swap before crossing the new edge. -/
def far (a b : R) : ℕ → R × R
  | 0 => (bar a, bar b)
  | n + 1 => (bar (far a b n).2, bar (far a b n).1)

theorem far_two (inv : Function.Involutive bar) (a b : R) (n : ℕ) :
    far bar a b (n+2) = far bar a b n := by
  rw [far, far]
  exact Prod.ext (inv _) (inv _)

theorem far_even_interior (inv : Function.Involutive bar) (a b : R) (m : ℕ) :
    far bar a b (2*m) = (bar a, bar b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, far_two bar inv]
    exact ih

theorem far_odd_interior (inv : Function.Involutive bar) (a b : R) (m : ℕ) :
    far bar a b (2*m+1) = (b, a) := by
  rw [far, far_even_interior bar inv]
  exact Prod.ext (inv b) (inv a)

theorem along (a b : R) (p : ℕ → R × R) (n : ℕ) (first : p 0 = (bar a, bar b))
    (interior : ∀ j < n, p (j+1) = (bar (p j).2, bar (p j).1)) :
    p n = far bar a b n := by
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [interior n (Nat.lt_succ_self n),
      ih (fun j hj => interior j (Nat.lt_succ_of_lt hj)), far]

theorem theta_one_even (inv : Function.Involutive bar) (a b c : R)
    (close : (bar a = b ∨ bar a = bar b ∨ bar a = bar c))
    (ac : a ≠ c) (ab : a ≠ b) : b = bar a := by
  rcases close with h | h | h
  · exact h.symm
  · exact False.elim (ab (inv.injective h))
  · exact False.elim (ac (inv.injective h))

end Paths
#print axioms far_even_interior
#print axioms far_odd_interior
#print axioms along
#print axioms theta_one_even
end LECC.RowIntersections



namespace LECC.RowIntersections
open Finset
open scoped Classical
variable {E : Type}

noncomputable def charge (base : Finset E → ℕ) (U I : Finset E) : ℕ :=
  base I + if ∃ e ∈ I, e ∈ U then 1 else 0

noncomputable def cost (base : Finset E → ℕ) (U : Finset E) (P : Finset (Finset E)) : ℕ :=
  ∑ I ∈ P, charge base U I

def singles (U : Finset E) (p : E) (I : Finset E) : Prop :=
  ∀ e ∈ I, e ∈ U → e = p

theorem cost_change (base : Finset E → ℕ) {U B : Finset E} {p : E}
    {P : Finset (Finset E)}
    (inU : p ∈ U) (inP : B ∈ P) (hit : p ∈ B)
    (uniq : ∀ I ∈ P, p ∈ I → I = B) :
    cost base U P = cost base (U.erase p) P + if singles U p B then 1 else 0 := by
  have rest : ∑ I ∈ P.erase B, charge base U I =
      ∑ I ∈ P.erase B, charge base (U.erase p) I := by
    apply sum_congr rfl
    intro I hI
    obtain ⟨ne, h⟩ := mem_erase.mp hI
    have eq : (∃ e ∈ I, e ∈ U) ↔ (∃ e ∈ I, e ∈ U.erase p) := by
      constructor
      · rintro ⟨e, he, hu⟩
        refine ⟨e, he, mem_erase.mpr ⟨?_, hu⟩⟩
        rintro rfl
        exact ne (uniq I h he)
      · rintro ⟨e, he, hu⟩
        exact ⟨e, he, (mem_erase.mp hu).2⟩
    simp only [charge, eq]
  have before : ∃ e ∈ B, e ∈ U := ⟨p, hit, inU⟩
  unfold cost
  rw [← sum_erase_add _ _ inP, ← sum_erase_add P (charge base (U.erase p)) inP, rest]
  by_cases s : singles U p B
  · have after : ¬∃ e ∈ B, e ∈ U.erase p := by
      rintro ⟨e, he, hu⟩
      exact (mem_erase.mp hu).1 (s e he (mem_erase.mp hu).2)
    simp only [charge, if_pos before, if_neg after, if_pos s]
    omega
  · have after : ∃ e ∈ B, e ∈ U.erase p := by
      by_contra bad
      exact s (fun e he hu => by
        by_contra ne
        exact bad ⟨e, he, mem_erase.mpr ⟨ne, hu⟩⟩)
    simp only [charge, if_pos before, if_pos after, if_neg s, Nat.add_zero]

theorem optimal_split (base : Finset E → ℕ) {U : Finset E} {p : E}
    (inU : p ∈ U) (parts : Finset (Finset (Finset E))) (hne : parts.Nonempty)
    (partition : ∀ P ∈ parts, ∃ B ∈ P, p ∈ B ∧ ∀ I ∈ P, p ∈ I → I = B) :
    parts.inf' hne (cost base U) = parts.inf' hne (cost base (U.erase p)) + 1 ↔
    ∃ P ∈ parts, cost base U P = parts.inf' hne (cost base U) ∧
        ∃ B ∈ P, p ∈ B ∧ singles U p B := by
  constructor
  · intro eq
    obtain ⟨P, hp, hmin⟩ := Finset.exists_mem_eq_inf' hne (cost base (U.erase p))
    obtain ⟨B, hb, hit, uniq⟩ := partition P hp
    have hle := Finset.inf'_le (cost base U) hp
    have change := cost_change base inU hb hit uniq
    by_cases hs : singles U p B
    · rw [if_pos hs] at change
      exact ⟨P, hp, by omega, B, hb, hit, hs⟩
    · rw [if_neg hs] at change
      omega
  · rintro ⟨P, hp, hmin, B, hb, hit, hs⟩
    obtain ⟨C, hc, _, uniq⟩ := partition P hp
    have ch := cost_change base inU hb hit (fun I hi hi' => (uniq I hi hi').trans
      (uniq B hb hit).symm)
    rw [if_pos hs] at ch
    have lower := Finset.inf'_le (cost base (U.erase p)) hp
    obtain ⟨Q, hq, hm⟩ := Finset.exists_mem_eq_inf' hne (cost base (U.erase p))
    obtain ⟨A, ha, ha', uniq'⟩ := partition Q hq
    have hle := Finset.inf'_le (cost base U) hq
    have change := cost_change base inU ha ha' uniq'
    split at change <;> omega

#print axioms cost_change
#print axioms optimal_split
end LECC.RowIntersections

```
