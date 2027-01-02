# 闭圈图为何挡住五条规则，实际却几乎总能延伸

2026-12-27 · 穷举组原任务续作 · 监督组留下闭圈构造与逆序程序。本文补做正向穷举、实际延伸判定和结构证明。项目负责人指定研究方向，构造、推导、代码均有 AI 实质参与。作者自查，未作外部独立复核或 Lean 验收。

**结论。** 原路径例的四条缺色路径改为下面的闭圈构造后，在同一张满足原图类条件的 24 点图和同一份静态三元表上，K、三条 D 和 ATG 稿 §2.2 两臂消去全部失败。最后一条允许任换普通分解、主色和撤销集。五条规则同时失败有手证，原图有显式解。**这是判据的共同漏例，LECC 仍未解决。**

|闭圈图检验口径|两臂消去成功|原表确能延伸|
|---|---:|---:|
|106 个不同普通行，各试四种主色，保留全部可用承诺|0 / 424|422 / 424|
|上述每种选择再试全部合法保留集|0 / 262,144|262,131 / 262,144|

同一个保留集可来自不同普通行，表中按三元组 $(M,a,P)$ 计数，不按不同列表解计数。§3 给出不靠计数的整体排除。§4 定位 13 个失败三元组。§5 将**固定预染**的阻塞化为两类长度可变的交替结构，§6 说明极小阻塞所需的缺位数无统一上界。

**复算。** 项目根目录运行 `python ENUMERATION/check_forward.py`。只下载本文时，将附录 B 代码保存为 `check_forward.py` 后运行 `python check_forward.py`，只用 Python 3.10 以上标准库，保留断言。可选参数 `--compare` 在原项目目录使用，另调用监督组的 `audit/check_suspect.py` 作交叉核对。

## 1　问题和精确量词

**在线检查**　先读完整静态表，再选主色、普通行和保留集，所有标记依赖这些选择。

**核定向检查**　用精确匹配、标记、局部真色约束与交替游走，不假定目标线图有核完美定向。

**偶圈 DP 检查**　扣去主色、传播同名颜色和交替二染均用一致的真色名，不能搬到任意扭转对应。

原问题取有限简单连通非二部三正则图，有普通三边染色，两岸均至少两点的割至少四条。$Q=\{1,2,3,4\}$，每边列表是 $S_i=Q\setminus\{i\}$ 之一，四种真色合用恰好。下述检验均从同一原输入出发。

- K 要求某色 $a$ 的支撑图 $G_a=(V,\{e:a\in L(e)\})$ 有一份包含极大匹配，预染为 $a$ 后可延伸，且全体未覆盖点 $Z$ 上 $b_z=d_{G[Z]}(z)+d_{G_a}(z)\le1$。
- D 只取原委托的三条规则。同表块指同表边的极大连通分量。D① 在相邻块差异中合并支撑不共块的符号，D② 在双色辅助图中翻转能分开相邻异名单选边的分量，D③ 选一块、任意全图普通见证和块内换名，要求最细分组均可合点或用二接点三角形还原。三条沿用 $(J_*,D_{\rm cost},|E|)$ 字典序，前两项为各点不同表数减一之和与邻边表差 $3-|L(e)\cap L(f)|$ 之和。这里只需否定启动前提，不用任何极小性。
- 新增检验的两臂规则来自 ATG/RELEASE_COST.md §2.2。取任一普通三边分解中的一行 $M$，其余两行并为偶圈系 $C$。选 $a\in Q$，$F=\{e\in M:a\in L(e)\}$，任选 $P\subseteq F$ 保留并全染 $a$，即撤销 $F\setminus P$。未固定的行边 $J=M\setminus P$ 称缺位。每条 $C$ 边两端只要有一个已见 $a$，便从该边表扣去 $a$，其余不动，余表仍有三项的圈边标记。每步选一条缺位及一端，使这一端的两条圈边均有标记，删除该缺位并清掉它两端四条圈边的标记。存在清空 $J$ 的顺序才算这条规则通过。空 $J$ 自动通过。这里允许全部撤销，允许最终解在别处再用 $a$。
- 上述消去是余图非零系数的充分条件。**真正延伸**只要求存在完整列表解在 $P$ 上为 $a$，允许使用别的证明或算法。下文不检验 ATG 其他章节的替代条件。

## 2　同一份闭圈输入

### 2.1　构造与见证

有三个四圈和一个六圈，另有六个共用接点。第 $i$ 行表格给一圈，按序首尾相连，每个圈点再按位置接到右栏的对应接点。圈边及这批辐条都给 $S_i$，合称 $B_i$。

|块|圈点的循环顺序|逐点所接的共用接点|
|---|---|---|
|1|1, 2, 3, 4|21, 22, 23, 24|
|2|5, 6, 7, 8|19, 20, 23, 24|
|3|9, 10, 11, 12|19, 20, 21, 22|
|4|13, 14, 15, 16, 17, 18|20, 19, 21, 22, 23, 24|

接点分三对 $T_1=\{19,20\}, T_2=\{21,22\}, T_3=\{23,24\}$。每个 $T_j$ 上的点恰接除 $B_j$ 外的三块各一次。块的交图是 $K_4$。图简单、三正则、连通，含九圈 $19,5,6,7,23,17,16,15,14,19$。接点各见三张表，其他点各见一张，原分数为 $(12,18,36)$。

每块按圈点顺序，先列该点辐条，再列该点到下一点的圈边。附录 A 有完整数据。普通行和真色串按此边序读。

|块|普通行|真色列表解|
|---|---|---|
|1|12131213|23242324|
|2|12132123|31343134|
|3|21232123|41424142|
|4|323132313231|121312131213|

普通行在各点恰用 1、2、3 各一次，直接从串核验。真色有更简单的解释。每块辐条统一用 $i+1$（4 后回到 1），偶圈交替用 $S_i$ 剩下的两色。接点来自三个不同块，故三条辐条互异。

**可直接绕过这类障碍的充分条件。** 对由若干互不相交的偶圈和独立接点组成的三正则图，假定每个圈点有一条到接点的辐条，每圈连同其辐条共用一张三元表，接点不重复接同一圈。若能给每个圈从其表选一色，使共用接点的圈所选色互异，同一做法必给出解。特别地，若全图只有四种三元表 $S_i$，各接点的三个来源表两两不同，就可直接用上述循环移位。这个条件可处理任意多个这样的圈。若同一接点有两条同型辐条，不能原样套用。

### 2.2　无非平凡小割的手证

若某个割至多三条边，至多切开一个圈。未切开的任意两圈有至少两个共同接点，故若在异岸，至少两条辐条跨割。

- 没有圈被切开时，若所有圈同岸，异岸每个接点要花三条割边，只能有一个。若四圈按 $1+3$ 分岸，独处的圈至少接四个接点，每个都见到两岸，至少花四条。按 $2+2$ 分岸时六个接点各见两岸，需至少六条。
- 有一个圈被切开时，至少花两条圈边，另外三圈必须同岸。每个接点都还接着至少两个完整圈，所以也必须跟这些圈同岸。被切圈中位于另一岸的每个圈点各花一条辐条，故至多一个点。

脚本另遍历 $1+36+630+7140=7807$ 组至多三条删边，恰 24 组断开，均为 $1+23$。

## 3　为什么五条规则在这里同时失效

**K。** 固定任意 $a$，圈 $B_a$ 的全部圈点构成 $G_a$ 的孤点集 $I_a$。任何支撑匹配都漏掉整个圈，故各圈点都有 $b_z\ge2$。无需假设极大、最大或不可延伸。

**D①。** 每色在含它的三个块上连通，按支撑连通分量拆符号后仍各只有一个符号。任意异表差异对在另两块共现。

**D②。** 对任一对 $a,b$，恰含一色的边正是 $B_a\cup B_b$。块内相邻边中间有零条双选边，首尾单选色同名，故在 $H_{ab}$ 连通。选 $j\in\{1,2,3\}\setminus\{a,b\}$，令 $k$ 是剩下的第四个下标。$T_j$ 的两个接点都接 $B_a,B_b,B_k$，在 $B_k$ 接到的两个圈点相邻，包括 $T_1$ 在六圈上的反序。由 $B_a$ 辐条进入第一个接点，经 $B_k$ 辐条、圈边、辐条走到第二接点，再由 $B_b$ 辐条出去。六点互异，中间三条双选边，首尾单选色相异，符合原稿的不相容条件。故整个辅助图连通。

**D③。** 任一块在每个接点的两张外表并为 $Q$，故外表并与块表的交 $U_v=S_i$。任意换名下 $\pi^{-1}(U_v)$ 已占全三行，$A_v^+$ 只能是全行。补叶图连通，最细分组被迫把四或六个接点放在一组。每处有两条真实外行，不能两两不交，也非二接点组。该论证不依赖普通见证。

**两臂规则的末步必要条件。** 先对一般简单三正则输入固定 $M,a,P$ 且 $J\ne\varnothing$。若存在成功顺序，最后一条缺位必有一端 $v$，使两条圈臂 $vu,vw$ 同时满足

$$
u,w\in V(P),\qquad a\notin L(vu)\cup L(vw).
$$

的确，若另端属于其他缺位，该缺位已先被消去，相应标记必已清掉。简单图排除了另端是当前缺位的另一端。故两个另端均有保留预染，臂上要保住三项，原表只能缺 $a$。反过来，满足此条件的端在其他缺位消完后两条标记仍在，故该边局部可作末步，尚需其他缺位能先消完。

**从原表同时排除所有选择。** 若 $I_a$ 非空且每个有两条缺 $a$ 边的点，任取其中两条都至少有一条通向 $I_a$，则对这个 $a$，全部 $M,P$ 均失败。因为 $I_a$ 中的点不可能被预染覆盖，所以 $J$ 非空，末步的两个另端不可能同时被覆盖。在本图，每个接点只见至多一条缺 $a$ 的边。能提供两条的只有 $B_a$ 的圈点，而其三条边中有两条沿孤点圈。每取两条必碰孤点。四个色全部如此。这个证明甚至不要求完美匹配的补图只有偶圈。

**与原路径例的区别。** 原路径两个端点各有两条通往接点的辐条，可以同时避开孤点。监督组的十条承诺证明确实利用了这两个端点。闭圈改动将这个入口完全去掉。

## 4　真正无法延伸的承诺只有哪几种

### 4.1　按包含关系极小的三组承诺

以下数字全是附录 A 的一基边号。本题考虑的 $(M,a,P)$ 中，真正不能延伸恰当且仅当 $a=4$，且 $P$ 包含下列三组之一。必要性靠 §7 的完整有限检验，充分性另有下面的小表证明。

$$
A=\{2,6,10,14,18,22\},\quad
B=\{3,8,10,18\},\quad
B'=\{5,8,10,18\}.
$$

全留时仅两行失败。每行都只须撤一条就有解。

|普通行 $M$|可承诺边集 $F$|保留子集失败数|单撤即成功的边号|
|---|---|---:|---|
|2,6,10,14,18,22,25,27,29,31,33,35|2,6,10,14,18,22|1|2,6,10,14,18,22|
|3,5,8,10,14,18,22,25,27,29,32,35|3,5,8,10,14,18,22|12|8,10,18|

第二行失败要求同时留 8、10、18，且 3、5 至少留一条，14、22 任意，所以有 $3\cdot4=12$ 种。其余行色对即使保留全部可承诺边也有解。这里的极小性针对同色预染承诺，不是删色后不可染子图的极小性。

### 4.2　三组承诺的矛盾如何手算

记边 $e$ 的真色为 $c_e$。在 $A$ 中，前三个四圈各有两条对边指定为 4。另两条圈边的两端都只剩同一对非 4 颜色，故每条这种圈边两端的辐条同色。

在 $B$ 或 $B'$ 中，$c_8=4$，又有 $c_3=4$ 或 $c_5=4$。于是边 2、4、6 均只能用 2、3，三边沿路交替。点 2、3 的辐条都被迫取 4，故 $c_3=c_5=4$。接点 22、23 迫使边 23、13 避开 4。又 $c_{10}=c_{18}=4$，边 12、24 分别避开 4。这样点 7 的边 12、13 占满 1、3，迫使 $c_{14}=4$。点 12 的边 23、24 占满 1、2，迫使 $c_{22}=4$。后两个四圈的两条对边又已被指定。

故两种情形均可写成

$$
\begin{aligned}
s&=c_1=c_7\in\{2,3\}, &t&=c_3=c_5,\\
u&=c_9=c_{15}\in\{1,3\}, &v&=c_{11}=c_{13}\in\{1,3\},\\
w&=c_{17}=c_{23}\in\{1,2\}, &h&=c_{19}=c_{21}\in\{1,2\}.
\end{aligned}
$$

对 $A$ 有 $t\in\{2,3\}$，对 $B,B'$ 有 $t=4$。在六圈 13 至 18 的顺序下，其辐条对应的接点为 20、19、21、22、23、24。各接点另两条边的颜色依次为

$$
(v,h),\ (u,w),\ (s,h),\ (t,w),\ (t,v),\ (s,u).
$$

删去任一对同色的赋值。每个位置的六圈辐条从 $\{1,2,3\}$ 中去掉相应两色，得到候选串 $d_1\ldots d_6$。把 1、2、3 看作两位二进制非零向量，用 $\oplus$ 表示逐位异或。六圈每点的三个真色必为 1、2、3，异或为零。若从一条圈边色 $x$ 开始，其后的圈边颜色只能为 $x\oplus d_1,x\oplus d_1\oplus d_2,\ldots$。故总异或必为零，且含空前缀的前缀异或不能覆盖全部四个向量，否则任意 $x$ 都会使某条边出现零。

|情形|各对互异且总异或为零后剩余的不同串|
|---|---|
|$A$|223311、331122|
|$B,B'$|131322、213321、223311、232322、233323、331122|

每串的前缀异或都遍历 0、1、2、3，矛盾。表只需列出 $s,t,u,v,w,h$ 的至多 64 组初值再按上式过滤。附录的 small_certificates 逐项复算。这里每串都不可能，过滤只用必要条件即足够。其他保留集的可行性由实际真色回溯给出。

## 5　固定预染时，极小阻塞可以按两种交替结构刻画

这是对 audit/RELEASE_JOINT.md 逆序检验的结构补充。固定 $M,a,P$ 和全部初始标记。以下取子集时都**不重算标记、不重选预染**。

### 5.1　阻塞集合

在 $V(J)$ 上称端点 $v$ 受限，若其两条圈臂至少一条初始无标记，记受限端点集为 $T$。给定非空 $S\subseteq J$，定义阻塞条件

$$
\forall v\in V(S),\qquad
v\in T\quad\text{或}\quad N_C(v)\cap V(S)\ne\varnothing . \tag{1}
$$

在简单图上，$C$ 边不会连接同一缺位的两端。若 (1) 成立，任何成功序列中最后处理的 $S$ 成员，两端均受限或已经有臂被先前的 $S$ 成员清掉，矛盾。反之，若不存在这样的非空 $S$，从 $S=J$ 开始取违背 (1) 的端点，记录其缺位并将该边从 $S$ 删去。倒放记录时，该端点两臂原先均有标记，且没有在它之前执行的边碰到这两臂，故顺序成功。空 $J$ 也符合。于是**两臂消去失败等价于存在满足 (1) 的非空子集**。

### 5.2　把两端的条件转成交替闭游走

作辅助红蓝图 $H$。

- 红边为 $J$。蓝边为 $C$ 中两端均在 $V(J)$ 的边。
- 加两个新点 $p,q$ 及一条红边 $pq$。每个 $v\in T$ 向 $p,q$ 各连一条蓝边。其余不加边。

这里的红蓝只标记边的来源。取一条非空闭游走，要求包括首尾在内红蓝交替。读出它用过的**原红边**集合，去掉 $pq$ 和重复经过的边。

**命题。** 两臂消去失败当且仅当 $H$ 有这种交替闭游走。每个包含极小的阻塞集合都能从一条交替闭游走中精确读出。

**证明。** 任一交替闭游走必使用原红边，因为虚拟两点间没有蓝边。它经过一条原红边时，在其两端都要经蓝边进出。通向虚拟点的端点在 $T$，通向原点的蓝边另一端也必经过原红边。因此读出的非空集合满足 (1)。

反向固定满足 (1) 的 $S$，只保留 $V(S)$ 上的红边 $S$ 和内部蓝边。若有受限端点，再保留虚拟红边和这些端点通往 $p,q$ 的蓝边。此时每点都有红边和蓝边。从任一点开始沿红蓝交替走，重复出现同一“所在点、下一步边色”的状态时，其中间一段就是交替闭游走。读出的非空阻塞集合包含于 $S$，若 $S$ 极小便等于 $S$。证毕。

### 5.3　只需两种形状，长度可变

采用 Bhattacharya、Peled、Srinivasan《Cones of closed alternating walks and trails》定理 2.2(i)。对有限红蓝图，在边上放非负实数权重，要求每点的红边权和等于蓝边权和。该锥的极射线来自两种交替闭游走。

1. 红蓝交替的偶圈。
2. 两个各自内部交替的奇圈，用一条路连接其基点，沿此路往返各一次，总游走在每个衔接处也交替。原文称 alternating bicycle，定义允许共基点、连接路为空。这里红边为匹配，具体能出现的形状还要受图本身约束。

在 §5.2 由 $S$ 得到的子图上，闭游走对各边的经过次数给出非零平衡向量。该锥包含在非负正交象限中，无直线。也可截取权重和为一的非空紧多面体，取一个顶点即得极射线。由上述定理，这个子图内已有两种形状之一。其原红边集仍是非空阻塞子集。若 $S$ 包含极小，就恰好读出 $S$。反向由 §5.2，每个这样的形状都给阻塞。**故所有包含极小的阻塞，正好是两类形状读出的原红边集中的包含极小者。** 不能省略最后取极小这一步。

此分类仅对固定的预染和标记成立，判决时可直接用线性时间逆序消去，无需列举所有闭游走。没有把真解延伸或一般 LECC 归约到两种图上。

## 6　极小阻塞没有统一的缺位条数上限

任取 $m\ge2$，取两条长 $2m$ 的圈，顶点分别为 $x_i,y_i$，下标从 0 开始模 $2m$。用完美匹配 $x_i y_{\sigma(i)}$ 连接两圈，其中 $\sigma$ 仅交换 0、1。图简单、连通、三正则。$x_1,x_2,y_2,y_1,y_0,x_1$ 是五圈。至多三条边的割至多切开一个圈，两圈完整异岸至少要切 $2m$ 条边。只切一个圈时异岸每个圈点各花一条跨边，故只能孤立一个点。

令 $M$ 在两圈内都取 $2j$ 与 $2j+1$ 之间的边。补图交替使用跨边和圈内剩余匹配，故全是偶圈，$M$ 确为普通三边分解的一行。$x$ 圈及所有跨边给 123，$y$ 圈给 124。主色 4，保留 $M$ 在 $y$ 圈的全部 $m$ 条边，恰是零撤销。其余 $m$ 条 $x$ 圈匹配边就是 $J$。

$x$ 圈点都不受限。每个点的一臂向 $y$，另一臂沿 $x$ 圈接下一条或上一条缺位。全体 $J$ 满足 (1)。任何非空阻塞只要包含一条缺位，两端就要求两个方向的相邻缺位也在其中，沿圈传播得到全部 $J$。因此唯一极小阻塞有 $m$ 条缺位。另一方面，跨边统一染 3，$x$ 圈交替染 1、2，$y$ 圈的保留边染 4、其余染 1，确实延伸。

故在原测试小类内，即使零撤销、预染真实可延伸，也不能只列一个有固定大小上限的阻塞清单。这个族只对所给 $M,a,P$ 断言极小阻塞无界，不对所有选择同时断言。

## 7　正向核验如何覆盖全部选择

### 7.1　两种不同的枚举方式

监督组留下的逆序脚本先枚举完美匹配，再检查补图是否全是偶圈。新脚本从实际普通三边染色出发，固定顶点 1 的三条关联边按编号依次为 1、2、3，再逐边回溯。全局换名作用在每份正常染色上恰有一个这样的代表，故枚举得到所有无序普通分解。每份都取全部三行再按实际边集去重。给定行以后，其他两行只通过它们的并 $C$ 参与计算，不会因去重遗漏选择。真色保留原名，逐个遍历。

给定 $M,a$，用 12 位记录初始缺位集 $J$，强制包含 $M\setminus F$，其余任意。每个掩码和保留集 $P$ 一一对应。对已按正向清掉的缺位集 $d$，用一组比特记录哪些初始 $J$ 能到达它。初始 $d=\varnothing$ 容纳全部合法 $J$。欲选未处理的第 $i$ 个行边的一端 $v$，令 $k$ 依次是两臂另端所属的行边编号。精确要求为

- $i\in J\setminus d$。
- 两个 $k$ 均不在 $d$，保证该臂未被此前操作清掉。
- 若某条臂的原表含 $a$，其 $k$ 必须在 $J$，否则初始时臂已被预染扣色。原表缺 $a$ 的臂无此限制。

把通过的全部初始 $J$ 并入 $d\cup\{i\}$ 的记录。每步掩码增加，依数值升序即可。按步数归纳，此转移恰好枚举所有合法顺序的可达状态。两端若均可选，消去后同样清掉四臂，无需区分到达历史。最终第 $J$ 组中包含 $J$ 自身，恰好表示可消完。没有使用逆序末步条件剪枝。

### 7.2　对照与真实延伸

|固定图表|无序分解|不同普通行|行色选择|含全部撤销集|两臂成功数，按撤销数分列|
|---|---:|---:|---:|---:|---|
|本稿闭圈图|91|106|424|262,144|0|
|原路径图，ENUMERATION/JOINT.md §2|36|56|224|125,952|撤 0 条有 44 种|
|ATG/RELEASE_COST.md §4，$t=1$|78|95|380|253,824|撤 3、4、5 条依次有 13、13、5 种|

表中三张图都只有 24 点，图和列表不同。ATG 例换普通分解后有两臂成功选择，未推翻其对指定分解的结论。该例原文另给换分解后无需撤销的**真实**解，与两臂最少撤三条并不冲突。

闭圈图逐色三元组数为 75,776、78,080、78,080、30,208。对每个 $(M,a)$ 先将 $F$ 全染为 $a$，直接对所有未定边用实际表回溯，选择当前候选最少的边，遍历全部合法色直至成功或穷尽。当 $F$ 有解，陆续放松承诺仍可沿用同一解。只有两组 $(M,a)$ 需要检查子集。其保留集由小到大检查，含已证无解子集者必然失败，不再递归。其余每个成功叶都核对表内性和每点异色。此处原预染是输入，未承诺的边可以再用 $a$。两组共有 $2^6+2^7=192$ 个保留子集，含 13 个失败，得到 $262144-13=262131$ 个成功三元组。另用 PySAT 的 MiniSat22 以同边恰选一个表色、邻边同色互斥的模型交叉核对闭圈图全留时各色成功数，得到 106、106、106、104。SAT 探查不承担无解证明，复算不依赖外部求解器。

**独立性边界。** 监督组构造和初步数字来自项目文件 audit/check_suspect.py。闭圈边表、两份染色见证取自该文件，两个对照按原构造重写。正向转移和普通染色生成另写。比较模式逐图核对输入、所有普通行的集合以及每个行色对的总数和通过数。没有逐份对比两个程序的全部中间状态。默认模式使用文内数据独立运行。本文的程序与手证共用定义和图表，属于本组自查，未将相同输入上的一致计作整项外部复现。

## 8　检索、适用范围及停止点

- 本轮查 [arXiv 美式](https://arxiv.org/search/?query=%22list+edge+coloring%22+conjecture&searchtype=all)、[英式](https://arxiv.org/search/?query=%22list+edge+colouring%22+conjecture&searchtype=all)、预染匹配、Alon–Tarsi、图多项式、交替路和交替闭游走。另查 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring) 与 [英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 修订 4680，以及 cubic list edge colouring、precoloured matching、edge choosability、alternating paths 等。部分 arXiv 后续搜索返回 429。通过 OpenAlex 核对交替锥论文的标识并直接取得原文。所见未给出一般静态 LECC 的完整解或本题相同判据的全称结果。检索不穷尽，不主张首创。
- **实际使用的论文。** [Bhattacharya–Peled–Srinivasan，定理 2.2(i)](https://arxiv.org/pdf/math/0511692) 及[正式出版记录](https://doi.org/10.1016/j.laa.2007.01.013)。§5.3 用的是实数非负平衡锥的极射线结论，未把整数闭游走的不可分解性等同极射线。§5.1–5.2 与 §6 不依赖该外部定理。
- [Edwards 等定理 8](https://arxiv.org/pdf/1407.4339)的次三度图预染延伸允许统一四元调色板，不提供逐边各禁一色下的延伸保证。[Hefetz 定理 1.2 与定义 1.3](https://arxiv.org/pdf/0911.2099)说明非零系数条件的用途。[Jafari 预印本 v2](https://arxiv.org/abs/2608.22895v2)仅核摘要，涉及特定完全图族。两臂规则来自项目 ATG 组的系数稿，不需要算术张量几何的秩假设。
- 通过 GitHub 查两种拼写及 cubic edge choosability，核对 [在线 G8 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean)、[静态题面](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/wpc-list-edge-colouring-conjecture.lean)、[R3 归约](https://cdn.jsdelivr.net/gh/lefttosolve2/open-math-agents@main/reductions/wpc-list-edge-colouring-conjecture.R3.lean)。题面首次 503，重取和备用来源均成功。所见静态题面仍有占位，归约以 H1、H2 为前提，在线分离不否定离线版本。没有重编这些外部工程。
- **对原任务的影响。** 给原四规则再加上所有普通分解下的两臂规则，仍无法保证覆盖。凯尔希组对所有极大匹配均失败的假设在本例上不成立，§4 的极小固定承诺也不等于其删色后定义的危险子图。递降组原三规则确实不能启动，其他重选和极小坏图上的还原仍然开放。两臂失败不排除其他非零系数证书。本轮已完成监督组遗留的三份对照，未加阶、未找最小例、未扩大图表穷举。结构分类没有给出一般坏输入必有可行预染或可还原构形的证明。

## 附录 A　闭圈图边序、列表和双见证

|边号|端点|三元表|普通行|真色|
|---:|---|---|---:|---:|
|1|1–21|234|1|2|
|2|1–2|234|2|3|
|3|2–22|234|1|2|
|4|2–3|234|3|4|
|5|3–23|234|1|2|
|6|3–4|234|2|3|
|7|4–24|234|1|2|
|8|4–1|234|3|4|
|9|5–19|134|1|3|
|10|5–6|134|2|1|
|11|6–20|134|1|3|
|12|6–7|134|3|4|
|13|7–23|134|2|3|
|14|7–8|134|1|1|
|15|8–24|134|2|3|
|16|8–5|134|3|4|
|17|9–19|124|2|4|
|18|9–10|124|1|1|
|19|10–20|124|2|4|
|20|10–11|124|3|2|
|21|11–21|124|2|4|
|22|11–12|124|1|1|
|23|12–22|124|2|4|
|24|12–9|124|3|2|
|25|13–20|123|3|1|
|26|13–14|123|2|2|
|27|14–19|123|3|1|
|28|14–15|123|1|3|
|29|15–21|123|3|1|
|30|15–16|123|2|2|
|31|16–22|123|3|1|
|32|16–17|123|1|3|
|33|17–23|123|3|1|
|34|17–18|123|2|2|
|35|18–24|123|3|1|
|36|18–13|123|1|3|

## 附录 B　可单独运行的完整正向核验

~~~python
"""Forward verification of the supervisor's three fixed inputs, Python 3.10+.
Default: embedded data, no imports from the project. --compare: original reverse code.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Keep assertions enabled.")

DATA = """id,u,v,missing,ordinary_row,list_color
1,1,21,1,1,2
2,1,2,1,2,3
3,2,22,1,1,2
4,2,3,1,3,4
5,3,23,1,1,2
6,3,4,1,2,3
7,4,24,1,1,2
8,4,1,1,3,4
9,5,19,2,1,3
10,5,6,2,2,1
11,6,20,2,1,3
12,6,7,2,3,4
13,7,23,2,2,3
14,7,8,2,1,1
15,8,24,2,2,3
16,8,5,2,3,4
17,9,19,3,2,4
18,9,10,3,1,1
19,10,20,3,2,4
20,10,11,3,3,2
21,11,21,3,2,4
22,11,12,3,1,1
23,12,22,3,2,4
24,12,9,3,3,2
25,13,20,4,3,1
26,13,14,4,2,2
27,14,19,4,3,1
28,14,15,4,1,3
29,15,21,4,3,1
30,15,16,4,2,2
31,16,22,4,3,1
32,16,17,4,1,3
33,17,23,4,3,1
34,17,18,4,2,2
35,18,24,4,3,1
36,18,13,4,1,3"""
records = [tuple(map(int, s.split(','))) for s in DATA.splitlines()[1:]]
assert [r[0] for r in records] == list(range(1, 37))
closed = [(u,v,c) for _,u,v,c,_,_ in records]
V = set(range(1,25))
Q = {1,2,3,4}

def controls():
    # Same labelling as the supervisor. Edge positions below are one-based.
    paths, rings = [], []
    for i in range(1,5):
        first = 4*i-3
        paths.extend((x,x+1,i) for x in range(first,first+3))
        for h in range(2):
            for d in range(1,4):
                x = first + (1+h if d==3 else 3*h)
                paths.append((x,17+4*h+(i-1+d)%4,i))
    for i in range(4):
        u = 6*i+1
        v = (u+5)%24+1
        rings.extend((u+j,u+(j+1)%6,i+1) for j in range(6))
        ports = (3,1,2) if u==1 else (0,1,2)
        inner = (0,4,5) if v==1 else (3,4,5)
        rings.extend((u+s,v+t,1+(i-1)%4) for s,t in zip(ports,inner))
    return paths,rings

def setup(data):
    global E, ends, miss, inc, near, lists
    E = set(range(1,37))
    assert len(data)==36
    ends = {i:frozenset((u,v)) for i,(u,v,m) in enumerate(data,1)}
    assert all(len(p)==2 and p<=V for p in ends.values()) and len(set(ends.values()))==36
    miss = {i:m for i,(u,v,m) in enumerate(data,1)}
    assert set(miss.values()) == Q
    lists = {e:Q-{miss[e]} for e in E}
    inc = {v:{e for e in E if v in ends[e]} for v in V}
    assert all(len(es)==3 for es in inc.values())
    near = {e:set.union(*(inc[v] for v in ends[e]))-{e} for e in E}

def verify(col, domains):
    assert set(col)==E and all(col[e] in domains[e] for e in E)
    assert all(len({col[e] for e in s})==3 for s in inc.values())

def colourings(domains, fixed):
    # Exact search; no constraint on uncommitted occurrences of the main colour.
    col = dict(fixed)
    assert all(col[e] in domains[e] and all(col.get(f)!=col[e] for f in near[e]) for e in col)
    def dfs(left):
        if not left:
            verify(col,domains)
            yield col.copy()
            return
        options = {e:domains[e]-{col[f] for f in near[e] if f in col} for e in left}
        e = min(left,key=lambda i:(len(options[i]),i))
        for c in sorted(options[e]):
            col[e] = c
            yield from dfs(left-{e})
            del col[e]
    yield from dfs(E-col.keys())

ordinary = {e:{1,2,3} for e in range(1,37)}
def rows():
    # At vertex 1 each decomposition admits exactly one normalization.
    normalized = dict(zip(sorted(inc[1]),(1,2,3)))
    seen = set()
    decomp = set()
    for z in colourings(ordinary,normalized):
        triple = tuple(tuple(e for e in sorted(E) if z[e]==r) for r in (1,2,3))
        assert triple not in decomp
        decomp.add(triple)
        seen.update(triple)
    return sorted(seen),len(decomp)

def walk(seed,neighbors):
    found = {seed}
    while True:
        old = len(found)
        found.update(set().union(*(neighbors(x) for x in found)))
        if len(found)==old:
            return found

def check_graph():
    verify({e:r for e,_,_,_,r,_ in records},ordinary)
    verify({e:c for e,_,_,_,_,c in records},lists)
    index = {pair:e for e,pair in ends.items()}
    odd = [19,5,6,7,23,17,16,15,14]
    assert len(odd)==len(set(odd)) and len(odd)%2
    assert all(frozenset(p) in index for p in zip(odd,odd[1:]+odd[:1]))
    def component(x,gone):
        return walk(x,lambda v:set().union(*(ends[e] for e in inc[v]-gone)))
    tests = separated = 0
    for k in range(4):
        for cut in combinations(E,k):
            gone = set(cut)
            tests += 1
            A = component(1,gone)
            if A!=V:
                separated += 1
                assert sorted([len(A),24-len(A)])==[1,23] and k==3
                assert component(min(V-A),gone)==V-A
    assert (tests,separated)==(7807,24)
    blocks = {a:{e for e in E if miss[e]==a} for a in Q}
    types = {v:{miss[e] for e in inc[v]} for v in V}
    assert sum(len(t)-1 for t in types.values())==12
    assert sum(miss[e]!=miss[f] for v in V for e,f in combinations(inc[v],2))==18
    for a,B in blocks.items():
        assert walk(min(B),lambda e:near[e]&B)==B
        I = {v for v in V if inc[v]<=B}
        W = {v for v in V if inc[v]&B}-I
        assert len(I)==len(W)>=4
        assert all(sum(ends[e]<=I for e in inc[v])==2 for v in I)
        assert all(len(inc[v]&B)==1 and set.union(*(lists[e] for e in inc[v]-B))==Q for v in W)
        # Every two edges missing a at v include an edge going to an isolate.
        for v in V:
            for e,f in combinations(inc[v]&B,2):
                assert ((ends[e]|ends[f])-{v})&I
    for a,b in combinations(sorted(Q),2):
        assert any({a,b}<=s for s in types.values()) and len(Q-{a,b})==2
        # Generate a length-five path instead of relying on preselected bridges.
        def bridges(vs,labels):
            if not labels:
                yield vs
                return
            v = vs[-1]
            for e in inc[v]&blocks[labels[0]]:
                w, = ends[e]-{v}
                if w not in vs:
                    yield from bridges(vs+[w],labels[1:])
        p = next(p for k in sorted(Q-{a,b}) for x in sorted(V)
                 for p in bridges([x],[a,k,k,k,b]))
        assert len(p)==len(set(p))==6
        print("H",a,b,p)
    print("closed graph: witnesses, cuts, K, D1-D3 and last-step obstruction OK")

# Bit j of a Python integer refers to initial vacancy mask j, 0 <= j < 4096.
N = 1<<12
ALL = (1<<N)-1
IN = [sum(1<<j for j in range(N) if j>>i&1) for i in range(12)]
def forward(M,a):
    owner = {v:i for i,e in enumerate(M) for v in ends[e]}
    initial = ALL
    for i,e in enumerate(M):
        if miss[e]==a:
            initial &= IN[i]
    options = []
    for i,e in enumerate(M):
        for v in ends[e]:
            hit,allowed = 0,IN[i]
            for f in inc[v]-{e}:
                w, = ends[f]-{v}
                k = owner[w]
                assert k!=i
                hit |= 1<<k
                if miss[f]!=a:
                    allowed &= IN[k]
            options.append((1<<i,hit,allowed))
    # dp[d] holds exactly the initial J for which d has already been deleted.
    dp = [0]*N
    dp[0] = initial
    win = 0
    for d,group in enumerate(dp):
        if not group:
            continue
        if (group>>d)&1:
            win |= 1<<d
        for bit,hit,allowed in options:
            if not (d & (bit|hit)):
                dp[d|bit] |= group & allowed
    return initial,win

def actual(M,a):
    F = {e for e in M if miss[e]!=a}
    def fits(S):
        return next(colourings(lists,{e:a for e in S}),None) is not None
    if fits(F):
        return [],0
    minimal = []
    count = 0
    for k in range(len(F)+1):
        for t in combinations(sorted(F),k):
            S = set(t)
            if any(B<=S for B in minimal):
                count += 1
            elif not fits(S):
                minimal.append(S)
                count += 1
    print("infeasible full row",M,"colour",a,"promises",sorted(F),
          "cores",[sorted(s) for s in minimal],"failures",count)
    return minimal,count

def small_certificates():
    # x,y,z are the three free spoke pairs, repeated on opposite sides below.
    from itertools import product
    for t_values,expected in [((2,3),{"223311","331122"}),
            ((4,),{"131322","213321","223311","232322","233323","331122"})]:
        found = set()
        for s,t,u,v,w,h in product((2,3),t_values,(1,3),(1,3),(1,2),(1,2)):
            pairs = [(v,h),(u,w),(s,h),(t,w),(t,v),(s,u)]
            if any(x==y for x,y in pairs):
                continue
            for word in product(*({1,2,3}-{x,y} for x,y in pairs)):
                state = 0
                seen = {0}
                for c in word:
                    state ^= c
                    seen.add(state)
                if state==0:
                    found.add(''.join(map(str,word)))
                    assert seen=={0,1,2,3}
        assert found==expected
        print("parity-filtered spoke words",sorted(found))

def compare_module():
    import importlib.util
    source = Path(__file__).resolve().parent.parent/'audit'/'check_suspect.py'
    spec = importlib.util.spec_from_file_location("original",source)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def main():
    other = compare_module() if "--compare" in sys.argv else None
    controls_data = controls()
    if other:
        test,r,c = other.closed()
        assert list(test)==closed and r==[t[4] for t in records] and c==[t[5] for t in records]
        assert list(other.path_control())==controls_data[0]
        assert list(other.ring_control()[0])==controls_data[1]
    for name,data,expected in zip(("closed","paths","rings"),(closed,*controls_data),
            ((91,106,262144,{}),(36,56,125952,{0:44}),(78,95,253824,{3:13,4:13,5:5}))):
        setup(data)
        if name=="closed":
            check_graph()
            small_certificates()
        R,n = rows()
        if other:
            inc0 = other.incs(data)
            rows0 = {tuple(sorted(e+1 for e in m)) for m in other.perfect(data,inc0,V)
                     if other.complement(data,inc0,m)}
            assert set(R)==rows0
        totals,passed,bad = Counter(),Counter(),Counter()
        fullbad = Counter()
        cores = set()
        for M in R:
            for a in sorted(Q):
                ini,win = forward(M,a)
                totals[a] += ini.bit_count()
                if other:
                    m = tuple(e-1 for e in M)
                    C,_ = other.complement(data,inc0,m)
                    old = other.reverse(data,m,C,a)
                    assert ini.bit_count()==sum(old.values())
                    assert win.bit_count()==sum(v for (k,s),v in old.items() if s=='pass')
                    if name=="closed":
                        assert all(s=='no_last' for k,s in old)
                h = sum(miss[e]==a for e in M)
                while win:
                    j = (win&-win).bit_length()-1
                    passed[j.bit_count()-h] += 1
                    win &= win-1
                    if name=="closed":
                        raise AssertionError(("unexpected win",M,a,j))
                if name=="closed":
                    core,count = actual(M,a)
                    if count:
                        bad[a] += count
                        fullbad[a] += 1
                        cores.update(tuple(sorted(s)) for s in core)
        print(name,"decompositions",n,"rows",len(R),"choices",4*len(R),
              "all",sum(totals.values()),"by colour",dict(totals),
              "passes by number released",dict(sorted(passed.items())))
        assert (n,len(R),sum(totals.values()),dict(passed))==expected
        if name=="closed":
            assert bad=={4:13} and fullbad=={4:2}
            assert cores=={(3,8,10,18),(5,8,10,18),(2,6,10,14,18,22)}
            print("true extension, no release",4*len(R)-sum(fullbad.values()),
                  "all releases",sum(totals.values())-sum(bad.values()))
    print("PASS", "with comparison" if other else "standalone")

if __name__=="__main__":
    main()
~~~

## 附录 C　原项目交叉核验输出

运行命令为 `python -B ENUMERATION/check_forward.py --compare`。默认模式只有最后一行的模式标识不同。

~~~text
H 1 2 [1, 21, 11, 10, 20, 6]
H 1 3 [3, 23, 7, 6, 20, 10]
H 1 4 [3, 23, 7, 6, 20, 13]
H 2 3 [7, 23, 3, 2, 22, 12]
H 2 4 [7, 23, 3, 2, 22, 16]
H 3 4 [11, 21, 1, 4, 24, 18]
closed graph: witnesses, cuts, K, D1-D3 and last-step obstruction OK
parity-filtered spoke words ['223311', '331122']
parity-filtered spoke words ['131322', '213321', '223311', '232322', '233323', '331122']
infeasible full row (2, 6, 10, 14, 18, 22, 25, 27, 29, 31, 33, 35) colour 4 promises [2, 6, 10, 14, 18, 22] cores [[2, 6, 10, 14, 18, 22]] failures 1
infeasible full row (3, 5, 8, 10, 14, 18, 22, 25, 27, 29, 32, 35) colour 4 promises [3, 5, 8, 10, 14, 18, 22] cores [[3, 8, 10, 18], [5, 8, 10, 18]] failures 12
closed decompositions 91 rows 106 choices 424 all 262144 by colour {1: 75776, 2: 78080, 3: 78080, 4: 30208} passes by number released {}
true extension, no release 422 all releases 262131
paths decompositions 36 rows 56 choices 224 all 125952 by colour {1: 31488, 2: 31488, 3: 31488, 4: 31488} passes by number released {0: 44}
rings decompositions 78 rows 95 choices 380 all 253824 by colour {1: 61312, 2: 62464, 3: 66048, 4: 64000} passes by number released {3: 13, 4: 13, 5: 5}
PASS with comparison
~~~
