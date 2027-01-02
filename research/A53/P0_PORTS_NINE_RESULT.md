# P0 六端口九状态的实现性

2026-12-22 至 23 日，北京时间。内部阶段报告，含有限搜索、结构检查、全部复核源码与数据。所有端口使用同一套三种色名。

**主问题未决。** 未找到实现这九词的真实六极点，也没有任意规模的不可能性证明。本轮排除内部点数 $n\le28$，因此若有实现，必有 **$n\ge30$**。第 3、4 节给出可手核的 **$n\ge20$**，其中 18 点有八张短证书。20 至 28 点的排除是本机计算机辅助证明稿，尚无外审或形式化。没有使用 LECC、预染色归纳假设或平面性。

**不限图阶的进展。** **二部图全部排除**，见第 4 节的跨列增广路证明。任一实现的三条 01 路与三条 02 路有六个强制相交处。每条内边的条件颜色频率服从一个线性公式。点数最少的实现没有把端口分成三对三的三边割。三边割结论只需一个 958 个搜索节点的小分类，与 28 点计算独立。

在线屏障　对给定全局三色的完整染色做交换和计数，无在线选色策略。Catlin 八点图的在线指标仍为 4。  
核定向屏障　只用端口路径、三组匹配与有限枚举，不假定线图有指定出度的核完美定向。  
DP 屏障　一条边两端必须使用同一色名，双色路径和偶圈共用同一个换名。偶圈上扭转的 DP 对应不在论证范围。

## 1　查新和方法依据

查询于 2026-12-22。arXiv 精确词组 list edge coloring conjecture 和 list edge colouring conjecture 分别返回 6 和 2 条。另查 multipoles、snarks、6-decomposition、Tait colouring、colouring sets、6-poles、E13、colouring defect、edge-Kempe、coloring count cones，并沿 Crossref、Semantic Scholar 书目与引用追踪。查到的工作中未见一般离线 LECC 的解答或直接判定本题九词的结果。不据此断言新颖性。

- [Karabáš 等，作者稿 v2](https://arxiv.org/pdf/2308.13639v2) 的 Remark 7.3、Problem 2 在[正式版](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i2p6/pdf)改为第 30 页 Remark 7.8、Problem 7.9。问题问一个缺陷为 3 的 snark 是否可有删除后能三边染色、但本身不是六边形核的六圈。紧接的一段称它和 $E_{13}$ 的实现性密切相关。该段没有列出 $E_{13}$ 的词表，也没有给出与本题的等价关系。
- [6-decomposition of snarks](https://doi.org/10.1016/j.ejc.2012.07.019) 的书目与[机构库](https://repozitorij.upr.si/IzpisGradiva.php?id=7099)已查，出版商摘要与 PDF 本轮均返回 403，机构库导向出版商。OpenAlex 引用查询返回 429，改查 Semantic Scholar 两篇的引用条目。后续抽查了 [2406.16618](https://arxiv.org/abs/2406.16618)、[2505.17569](https://arxiv.org/abs/2505.17569)、[2611.32276](https://arxiv.org/abs/2611.32276) 等预印本全文关键词，未从中取得相同词表或通用实现定理。引用检索非穷尽。**本报告不认定本题为 $E_{13}$，也不声称解决 Problem 7.9。**
- [Fiol–Vilaltella](https://doi.org/10.37236/3629) 的[作者稿](https://arxiv.org/abs/1308.0480)给出多极点、独立边、状态与可约性的标准框架。下文在最小实现里做替换时，用非空子集的换色闭合性证明替换后完整关系不变。
- [Dvořák–Lidický，正式版](https://doi.org/10.1002/jgt.22767)，[作者稿 v2](https://arxiv.org/pdf/1907.04066v2) 第 1.2 节 Observation 4、式 (2)、Theorem 5，及[作者代码页](https://lidicky.name/pub/4cone/)和 [rays_test.sage](https://arxiv.org/src/1907.04066v2/anc/rays_test.sage)。已读配对与延拓数分解、五端口同一预染色的多组计数约束。本轮实际使用带同异色信息的端口配对和固定边界换色双射。删除平面情形的不交叉条件，未调用平面锥分类，未重跑作者的平面程序。
- [Palomar 000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000053-v1.json) 和 [GitHub 固定提交的 Main.lean](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 已查，G8_separation 的三项指标为 3、3、4。没在本机重编。普通三边染色不假设只有一个交换类，参见 [Goedgebeur–Östergård](https://arxiv.org/abs/2105.01363)。

## 2　九词的统一坐标

原顺序 0 到 5 的九词为

~~~text
000000 001010 001212 001221 010001 010212 010221 011011 012012
~~~

一次性按 $(0,4,5,3,2,1)$ 读成 $L_0,L_1,L_2,R_0,R_1,R_2$，每个词仅按色名首次出现顺序正规化。得到

~~~text
000000 001001 010010 011011 012021 012102 012120 012201 012210
~~~

记目标为 $W$。对带色名边界 $(L,R)$，有一个等价判据。

- 若 $L$ 有重复色，则 $R=L$。
- 若 $L$ 三色齐全，则 $R$ 也须三色齐全，且 $R\ne L$。

共 $21+6\cdot5=51$ 个带名元组。模换名为九词。任何两个端口在某词中颜色不同，故不能有独立边。全同词又迫使六个端口所在顶点互异。无端口分量若可染可删，若不可染则连全同词也没有。以下枚举未要求连通。

三价点计度给出 $3n=2|E_{\rm int}|+6$，所以 $n$ 偶。逐色计度，每色在六口出现偶数次。模换名共有 31 词，分为全同、4+2、2+2+2 三类，数量依次为 1、15、15。

**换色闭合。** 固定一份延拓和一个颜色对。每个内部顶点恰有两条活动边，故活动半边按交替路径两两配对，另可有圈。任意子集的整路径翻转仍合法。每对端点同色或异色已由当前词给定。于是对每词、每色对，必有一个配对的全部翻转结果都在状态集内。

在 $W$ 上只要保留一个词且满足此条件，就必须保留所有九词。附录 structure.py 对 511 个非空子集逐一验证，并检查每个词、每个色对恰有一个允许的翻转结果集。这里可直接看出连通性。全同与三个 4+2 词经同列翻转相连。每个 4+2 词经下节的交叉配对连到一个换位。三色齐全的右侧排列中，任一换位通过翻转左边含其固定列的两色路径，可到达两种三循环。反向也成立，具体配对由下节给出，或逐项查附录的小枚举。

**替换原则。** 用较小的同端口数构件替换一个区域。若保留原来某个真实边界延拓，且替换件每个端口状态均可在原区域中复原，则整个新图的状态集是 $W$ 的非空子集。它自身满足换色闭合，故恰为 $W$。独立边可直接拼接，形成无顶点的闭圈时可丢弃。若拼接会产生自环则保留的正常染色本身已不可能。此原则只说普通三色的完整状态集，不保证保留延拓次数。

## 3　六个必须相交的位置

固定全同 000000 的一份延拓。对任意 0 与另一色，翻转一条端口路径只改变两个位置。可行的 4+2 词中，少数对必为同一列 $L_i,R_i$。令 $A_i$ 为 01 路，$B_i$ 为 02 路，二者端点都在第 $i$ 列。

**交叉配对。** 翻转 $A_i$ 后第 $i$ 列为 1，其余 $j,k$ 两列为 0。考察新的 02 路。若配成同列，翻一条得到两侧完全相同的彩虹，禁止。若两左配对、两右配对，翻一条会让左侧出现重复色且两侧不同，也禁止。因此只许

$$
L_j\longleftrightarrow R_k,\qquad L_k\longleftrightarrow R_j.
$$

若 $B_j$ 与 $A_i$ 没有公共顶点，翻转 $A_i$ 后 $B_j$ 仍连原端点，不可能。每一公共点处两条路径都经过同一条 0 色关联边。因端口列不同，它必为内边。同色对的路径彼此顶点不交，所以 $i\ne j$ 的六个有序对必须各占至少一条不同的 0 色内边。

全同染色的 0 色内边恰为六个端口顶点之外的完美匹配，数目 $m=(n-6)/2$。于是 $m\ge6$，即 **$n\ge18$**。这一步已覆盖 16 点，不依赖旧有 4 至 14 点图生成。

**第二次翻转后的约束。** 更一般地令 $p,q$ 为 1、2 的任意次序。先翻第 $i$ 列的 $0p$ 路，再翻新 $0q$ 路 $L_jR_k$。按列 $i,j,k$ 读，两侧分别为 $(p,q,0)$ 和 $(p,0,q)$。在 $p,0$ 上，$L_i$ 只能配到 $L_k$。若配 $R_i$，翻转产生两侧不同的重复色词。若配 $R_j$，翻转得到 $(0,q,0)$ 和 $(p,p,q)$，也被禁止。相同理由在 $p,q$ 上强制 $L_i$ 配 $L_j$。这两项都从当前的真实染色追踪。筛选没有把不同轮次的配对独立任选。


## 4　跨列增广路和非二部性

**跨列增广路必留下奇圈。** 仍固定任意全同延拓，记其零色内匹配为 $M$。把六个端口顶点看成未匹配点。若一条简单路 $P$ 以不同列的端口顶点为两头，首尾边不在 $M$，沿途交替使用非匹配边与匹配边，则 $M'=M\triangle E(P)$ 多覆盖了这两点。把 $M'$ 及另四个端口半边染成 0。余下内边中，两头度 1，其余各点度 2，故为一条路及若干圈。若所有圈为偶圈，就能用 1、2 交替染完，包括路两端的半边。这给出恰有四个 0 且两个例外位置分属不同列的禁词。故这些圈中必有奇圈。

**怎样保证有这样的路。** 取 $i\ne j$。从 $A_i$ 任一端走到第一次遇到 $B_j$。首遇处是公共匹配边的一个端点。走完这条匹配边，在另一端改沿 $B_j$ 的非匹配边出发，一直走到其端口。由于此前的前缀不碰 $B_j$，得到的是简单增广路。也可把 $A,B$ 对调。特别地，**任意阶二部图都不可能实现 $W$**。这里还说明，任何两端口顶点都不相邻。异列相邻会给出一条单边增广路，其余圈是原 12 偶圈的一部分。同列相邻则其边在 1、2 中占一色，相应的 $A_i$ 或 $B_i$ 只有这条内边，违反第 3 节。

**更强的计数。** 将 1、2 构成的每个偶圈交替标 $+,-$，各圈可以独立选择正反。令 $D\subseteq M$ 为端点同号的匹配边集，令 $t=|D|$。对每种这样的标号，

$$
t\ge3,\qquad t=3\ \Longrightarrow\ \text{六个端口顶点全同号}.
$$

证明如下。任意跨列增广路必须经过 $D$。否则增广后留给 1、2 的内边均跨号，不可能有奇圈。

- 若某条 $A_i$ 不含 $D$，则每条 $B_j$（$j\ne i$）至少含两条 $D$ 边。否则在 $B_j$ 上选一条与 $A_i$ 的公共匹配边，从可以避开唯一可能的 $D$ 边的那一端走向它。至多走到这条公共边就已第一次遇到 $A_i$，改走 $A_i$ 可以全程避开 $D$。故这种情况下 $t\ge4$。交换 $A,B$ 同理。
- 若 $t\le3$，三条 $A$ 路各含至少一条 $D$ 边，三条 $B$ 路也如此。只能 $t=3$ 且每路各含一条。每条路内边数为奇数，仅一边同号，故同一列两头同号。
- 若两列 $i,j$ 的符号不同，考虑 $A_i,B_j$。若两路所含的 $D$ 边不同，则任选一个公共匹配边，从 $A_i$ 上可避开自身那条 $D$ 边的一头走向它。按首遇规则转到 $B_j$ 后，拼出的增广路至多含一条 $D$ 边。路长为奇数，两头异号，故同号边数必须为偶数，只能是零，矛盾。因此每个符号不同的有序列对都要共用一条 $D$ 边。三列若不全同号，有四个这样的有序对，而每条 $D$ 边只属于一个有序对，不够。

这就证明了断言。取等时，两侧顶点数相同，六个端口顶点都在一侧。逐侧计数可见三条同号匹配边都在另一侧。这里没有排除取等，也没有对任意顶点二分作此断言。

**推论。** 删一条内边或一个内部顶点就能变成二部图的情形也全排除。否则先对删后的图二分，再添回所删对象。补回一个顶点时，把它放在至多含一条关联边另一端的一侧即可，因为它的内度至多为 3。这样至多一条内边同侧。但每条 12 偶圈上同侧边数必为偶数，故该二分已经在每条 12 圈上交替，与 $t\ge3$ 矛盾。类似地，若某个二分恰有两条同侧内边，则在每份全同延拓中，两者必同时在同一个 12 圈上，否则仍会违反偶性或 $t\ge3$。

### 4.1　八张短证书手工排除 18 点

在 $m=6$ 时，六条零边恰为 $e_{ij}=A_i\cap B_j$（$i\ne j$），每对只共用一条边，没有 01 或 02 交替圈。从左到右走每条路，在 $e_{ij}$ 上记两条路同向为 0，反向为 1。

**六个方向位相同。** 假设 $A_i$ 依次经过 $e_{ij},e_{ik}$，按 $A_i$ 的走向记这两条边的入口、出口为 $u,v$ 和 $w,z$。翻转 $A_i$ 后，02 路在这四点间的重新连接为 $v$ 接 $w$，以及 $u$ 经 $L_i$、原来的 $B_i$、$R_i$ 接 $z$。因为 $B_i$ 不碰这两条零边，$B_j,B_k$ 各只在一处被截断。若两个方向位不同，就会接成两左相连和两右相连，与第 3 节冲突。故每行两位相同。同理每列两位相同。六个非对角位置按共行、共列连成六圈，故全相同。

若全为 0，则把左端口和每条零边出口放在一侧，右端口和入口放在另一侧，两组路的每一条边都跨侧。第 4 节已排除二部图。余下全为 1。

**八个代表的读法。** 令 $L_i=i,\ R_i=i+3$。依次把 $e_{01},e_{02},e_{10},e_{12},e_{20},e_{21}$ 的入口、出口编号为 $(6,7),(8,9),\ldots,(16,17)$，以 $A$ 方向为准。每列 $i$ 记两位 $a_ib_i$。若 $a_i=0$，则 $A_i$ 依次经过 $e_{i,i+1},e_{i,i+2}$，若为 1 则顺序颠倒。若 $b_i=0$，则 $B_i$ 依次经过 $e_{i+1,i},e_{i+2,i}$，若为 1 则顺序颠倒。下标模 3。$B$ 在每条零边上从奇编号走向偶编号。

同时对各列重排，奇置换会额外把所有位取反。左右两侧互换单独实现所有位取反，因此可实现任意列重排。交换色 1、2 可同时交换每组中的两位。因此先取三个二位字的无序多重集，再模同时取反及同时交换两位。表中第二列是这两种操作合成后涵盖的不同多重集数。各行互不重叠，总和为 $\binom63=20$，即全部多重集。

| $a_0b_0$　$a_1b_1$　$a_2b_2$ | 个数 | 依次经过的顶点 $P$ | 增广后余图二分标记，按 0 至 17 |
|---|---:|---|---|
| 00　00　00 | 2 | 0 6 7 8 9 2 | 001100101011100011 |
| 00　00　01 | 4 | 1 12 13 2 | 001100101011100011 |
| 00　00　11 | 2 | 1 12 13 2 | 001101110011100001 |
| 00　01　01 | 4 | 1 12 13 2 | 001101110011100010 |
| 00　01　10 | 2 | 0 6 7 1 | 010001101111001010 |
| 00　01　11 | 2 | 0 6 7 1 | 010000101101011110 |
| 01　01　01 | 2 | 0 6 7 8 9 12 13 10 11 4 | 001110011001100101 |
| 01　01　10 | 2 | 0 15 14 17 16 2 | 001100110001110110 |

**逐行验法。** 从六条路取出全部 18 条非零内边。检查 $P$ 简单、首尾为异列端口，路径第 1、3、5 等奇数号边来自这些非零内边，偶数号边为零边。把前者从 18 条中删去，把后者加入。余下 17 条内边两端标记均不同，故所有圈全偶。例如第一行的 $A_0$ 是 $0,6,7,8,9,3$，$B_2$ 是 $2,9,8,13,12,5$。删去 $(0,6),(7,8),(9,2)$，加入 $(6,7),(8,9)$，即可用第一行的串核对。八行都与跨列增广路必留下奇圈矛盾，得 **$n\ge20$**。表由计算辅助寻找，每行只需逐边检查，不需要相信搜索程序的完备性。

## 5　固定色名的内边频率

固定颜色 $c$，记它在端口出现的位置集为 $S$。下列事实说明为什么可以把一条内边 $e$ 的条件频率写成 $p_e(S)$。在任何与 $S$ 相符的带名边界下，均匀选一份延拓，$e$ 是 $c$ 色的概率只取决于 $S$。事实上整个 $c$ 色匹配的分布都相同。

固定 $S$ 后，其余两色的路径可同时或分别翻转。直接按第 2 节判据分情况。

| $S$ | 带名边界数 | 其余两色的路径 |
|---|---:|---|
| 全集 | 1 | 没有活动端口 |
| 空集 | 8 | 每列同色，同列配对 |
| 某一整列的补集 | 2 | 余下两口互配 |
| 一整列 | 4 | 另两列交叉配对，如第 3 节 |
| $\{L_i,R_j\},\, i\ne j$ | 4 | 两个剩余左口互配，两个剩余右口互配 |

最后一行只有两侧均为彩虹的可能，若一左一右配对，翻转会破坏彩虹且仍保留跨列的 $c$，故不行。倒数第二行有两种其余端口全同的带名词和两种交叉词。在交叉词上，剩余两列为 $(a,b)$ 与 $(b,a)$ 时，同列翻一对使左右各自成为两个不同的常色块，同侧翻一对使两侧彩虹相同，均禁止。因此只有交叉配对。

每行从任一带名词翻转所有路径子集，结果数正好就是该行的带名词数。两个给定词之间所需翻动的端口集唯一。对任一延拓翻转这些端口所在的路径，逆操作沿同一组路径，故是保留整个 $c$ 色匹配的双射。全局换名给出不同 $c$ 间对应。各行间由全同到 4+2、4+2 到换位、换位到三循环相连，故 51 个带名词各有同一正数 $N$ 份延拓。全同词只有三种换名，另八词各有六种，不能用按轨道合计的次数相等代替此结论。

简写 $p_{ij}=p_e(\{L_i,R_j\})$。任意非恒等排列 $\sigma$ 可让三种颜色分别占 $\{L_i,R_{\sigma(i)}\}$，故

$$
\sum_i p_{i,\sigma(i)}=1.
$$

任意三阶矩阵的三个偶排列和加起来，与三个奇排列和加起来均为全矩阵元素和。故恒等排列之和也为 1。比较只相差两列互换的排列，得每个二阶子矩阵的两条对角线和相等。因此

$$
p_{ij}=p_{i0}+p_{0j}-p_{00}.
$$

**端口邻边恰好各占一半。** 若 $e$ 接在 $L_i$ 上，第 $i$ 行全零，故其余两行各自为常数。记全体端口为 $T$，第 $j$ 列为 $C_j$。全同与 4+2 的三色概率和分别给出

$$
p_e(T)=0,\quad p_e(\varnothing)=\tfrac12,\qquad
p_{jj}+p_e(T\setminus C_j)+p_e(\varnothing)=1.
$$

于是每个对角元至多一半，三者和为 1，另外两行只能都恒为一半。代回补集公式并用左右对称性，得在任意指定带名词下，端口顶点的每条内边在其余两色中各占 $N/2$ 份。特别地 $N$ 为偶数。

若两个端口顶点有公共邻点，在该邻点的三条边上逐色把概率相加，和均为 1。因此两端口同色时第三边必为该色，异色时第三边各有一半取这两个端口色。这个局部等式仍允许公共邻点存在。


### 5.1　恰有两条同侧内边时的端口位置

设顶点分为正、负两侧，恰有两条内边 $e,f$ 的两个端点各自在同一侧。用 $\delta$ 表示正侧点数减负侧点数。任意带名边界、任意颜色 $c$ 都满足

$$
\delta=\sum_{v\ \text{为 }c\text{ 色端口顶点}}\operatorname{sgn}(v)
 +2\,\#\{\text{正侧内的 }c\text{ 边}\}
 -2\,\#\{\text{负侧内的 }c\text{ 边}\}.
$$

这由每点恰有一条 $c$ 色关联边直接相减得到。以下只列必要条件。

**两边分居两侧。** 设 $e$ 在正侧，$f$ 在负侧。由第 4 节，它们在全同延拓中同属一个 12 圈，特别是都不为 0。在全同边界下对 1 和 2 分别用上式再相加，得 $\delta=0$，两条同侧边必同色。于是 01、02 路中至少有一整组不含这两边。该组每条路的内边数为奇数且每边都跨侧，故每列正负各一。

事实上三列的方向必须相同，即所有 $L$ 在一侧，所有 $R$ 在另一侧。否则每列 $i$ 都有一列 $j$ 与其方向相反。$L_i,R_j$ 与 $L_j,R_i$ 中一对全负，另一对全正。选全负的一对为某色的端口集，带入上式得 $e$ 必取该色，选全正一对则 $e$ 必不取该色。对 $e$ 用第 5 节的加性公式得

$$
p_{ii}+p_{jj}=p_{ij}+p_{ji}=1.
$$

又 $p_e(T)=0$，故与端口邻边的证明相同，每个 $p_{ii}\le1/2$。每列都有这样的伙伴，三个对角元必须全为一半，与和为 1 矛盾。因此方向相同。此时所有目标边界在两侧有相同的各色次数，上式还说明 $e,f$ 在任意延拓下总同色。

**两边同在正侧。** 全同延拓中它们仍均不为 0，故上式给出 $\delta=2$ 且两边颜色一为 1、一为 2。01 路中只有一条可能经过同侧边。其余列各自正负各一。全同边界对 0 的等式又要求六端口正数减负数为 2，故恰有一列双正，其余两列各自跨侧。若两条同侧边都在负侧，交换正负名称即可。本节没有证明这些剩余排布可以实现。

## 6　最小实现的小割

以下假设存在实现，取内部顶点数最少的一个。取任意非空顶点集 $U$，把其中的原端口和从 $U$ 出去的内边都算作该区域的端口，合计为 $d$。必须有

| $d$ | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|
| 顶点数上界 | 0 | 1 | 2 | 5 |

无端口分量可删，单端口区域违反逐色奇偶性。两端口一定同色，三端口一定三色不同，故分别可用独立边和单个三价点。四、五端口的论证如下。

1. 附录 structure.py 分别生成奇偶性允许的 4、10 个正规词，逐一检查 $2^4-1$、$2^{10}-1$ 个非空子集。对满足换色闭合的每个集合 $U'$，核实它等于以下构件中完整状态集包含在 $U'$ 内的各项之并。故每个欲保留的词都可选到一件。
2. 四口用两条独立边，或用一条边连两个三价点。相应条件为指定的两对分别同色，或两对分别异色。五口用独立边加三叉星、三点路径、五圈。三点路径两端各带两个端口，各自必须异色，借助奇偶性这已充分。可把三色记为克莱因四元群的三个非零元，端点两色之和确定内边色。中间点三边和为零且都非零，故互异。五圈逐一尝试五条内边颜色。遍历端口重排去重，四、五口分别有 6、37 个构件关系。
3. 保留全同延拓在区域上的实际状态，使用第 2 节替换原则，即得上表。局部替换可以损失部分状态，整个六端口的状态集保持不变。

因此最小实现没有平行边、三角形或四圈。两点间两条平行边形成至多二口区域，三条平行边组成可删分量。三角形形成三口区域，四圈在已排除重边和三角形后形成四口区域。其实所有端口都属于同一连通分量，因为第 3 节强制各列相连，故最小实现连通。有限搜索不依靠预先指定连通性。

**三边割把原端口分成三对三也不可能。** 这是额外的小规模分类，不用于后面的 28 点枚举。切开后每边是一个六极点，先列各自的三个原端口，再按同一顺序列三个切口。以下在第 2 节的新坐标上计算。

- 取含位置 0 的一方为 $X$，共 $\binom52=10$ 种。保留全同延拓时，三切口配色由奇偶性限制，两侧的共同正规词 $h$ 只有 000000、000011、000101、000110 四种可能。
- 预先列出不相容的词对。左侧取正规词 $x$，右侧切口定为 $x$ 的后三色，右侧原端口遍历 $3^3$ 个带名三元组 $y$。若右侧正规词在 31 词内，但合成的六原端口正规词不在依 $X$ 重排的目标内，就禁止这一词对。这一步穷尽所有相对换名，因为可先全局换名固定左侧。
- 两侧从单元素集合 $\{h\}$ 起步。每次找一个尚未满足的词和色对，把一种配对的所有翻转结果并入该侧，分支取遍，排掉与对侧冲突的分支。若真实解存在，只要当前两集合仍分别包含于真实两侧，就有一个分支保持这种包含关系。若某侧已包含三条独立边将原端口一一接到切口的完整关系，而且该关系含 $h$，则这一侧可用零点替代，违反最小性。这样的接法共六种。
- 每次加入至少一个新词，重复的集合对只查一次。40 种起点共访问 958 个集合对，没有两侧都闭合、彼此相容且均未触发替代的情形。各起点访问数见 structure.log。两侧原来都有端口顶点，故触发任何一侧的替代都是严格缩小。

**对内边割的完整推论。** 最小实现没有桥。割去两条内边形成的两岸中，一岸必为单个端口顶点。若三条内边切出的两岸都含圈，则端口较少的一岸恰为一个五圈，带两个不相邻的端口顶点。

为证这点，取端口较少的一岸，令它有 $r\le3$ 个原端口，内边割大小为 $h\le3$，则 $d=r+h$。唯一可能达到 6 的情形已由上面的三对三分类排除。若该岸含圈，则围长至少为 5，表中只允许五点五圈且 $d=5$。第 4 节已证端口顶点不相邻，五圈最多容纳两个，故 $h=3,r=2$。若该岸为有 $b\ge1$ 个分量的森林，计度得顶点数 $v=r+h-2b$。又 $v\ge r$，所以 $h\ge2$。当 $h=2$ 时只能 $b=1,v=r$，每个点都是端口顶点，只能单点。当 $h=3$ 时 $r\le2$，故森林岸至多三点。

## 7　从全同延拓枚举所有候选

### 7.1　为什么生成器没有漏图

给 $m$ 条零色匹配边编号 $h=0,\ldots,m-1$。每条边在 01 分解中要么属于 $A_i$，要么属于某个 01 交替圈，后一类合记为 3。02 分解同理。用 $4\times4$ 矩阵计数，行是 01 类，列是 02 类。第 3 节要求左上三阶子矩阵的六个非对角位置都至少有 1。先在这六格各放一条，其余 $m-6$ 条用非降序格号 $0,\ldots,15$ 完整枚举。枚举允许任意额外相交、圈和无端口分量。

对前三行及前三列施同一个置换，或交换色 1、2 使矩阵转置，均保留目标。只留字典序最小矩阵。这里的置换是全图统一的。第 2 节目标在所有端口置换下有 60 种形状，稳定子大小为 12。这里仅用已说明的对称性，矩阵转置来自色名互换。

- 先生成 01 分解。每一行的路从 $L_i$ 走向 $R_i$，按行内所有排列列出依次经过的零边。同一个格子的零边在这条路上按编号递增即可，因为此时它们的编号可任意指定。圈组用组内编号的任意置换表示后继，置换的各循环就是各交替圈。固定点对应一条零边和一条与它平行的非零边。
- 六端口顶点编号 0 至 5。按 01 路的走向或每个圈任选的走向，把零边 $h$ 的两个端点编号为 $6+2h,7+2h$。在相邻零边之间补上 1 色边，路两端接端口顶点。这样固定的只是顶点名字。
- 再对 02 分解按列做同样的排列与后继枚举，此时同格内的编号不再限制顺序。遍历 $2^m$ 个方向位串，为每条零边独立选择在第二分解中的走向是否相反。两组连线和零边恰好组成一份具体的全同延拓。反过来任何实现的一份全同延拓都可这样读出。各次计数是构造记录数，可能同构，不能当作非同构图数。

### 7.2　只在最小实现版加入的归约

range.cpp 编译时定义 MINIMAL。首先，交换整个 $L,R$ 保持 $W$，相当于各条端口路同时反向。用三条 $A_i$ 路上依次读到的列号序列与各自倒序比较，在第一条有差异的路上取较小者。倒转后同格编号仍可按新顺序重取，第二分解的排列、方向均完整枚举。

其次，收缩所有零色内边，保留六个端口顶点。剩余 1、2 色边构成的图必须简单。自环会还原为一对平行边。两条平行边还原时，在收缩两端各自至多多用一条零边，故必有长度 2、3 或 4 的圈，均与第 6 节矛盾。程序在每组连线内部先检查一次，再检查两组收缩后的无序点对集合是否相交。反转零边方向不改变这个检查。位编号用 $i<j$ 时的 $j(j-1)/2+i$，28 点时收缩后最多 17 点，160 位足够。

即使未筛掉所有短圈也无妨，所需的是绝不丢失最小实现。18 至 26 点还另跑了不带这两项归约的 all_signs.cpp。

### 7.3　如何否掉每一份构造

1. cross 依第 3 节翻转一条 $0p$ 路后，沿 $q$ 边和新零边交替追踪另外两个左口，检查是否各自走到另一列的右口。对三列和 $p=1,2$ 一共六测。反过来先翻 02 时可把第二组端点编号用作基准，同一方向串是自己的逆。
2. 缓存 Test 只保留所翻路上的连线和另一组在六端口及这条路的零边端点间诱导的配对。路外零边不变，追踪时可沿另一组连线和这些零边一直走到下一保留点。交换被略去的某条零边的两个端点名不影响诱导配对。独立的闭圈没有入口。因此同一缓存键的结果相同，且只依赖这条路上的方向位。range.cpp 的 memo 用方向串与路掩码按位相交得到的较小或相等编号复用结果。每 64 种方向一组，把六测的通过位取交集。$m\ge6$，恰好没有不满的块。
3. further 在当前染色上做第 3 节的两次真实翻转，再检验两组新配对，对 $i,p,j$ 的所有选择执行。此项未做缓存。
4. 对余下每份构造，disprove 和 extra 重新枚举任意正常三边染色，覆盖所有交换类。用全局换名固定 $L_0$ 两条内边的颜色。其余任取一条未染内边，遍历两端均可用的所有颜色。平行边作为不同的边处理。全部内边染好后，每个端口顶点的唯一缺色就是半边色，按第 2 节判据找禁词。只要有一个禁词就可以停止这一构造的回溯。若遍历完仍无禁词，则图有全同延拓，全部状态落在 $W$ 内，由换色闭合即为所求。程序会打印 CANDIDATE 和边表后停止。本次没有触发。

### 7.4　完整范围与对照

下表是最小实现版。列 orders 为两组各自内部筛选后的排列对数，trials 为再过两组间收缩检查后计入全部方向的记录数，cross 为六测全过，checked 为经过 further 后送去逐边回溯的数目，extra 为回溯找到禁词的数目。

| 内部点数 | 矩阵 | orders | trials | cross | checked | extra |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 1 | 32 | 2,048 | 64 | 1 | 1 |
| 20 | 4 | 432 | 38,912 | 368 | 0 | 0 |
| 22 | 21 | 10,848 | 1,392,640 | 11,384 | 24 | 24 |
| 24 | 95 | 240,872 | 50,384,896 | 311,658 | 289 | 289 |
| 26 | 392 | 5,523,840 | 1,933,615,104 | 10,530,608 | 7,403 | 7,403 |
| 28 | 1,445 | 134,190,912 | 82,229,018,624 | 414,109,204 | 287,366 | 287,366 |

不使用最小性归约的 all_signs.cpp 独立运行一次，结果如下。两版共享生成逻辑和检查逻辑。

| 内部点数 | 矩阵 | orders | trials | cross | checked | extra |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 1 | 64 | 4,096 | 128 | 2 | 2 |
| 20 | 4 | 1,120 | 143,360 | 2,656 | 30 | 30 |
| 22 | 21 | 33,952 | 8,691,712 | 118,576 | 1,022 | 1,022 |
| 24 | 95 | 980,184 | 501,854,208 | 5,345,678 | 34,076 | 34,076 |
| 26 | 392 | 29,194,968 | 29,895,647,232 | 271,177,186 | 1,326,622 | 1,326,622 |

额外对照有两层。其一，all_signs.cpp 定义 DIRECT 后逐方向做六测，不用缓存，且跳过 further。到 24 点为止 cross 各行计数相同，全部通过者直接找到禁词。其二，small.py 单独生成 18 点的 $2^6$ 组路径顺序和 $2^6$ 组相对方向，确认每份图都简单。给端口各加一个叶点，用克莱因四元群的异或运算确定第三条边色，不依赖 cross 或 further，在 4,096 份中逐一找到禁词。20 至 28 点没有另一套独立生成器的完整复现。

## 8　边界和复核办法

若存在至多 28 点的实现，就存在至多 28 点的最小实现。第 3、4 节排除 18 点及以下，第 6、7 节排除此后的所有偶数至 28 点。**由此得到条件下界 $n\ge30$。** 若只采用手核部分，可用 $n\ge20$ 和第 4 节对二部图以及删一点或一边即可二部的图的排除。题设不要求二部，至少 30 点的非二部图仍未判定。

目前的具体缺口是跨列增广以后，余图可能存在阻止双色补完的奇圈。要走通第 4 节的路线，只需保证某一次跨列增广留下的圈全偶，或者另找一份产生禁词的匹配。现有论证只能迫使每次这样的增广留下奇圈，不能证明这个要求在所有图上矛盾。额外的零边相交和任意多个交替圈也没有统一的上界。故尚不能给出可用的替代图，不能在所有阶数排掉该状态集，没有改变一般 P0 或离线 LECC 的状态。

以下各小标题给出保存文件名。把对应围栏内容保存为同名文件，在该目录执行下列命令。Python 3.11.1 仅用标准库，勿用关闭断言的优化模式。C++ 用 Clang 23.1.8，使用编译器的位计数内建函数。每个程序是单线程，顺序执行即可。耗时依机器而变，核对日志时忽略 sec 字段。两个整数上界 10、11 都是 $m$，分别对应 26、28 个内部点。

其中 cert18.py 直接读第 4.1 节的表格，请把本 Markdown 文件以原名 P0_PORTS_NINE_RESULT.md 放在脚本同目录或上一级。其余程序不读取任何外部数据。

~~~powershell
python cert18.py
python structure.py
python small.py
clang++ -std=c++17 -Wall -O3 -march=native all_signs.cpp -o all_signs.exe
.\all_signs.exe 10
clang++ -std=c++17 -Wall -O3 -march=native -DDIRECT all_signs.cpp -o direct.exe
.\direct.exe 9
clang++ -std=c++17 -Wall -O3 -march=native -DMINIMAL range.cpp -o minimal.exe
.\minimal.exe 11
~~~

**本机复核记录。** 2026-12-23 从本文提取两份 C++ 源文件、两份 Python 枚举程序和五份日志，逐份同原文件比较，再在临时目录运行全部五项检查。所有非耗时字段一致，包括 28 点的 287,366 份末轮记录。另以 cert18.py 直接读取报告内的八张短证书，核实多重集覆盖和每条余边的标记。重复运行验证了文件可复现性。还需独立检查数学归约以及 20 至 28 点的覆盖性。

## 9　完整源码与原始输出

#### A53/ports9/cert18.py

~~~python
from pathlib import Path
import re
from itertools import combinations_with_replacement,product
report_path=Path(__file__).resolve().with_name('P0_PORTS_NINE_RESULT.md')
if not report_path.is_file():report_path=report_path.parent.parent/report_path.name
report=report_path.read_text(encoding='utf8')
rows=re.findall(r'^\| ([01]{2}　[01]{2}　[01]{2}) \| ([24]) \| ([ 0-9]+) \| ([01]{18}) \|$',report,re.M)
assert len(rows)==8
words=['00','01','10','11']
seen=set()
for s,count,path,marks in rows:
 codes=s.split()
 orbit={tuple(sorted(''.join(str(int(c)^f) for c in u[::k])for u in codes))for f,k in product(range(2),[1,-1])}
 assert not seen&orbit and len(orbit)==int(count)
 seen.update(orbit)
 M=[(6,7),(8,9),(10,11),(12,13),(14,15),(16,17)]
 rowsA=[(0,1),(3,2),(4,5)]
 rowsB=[(2,4),(5,0),(1,3)]
 H=[]
 for i in range(3):
  for b,(a,c) in enumerate([rowsA[i],rowsB[i]]):
   if codes[i][b]=='1':a,c=c,a
   H.extend([(i,M[a][b]),(M[a][1-b],M[c][b]),(M[c][1-b],i+3)])
 def edge(x,y):return tuple(sorted((x,y)))
 R=[edge(x,y)for x,y in H]
 P=list(map(int,path.split()))
 assert len(P)==len(set(P)) and len(P)%2==0 and P[0]<6 and P[-1]<6 and P[0]%3!=P[-1]%3
 for i,(x,y) in enumerate(zip(P,P[1:])):
  if i%2:
   assert edge(x,y) in M
   R.append(edge(x,y))
  else:R.remove(edge(x,y))
 assert len(R)==17 and all(marks[x]!=marks[y]for x,y in R)
 print('OK',s.replace('　',' '),len(R))
assert seen==set(combinations_with_replacement(words,3))
print('8 certificates, 20 multisets, all residual edges checked')
~~~

#### A53/ports9/cert18.log

~~~text
OK 00 00 00 17
OK 00 00 01 17
OK 00 00 11 17
OK 00 01 01 17
OK 00 01 10 17
OK 00 01 11 17
OK 01 01 01 17
OK 01 01 10 17
8 certificates, 20 multisets, all residual edges checked
~~~

#### A53/ports9/structure.py

~~~python
W="000000 001010 001212 001221 010001 010212 010221 011011 012012".split()
from itertools import product,combinations,permutations
def norm(s):
 d={};return ''.join(str(d.setdefault(i,len(d))) for i in s)
def reorder(w,p):return norm(w[i] for i in p)
def words(p):return sorted(reorder(w,p) for w in W)

from functools import lru_cache
W=words((0,4,5,3,2,1))
@lru_cache(None)
def pairs(s):
 if not s: return ((),)
 return tuple(((s[0],s[i]),)+r for i in range(1,len(s))for r in pairs(s[1:i]+s[i+1:]))
@lru_cache(None)
def wordsn(n):
 return [''.join(s)for s in product('012',repeat=n)if all((s.count(x)-n)%2==0 for x in '012')and norm(s)==''.join(s)]
@lru_cache(None)
def req(w):
 reqs=[]
 for a,b in combinations('012',2):
  opts=set()
  for m in pairs(tuple(i for i,t in enumerate(w)if t in (a,b))):
   S2=set()
   for z in product([False,True],repeat=len(m)):
    u=list(w)
    for (i,j),flip in zip(m,z):
     if flip:
      for k in (i,j):u[k]=b if w[k]==a else a
    S2.add(norm(u))
   opts.add(frozenset(S2))
  reqs.append(opts)
 return reqs
def prune(ss):
 while True:
  r={w for w in ss if all(any(t<=ss for t in opts)for opts in req(w))}
  if len(r)==len(ss):return r
  ss=r

D=set(wordsn(6))
wire=[{w for w in D if all(w[i]==w[j]for i,j in F)} for F in pairs(tuple(range(6))) if all(i<3<=j for i,j in F)]
def split(X):
 order=X+tuple(k for k in range(6)if k not in X)
 goal=set(norm(w[i]for i in order)for w in W)
 bad=set()
 for x in D:
  for y in product('012',repeat=3):
   y=''.join(y);b=norm(y+x[3:])
   if b in D and norm(x[:3]+y)not in goal:bad.add((x,b))
 total=[]
 ex=[{x:{y for y in D if (x,y)in B}for x in D} for B in (bad,{(y,x)for x,y in bad})]
 for anchor in ['000000','000011','000101','000110']:
  visited=set()
  def go(A,B):
   if (A,B) in visited:return
   visited.add((A,B))
   if any(anchor in t and (t<=A or t<=B) for t in wire):return
   src=None
   for i,(U,V) in enumerate([(A,B),(B,A)]):
    avail=D-set().union(*(ex[1-i][v]for v in V))
    if not U<=avail:return
    for u in sorted(U):
     for opts in req(u):
      if any(t<=U for t in opts):continue
      nxt={U|t for t in opts if t<=avail}
      if not nxt:return
      if src is None or len(nxt)<len(src[1]):src=i,nxt
   if src is None:
    print('hit',len(A),len(B),sorted(A),sorted(B));return A,B
   i,nxt=src
   for P in sorted(nxt,key=lambda t:(len(t),sorted(t))):
    z=go(A,P)if i else go(P,B)
    if z:return z
  S=frozenset([anchor])
  assert go(S,S) is None
  total.append(len(visited))
 print('cut',X,len(bad),total)
 return sum(total)


def basic():
 assert W=="000000 001001 010010 011011 012021 012102 012120 012201 012210".split()
 assert len(D)==31 and set(W)<=D and len(wire)==6
 assert len({tuple(words(p))for p in permutations(range(6))})==60
 for i in range(1,1<<9):
  H={w for j,w in enumerate(W)if i>>j&1}
  assert (prune(H)==H)==(len(H)==9)
 for w in W:
  for opts in req(w):assert sum(t<=set(W)for t in opts)==1
 print("words",len(D),"orbit",60,"subsets",511)
 # A state in the core of a 4/5-port set is always in one
 # of the following exact, realizable subrelations.
 for n in (4,5):
  Z=wordsn(n);pool=set()
  def put(f):
   pool.add(frozenset(w for w in Z if f(w)))
  for p in permutations(range(n)):
   i,j,k,l=p[:4]
   if n==4:
    put(lambda w:w[i]==w[j] and w[k]==w[l])
    put(lambda w:w[i]!=w[j] and w[k]!=w[l])
   else:
    h=p[4]
    put(lambda w:w[i]==w[j]and len({w[k],w[l],w[h]})==3)
    put(lambda w:w[i]!=w[j]and w[k]!=w[l])
    put(lambda w:any(all(len({w[p[t]],b[t-1],b[t]})==3 for t in range(5))
                     for b in product('012',repeat=5)))
  for j in range(1,1<<len(Z)):
   U={w for i,w in enumerate(Z)if j>>i&1}
   if prune(U)==U:assert U==set().union(*(t for t in pool if t<=U))
  print("small",n,len(Z),len(pool))
basic()
print("cases",40,"nodes",sum(split(X)for X in combinations(range(6),3)if X[0]==0))
~~~

#### A53/ports9/small.py

~~~python
W="000000 001010 001212 001221 010001 010212 010221 011011 012012".split()
from itertools import product,permutations,combinations
def norm(s):
 d={};return ''.join(str(d.setdefault(i,len(d))) for i in s)
def reorder(w,p):return norm(w[i] for i in p)
def words(p):return sorted(reorder(w,p) for w in W)

W=words((0,4,5,3,2,1))
idx=[(i,j)for i in range(3)for j in range(3)if i!=j]
def chain(pts):
 return [tuple(sorted(line))for line in zip(pts[::2],pts[1::2])]
def make(m):
 E=[(6+2*i,7+2*i)for i in range(6)]
 for t in range(6):
  i=t%3
  order=[h for h,e in enumerate(idx)if e[t//3]==i]
  if m>>t&1: order.reverse()
  pts=[i]
  for h in order:
   v=6+2*h
   pts+=([v+1,v]if t>=3 and m>>(6+h)&1 else [v,v+1])
  pts.append(i+3)
  E+=chain(pts)
 return E
def extra(E):
 # Give all six terminals individual leaf neighbours.
 adj=[[] for _ in range(24)]
 for u,v in E+[(i,18+i) for i in range(6)]:
  adj[u].append(v);adj[v].append(u)
 assert all(len(a)==len(set(a))==3 for a in adj[:18])
 # Colors 1,2,3 in the Klein group. A third incidence is forced by XOR.
 color={}
 def go(left):
  if not left:
   return norm(color[i,18+i] for i in range(6))not in W
  u=max(left,key=lambda v:sum((v,j)in color for j in adj[v]))
  have=[color[u,v]for v in adj[u]if (u,v)in color]
  if len(have)!=len(set(have)):return False
  if len(have)==3:return go(left-{u})
  v=next(v for v in adj[u]if (u,v)not in color)
  for c in ([have[0]^have[1]] if len(have)==2 else sorted({1,2,3}-set(have))):
   color[u,v]=color[v,u]=c
   if go(left):return True
   del color[u,v],color[v,u]
  return False
 return go(set(range(18)))
for m in range(4096):
 assert extra(make(m)),m
print("18: 4096/4096 have an extra word")
~~~

#### A53/ports9/all_signs.cpp

~~~cpp
// C++17. Exact six-pole search via a fixed all-zero extension.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <map>
using namespace std;
constexpr int K=10,N=6+2*K;
using Links=array<int,N>;
struct Family { Links next; array<int,3> mask; };
int a[K], b[K], m, n;
long long patterns, orders, trials, passes, checked, rejected;
const int core[6]={1,2,4,6,8,9};
void link(Links& g,int u,int v) {g[u]=v;g[v]=u;}
int base(int i) {return 6+2*i;}
// Paths from L to R. Group 3 is a disjoint union of alternating cycles,
// with its permutation describing successors, including fixed points.
void generate(int t,int x[],bool first,Family f,vector<Family>& F) {
    if(t==4){F.push_back(f);return;}
    vector<int> z;
    for(int i=0;i<m;i++) if(x[i]==t) z.push_back(i);
    auto order=z;
    do {
        if(t<3) {
            if(first) {
                // Identical (row,column) labels can be named by order in A.
                int last[4]={-1,-1,-1,-1};bool ok=true;
                for(int i:order){int& u=last[b[i]];if(u>i)ok=false;u=i;}
                if(!ok)continue;
            }
            int v=t; f.mask[t]=0;
            for(int i:order){link(f.next,v,base(i)); v=base(i)+1;f.mask[t]|=1<<i;}
            link(f.next,v,t+3);
        } else {
            for(int j=0;j<(int)z.size();j++)
                link(f.next,base(z[j])+1,base(order[j]));
        }
        generate(t+1,x,first,f,F);
    }while(next_permutation(order.begin(),order.end()));
}
inline int flip(int v,int s){return v<6?v:v^((s>>((v-6)/2))&1);}
// Flip one zero/one path i. Follow color two, then the NEW zero.
// The two remaining L's must reach the opposite R's. The s bits
// exchange the endpoint names of matching edges in the second family.
bool cross(const Family& A,const Family& B,int i,int s) {
    for(int h=1;h<=2;h++) {
        int v=(i+h)%3;
        for(;;) {
            v=flip(B.next[flip(v,s)],s);
            if(v<6 && v%3!=i)break;
            if(v<6 || ((A.mask[i]>>((v-6)/2))&1))v=A.next[v];
            else v^=1;
        }
        if(v!=(i+3-h)%3+3)return false;
    }
    return true;
}
// A missing half-edge is represented by -1 at its terminal.
// Each traversal swaps one whole path in the current coloring.
struct State {
    Links g[3];
    int walk(int u,int p,int q,bool change){
        int last=-1;
        while(true){
            int v=g[p][u];
            if(change){g[q][u]=v;g[p][u]=last;}
            if(v==-1)return u;
            last=u;u=v;swap(p,q);
        }
    }
};
bool further(const Family& A,const Family& B,int s) {
    State f{};
    for(int v=0;v<n;v++) {
        f.g[0][v]=(v<6?-1:v^1);
        f.g[1][v]=A.next[v];f.g[2][v]=flip(B.next[flip(v,s)],s);
    }
    for(int i=0;i<3;i++)for(int p=1;p<=2;p++) {
        int q=3-p;
        State g=f;
        if(g.walk(i,p,0,true)!=i+3)abort();
        for(int r=1;r<=2;r++) {
            int j=(i+r)%3,k=3-i-j;
            State h=g;
            if(h.walk(j,q,0,true)!=k+3)return false;
            // Current left i,j,k have p,q,0; right i,j,k have p,0,q.
            if(h.walk(i,0,p,false)!=k || h.walk(i,q,p,false)!=j)return false;
        }
    }
    return true;
}
struct Edge{int x,y;};
Edge E[N*2];int used[N],l;
bool good(){
    int x[3],y[3];
    for(int i=0;i<3;i++) {x[i]=7^used[i];y[i]=7^used[i+3];}
    if(x[0]==x[1]||x[1]==x[2]||x[2]==x[0])
        return equal(x,x+3,y);
    return (y[0]|y[1]|y[2])==7&&!equal(x,x+3,y);
}
// True as soon as any extra word extends.
bool extra(int k){
    if(k==l) return !good();
    int p=-1,d=0,best=4;
    for(int j=k;j<l;j++){
        int mask=7&~(used[E[j].x]|used[E[j].y]);
        if(!mask)return false;
        int v=__builtin_popcount((unsigned)mask);
        if(v<best){best=v;p=j;d=mask;if(v==1)break;}
    }
    swap(E[p],E[k]); auto [u,v]=E[k];bool r=false;
    for(;d && !r;d&=d-1){
        int c=d&-d;used[u]|=c;used[v]|=c;
        r=extra(k+1);
        used[u]^=c;used[v]^=c;
    }
    swap(E[p],E[k]);return r;
}
bool disprove(const Family& A,const Family& B,int s){
    l=0;
    for(int i=0;i<m;i++)E[l++]={base(i),base(i)+1};
    for(int v=0;v<n;v++){
        int u=A.next[v],w=flip(B.next[flip(v,s)],s);
        if(v<u)E[l++]={v,u};
        if(v<w)E[l++]={v,w};
    }
    assert(2*l==3*n-6);
    // Color permutations fix the first two edges at terminal L0.
    assert(E[m].x==0 && E[m+1].x==0);
    swap(E[0],E[m]);swap(E[1],E[m+1]);
    used[0]=3;used[E[0].y]|=1;used[E[1].y]|=2;
    bool r=extra(2);
    used[0]=used[E[0].y]=used[E[1].y]=0;
    return r;
}
// For a fixed row, cross only sees opposite paths between visits to
// that row (contract the intervening zero links). Cache the sign masks.
struct Test{
    int i; bool transposed; int ny;
    vector<int> r1,r2;
    vector<uint64_t> table;
    Test(int row,bool tr,vector<Family>& X,vector<Family>& Y,const vector<int>& signs):i(row),transposed(tr){
        int d=X.front().mask[i];
        vector<int> rep[2];
        for(int side:{0,1}){
            map<Links,int> ranks;
            auto& F=side?Y:X;
            for(int j=0;j<(int)F.size();j++){
                Links key{};
                for(int v=0;v<n;v++){
                    if(v<6?(side==0 && v%3!=i):!(d&(1<<((v-6)/2))))continue;
                    int u=F[j].next[v];
                    if(side)while(u>=6 && !(d&(1<<((u-6)/2))))u=F[j].next[u^1];
                    key[v]=u;
                }
                auto q=ranks.emplace(key,(int)ranks.size());
                if(q.second)rep[side].push_back(j);
                (side?r2:r1).push_back(q.first->second);
            }
        }
        ny=(int)rep[1].size(); int stride=(signs.size()+63)/64;
        for(int& j:r1)j*=ny*stride;
        for(int& j:r2)j*=stride;
        for(int x:rep[0])for(int y:rep[1]){
            size_t start=table.size(); table.resize(start+stride,0);
            for(int j=0;j<(int)signs.size();j++)
                if(cross(X[x],Y[y],i,signs[j]))table[start+j/64]|=uint64_t(1)<<(j%64);
        }
    }
    const uint64_t* get(int x,int y)const{
        if(transposed)swap(x,y);
        return table.data()+r1[x]+r2[y];
    }
};
void inspect(){
    // Simultaneous S3 on L_i,R_i, and color interchange 1 <-> 2.
    int w[16]={};
    for(int i=0;i<m;i++)w[4*a[i]+b[i]]++;
    int p[]={0,1,2,3};
    do{
        int u[16]={},v[16]={};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            u[4*i+j]=w[4*p[i]+p[j]];
            v[4*i+j]=w[4*p[j]+p[i]];
        }
        if(lexicographical_compare(u,u+16,w,w+16)||lexicographical_compare(v,v+16,w,w+16))return;
    }while(next_permutation(p,p+3));
    patterns++;
    vector<Family> X,Y;
    generate(0,a,true,Family{},X);generate(0,b,false,Family{},Y);
    vector<int> signs;
    for(int s=0;s<(1<<m);s++)signs.push_back(s);
    orders+=(long long)X.size()*Y.size();
    trials+=(long long)X.size()*Y.size()*signs.size();
#ifdef DIRECT
    for(const auto& A:X)for(const auto& B:Y)for(int s:signs){
        bool ok=true;
        for(int i=0;i<3;i++){
            if(!cross(A,B,i,s)||!cross(B,A,i,s)){ok=false;break;}
        }
        if(!ok)continue;
        passes++;checked++;
        if(disprove(A,B,s)){rejected++;continue;}
        printf("CANDIDATE n=%d sign=%d\n",n,s);
        for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
        exit(0);
    }
#else
    vector<Test> tests;
    for(int i=0;i<3;i++){
        tests.emplace_back(i,false,X,Y,signs);
        tests.emplace_back(i,true,Y,X,signs);
    }
    for(int x=0;x<(int)X.size();x++) for(int y=0;y<(int)Y.size();y++){
        int nt=(int)tests.size();const uint64_t* q[6];
        for(int i=0;i<nt;i++)q[i]=tests[i].get(x,y);
        auto& A=X[x]; auto& B=Y[y];
        for(int j=0;j<(int)signs.size();j+=64){
            uint64_t z=~uint64_t(0);
            for(int i=0;i<nt;i++)z&=q[i][j/64];
            for(;z;z&=z-1){
                int s=signs[j+__builtin_ctzll(z)];
                passes++;
                if(!further(A,B,s))continue;
                checked++;
                if(disprove(A,B,s)){rejected++;continue;}
                printf("CANDIDATE n=%d sign=%d\n",n,s);
                for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
                exit(0);
            }
        }
    }
#endif
}
void rec(int i,int low) {
    if(i==m){inspect();return;}
    for(int z=low;z<16;z++){
        a[i]=z/4;b[i]=z%4; rec(i+1,z);
    }
}
int main(int argc,char** argv){
    int limit=argc==2?atoi(argv[1]):10;
    if(limit>K||limit<6)return 1;
    for(int i=0;i<6;i++){a[i]=core[i]/4;b[i]=core[i]%4;}
    for(m=6;m<=limit;m++){
        patterns=orders=trials=passes=checked=rejected=0;n=6+2*m;
        auto t=clock();rec(6,0);
        printf("n=%d matrices=%lld orders=%lld trials=%lld cross=%lld checked=%lld extra=%lld sec=%.3f\n",
                n,patterns,orders,trials,passes,checked,rejected,double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
    }
}
~~~

#### A53/ports9/range.cpp

~~~cpp
// C++17. Exact six-pole search via a fixed all-zero extension.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <map>
#include <bitset>
using namespace std;
constexpr int K=11,N=6+2*K;
using Links=array<int,N>;
struct Family {
    Links next; array<int,3> mask;
#ifdef MINIMAL
    bitset<160> adjacency;
#endif
};
int a[K], b[K], m, n;
long long patterns, orders, trials, passes, checked, rejected;
const int core[6]={1,2,4,6,8,9};
void link(Links& g,int u,int v) {g[u]=v;g[v]=u;}
int base(int i) {return 6+2*i;}
// Paths from L to R. Group 3 is a disjoint union of alternating cycles,
// with its permutation describing successors, including fixed points.
void generate(int t,int x[],bool first,Family f,vector<Family>& F) {
    if(t==4){
#ifdef MINIMAL
        // Reverse all six paths together by swapping L and R.
        if(first)for(int i=0;i<3;i++){
            vector<int> col;
            for(int v=f.next[i];v>=6;v=f.next[v^1])col.push_back(b[(v-6)/2]);
            vector<int> rev(col.rbegin(),col.rend());
            if(col>rev)return;
            if(col<rev)break;
        }
        // Contract each internal zero edge, keeping terminals distinct.
        auto id=[](int v){return v<6?v:6+(v-6)/2;};
        for(int v=0;v<n;v++)if(v<f.next[v]){
            int i=id(v),j=id(f.next[v]);
            if(i==j)return;
            int h=j*(j-1)/2+i;
            if(f.adjacency[h])return;
            f.adjacency.set(h);
        }
#endif
        F.push_back(f);return;
    }
    vector<int> z;
    for(int i=0;i<m;i++) if(x[i]==t) z.push_back(i);
    auto order=z;
    do {
        if(t<3) {
            if(first) {
                // Identical (row,column) labels can be named by order in A.
                int last[4]={-1,-1,-1,-1};bool ok=true;
                for(int i:order){int& u=last[b[i]];if(u>i)ok=false;u=i;}
                if(!ok)continue;
            }
            int v=t; f.mask[t]=0;
            for(int i:order){link(f.next,v,base(i)); v=base(i)+1;f.mask[t]|=1<<i;}
            link(f.next,v,t+3);
        } else {
            for(int j=0;j<(int)z.size();j++)
                link(f.next,base(z[j])+1,base(order[j]));
        }
        generate(t+1,x,first,f,F);
    }while(next_permutation(order.begin(),order.end()));
}
inline int flip(int v,int s){return v<6?v:v^((s>>((v-6)/2))&1);}
// Flip one zero/one path i. Follow color two, then the NEW zero.
// The two remaining L's must reach the opposite R's. The s bits
// exchange the endpoint names of matching edges in the second family.
bool cross(const Family& A,const Family& B,int i,int s) {
    for(int h=1;h<=2;h++) {
        int v=(i+h)%3;
        for(;;) {
            v=flip(B.next[flip(v,s)],s);
            if(v<6 && v%3!=i)break;
            if(v<6 || ((A.mask[i]>>((v-6)/2))&1))v=A.next[v];
            else v^=1;
        }
        if(v!=(i+3-h)%3+3)return false;
    }
    return true;
}
// A missing half-edge is represented by -1 at its terminal.
// Each traversal swaps one whole path in the current coloring.
struct State {
    Links g[3];
    int walk(int u,int p,int q,bool change){
        int last=-1;
        while(true){
            int v=g[p][u];
            if(change){g[q][u]=v;g[p][u]=last;}
            if(v==-1)return u;
            last=u;u=v;swap(p,q);
        }
    }
};
bool further(const Family& A,const Family& B,int s) {
    State f{};
    for(int v=0;v<n;v++) {
        f.g[0][v]=(v<6?-1:v^1);
        f.g[1][v]=A.next[v];f.g[2][v]=flip(B.next[flip(v,s)],s);
    }
    for(int i=0;i<3;i++)for(int p=1;p<=2;p++) {
        int q=3-p;
        State g=f;
        if(g.walk(i,p,0,true)!=i+3)abort();
        for(int r=1;r<=2;r++) {
            int j=(i+r)%3,k=3-i-j;
            State h=g;
            if(h.walk(j,q,0,true)!=k+3)return false;
            // Current left i,j,k have p,q,0; right i,j,k have p,0,q.
            if(h.walk(i,0,p,false)!=k || h.walk(i,q,p,false)!=j)return false;
        }
    }
    return true;
}
struct Edge{int x,y;};
Edge E[N*2];int used[N],l;
bool good(){
    int x[3],y[3];
    for(int i=0;i<3;i++) {x[i]=7^used[i];y[i]=7^used[i+3];}
    if(x[0]==x[1]||x[1]==x[2]||x[2]==x[0])
        return equal(x,x+3,y);
    return (y[0]|y[1]|y[2])==7&&!equal(x,x+3,y);
}
// True as soon as any extra word extends.
bool extra(int k){
    if(k==l) return !good();
    int p=-1,d=0,best=4;
    for(int j=k;j<l;j++){
        int mask=7&~(used[E[j].x]|used[E[j].y]);
        if(!mask)return false;
        int v=__builtin_popcount((unsigned)mask);
        if(v<best){best=v;p=j;d=mask;if(v==1)break;}
    }
    swap(E[p],E[k]); auto [u,v]=E[k];bool r=false;
    for(;d && !r;d&=d-1){
        int c=d&-d;used[u]|=c;used[v]|=c;
        r=extra(k+1);
        used[u]^=c;used[v]^=c;
    }
    swap(E[p],E[k]);return r;
}
bool disprove(const Family& A,const Family& B,int s){
    l=0;
    for(int i=0;i<m;i++)E[l++]={base(i),base(i)+1};
    for(int v=0;v<n;v++){
        int u=A.next[v],w=flip(B.next[flip(v,s)],s);
        if(v<u)E[l++]={v,u};
        if(v<w)E[l++]={v,w};
    }
    assert(2*l==3*n-6);
    // Color permutations fix the first two edges at terminal L0.
    assert(E[m].x==0 && E[m+1].x==0);
    swap(E[0],E[m]);swap(E[1],E[m+1]);
    used[0]=3;used[E[0].y]|=1;used[E[1].y]|=2;
    bool r=extra(2);
    used[0]=used[E[0].y]=used[E[1].y]=0;
    return r;
}
// For a fixed row, cross only sees opposite paths between visits to
// that row (contract the intervening zero links). Cache the sign masks.
struct Test{
    int i; bool transposed; int ny;
    vector<int> r1,r2;
    vector<uint64_t> table;
    Test(int row,bool tr,vector<Family>& X,vector<Family>& Y,const vector<int>& signs):i(row),transposed(tr){
        int d=X.front().mask[i];
        vector<int> rep[2];
        for(int side:{0,1}){
            map<Links,int> ranks;
            auto& F=side?Y:X;
            for(int j=0;j<(int)F.size();j++){
                Links key{};
                for(int v=0;v<n;v++){
                    if(v<6?(side==0 && v%3!=i):!(d&(1<<((v-6)/2))))continue;
                    int u=F[j].next[v];
                    if(side)while(u>=6 && !(d&(1<<((u-6)/2))))u=F[j].next[u^1];
                    key[v]=u;
                }
                auto q=ranks.emplace(key,(int)ranks.size());
                if(q.second)rep[side].push_back(j);
                (side?r2:r1).push_back(q.first->second);
            }
        }
        ny=(int)rep[1].size(); int stride=(signs.size()+63)/64;
        for(int& j:r1)j*=ny*stride;
        for(int& j:r2)j*=stride;
        unsigned char memo[1<<K];
        for(int x:rep[0])for(int y:rep[1]){
            size_t start=table.size(); table.resize(start+stride,0);
            for(int j=0;j<(int)signs.size();j++){
                assert(j==signs[j]);
                int r=j&d;
                if(r==j)memo[r]=cross(X[x],Y[y],i,r);
                if(memo[r])table[start+j/64]|=uint64_t(1)<<(j%64);
            }
        }
    }
    const uint64_t* get(int x,int y)const{
        if(transposed)swap(x,y);
        return table.data()+r1[x]+r2[y];
    }
};
void inspect(){
    // Simultaneous S3 on L_i,R_i, and color interchange 1 <-> 2.
    int w[16]={};
    for(int i=0;i<m;i++)w[4*a[i]+b[i]]++;
    int p[]={0,1,2,3};
    do{
        int u[16]={},v[16]={};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            u[4*i+j]=w[4*p[i]+p[j]];
            v[4*i+j]=w[4*p[j]+p[i]];
        }
        if(lexicographical_compare(u,u+16,w,w+16)||lexicographical_compare(v,v+16,w,w+16))return;
    }while(next_permutation(p,p+3));
    patterns++;
    vector<Family> X,Y;
    generate(0,a,true,Family{},X);generate(0,b,false,Family{},Y);
    if(X.empty()||Y.empty())return;
    vector<int> signs;
    for(int s=0;s<(1<<m);s++)signs.push_back(s);
    orders+=(long long)X.size()*Y.size();
#ifdef DIRECT
    trials+=(long long)X.size()*Y.size()*signs.size();
    for(const auto& A:X)for(const auto& B:Y)for(int s:signs){
        bool ok=true;
        for(int i=0;i<3;i++){
            if(!cross(A,B,i,s)||!cross(B,A,i,s)){ok=false;break;}
        }
        if(!ok)continue;
        passes++;checked++;
        if(disprove(A,B,s)){rejected++;continue;}
        printf("CANDIDATE n=%d sign=%d\n",n,s);
        for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
        exit(0);
    }
#else
    vector<Test> tests;
    for(int i=0;i<3;i++){
        tests.emplace_back(i,false,X,Y,signs);
        tests.emplace_back(i,true,Y,X,signs);
    }
    for(int x=0;x<(int)X.size();x++) for(int y=0;y<(int)Y.size();y++){
#ifdef MINIMAL
        if((X[x].adjacency&Y[y].adjacency).any())continue;
#endif
        trials+=signs.size();
        int nt=(int)tests.size();const uint64_t* q[6];
        for(int i=0;i<nt;i++)q[i]=tests[i].get(x,y);
        auto& A=X[x]; auto& B=Y[y];
        for(int j=0;j<(int)signs.size();j+=64){
            uint64_t z=~uint64_t(0);
            for(int i=0;i<nt;i++)z&=q[i][j/64];
            for(;z;z&=z-1){
                int s=signs[j+__builtin_ctzll(z)];
                passes++;
                if(!further(A,B,s))continue;
                checked++;
                if(disprove(A,B,s)){rejected++;continue;}
                printf("CANDIDATE n=%d sign=%d\n",n,s);
                for(int i=0;i<l;i++)printf("%d %d\n",E[i].x,E[i].y);
                exit(0);
            }
        }
    }
#endif
}
void rec(int i,int low) {
    if(i==m){inspect();return;}
    for(int z=low;z<16;z++){
        a[i]=z/4;b[i]=z%4; rec(i+1,z);
    }
}
int main(int argc,char** argv){
    int limit=argc>=2?atoi(argv[1]):10;
    int start=argc>=3?atoi(argv[2]):6;
    if(limit>K||limit<start||start<6)return 1;
    for(int i=0;i<6;i++){a[i]=core[i]/4;b[i]=core[i]%4;}
    for(m=start;m<=limit;m++){
        patterns=orders=trials=passes=checked=rejected=0;n=6+2*m;
        auto t=clock();rec(6,0);
        printf("n=%d matrices=%lld orders=%lld trials=%lld cross=%lld checked=%lld extra=%lld sec=%.3f\n",
                n,patterns,orders,trials,passes,checked,rejected,double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
    }
}
~~~

#### A53/ports9/structure.log

~~~text
words 31 orbit 60 subsets 511
small 4 4 6
small 5 10 37
cut (0, 1, 2) 147 [55, 1, 1, 1]
cut (0, 1, 3) 145 [94, 13, 13, 13]
cut (0, 1, 4) 145 [94, 13, 13, 13]
cut (0, 1, 5) 145 [31, 1, 1, 1]
cut (0, 2, 3) 145 [94, 13, 13, 13]
cut (0, 2, 4) 145 [31, 1, 1, 1]
cut (0, 2, 5) 145 [94, 13, 13, 13]
cut (0, 3, 4) 145 [94, 13, 13, 13]
cut (0, 3, 5) 145 [94, 13, 13, 13]
cut (0, 4, 5) 145 [31, 1, 1, 1]
cases 40 nodes 958
~~~

#### A53/ports9/small.log

~~~text
18: 4096/4096 have an extra word
~~~

#### A53/ports9/all_signs.log

~~~text
n=18 matrices=1 orders=64 trials=4096 cross=128 checked=2 extra=2 sec=0.000
n=20 matrices=4 orders=1120 trials=143360 cross=2656 checked=30 extra=30 sec=0.001
n=22 matrices=21 orders=33952 trials=8691712 cross=118576 checked=1022 extra=1022 sec=0.038
n=24 matrices=95 orders=980184 trials=501854208 cross=5345678 checked=34076 extra=34076 sec=1.746
n=26 matrices=392 orders=29194968 trials=29895647232 cross=271177186 checked=1326622 extra=1326622 sec=47.899
~~~

#### A53/ports9/direct.log

~~~text
n=18 matrices=1 orders=64 trials=4096 cross=128 checked=128 extra=128 sec=0.000
n=20 matrices=4 orders=1120 trials=143360 cross=2656 checked=2656 extra=2656 sec=0.019
n=22 matrices=21 orders=33952 trials=8691712 cross=118576 checked=118576 extra=118576 sec=1.150
n=24 matrices=95 orders=980184 trials=501854208 cross=5345678 checked=5345678 extra=5345678 sec=41.551
~~~

#### A53/ports9/minimal.log

~~~text
n=18 matrices=1 orders=32 trials=2048 cross=64 checked=1 extra=1 sec=0.000
n=20 matrices=4 orders=432 trials=38912 cross=368 checked=0 extra=0 sec=0.000
n=22 matrices=21 orders=10848 trials=1392640 cross=11384 checked=24 extra=24 sec=0.006
n=24 matrices=95 orders=240872 trials=50384896 cross=311658 checked=289 extra=289 sec=0.103
n=26 matrices=392 orders=5523840 trials=1933615104 cross=10530608 checked=7403 extra=7403 sec=3.130
n=28 matrices=1445 orders=134190912 trials=82229018624 cross=414109204 checked=287366 extra=287366 sec=72.757
~~~
