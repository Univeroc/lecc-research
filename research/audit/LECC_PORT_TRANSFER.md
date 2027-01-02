# 一般静态列表边染色的割边延拓与严格缩图

2026-12-31 · 并行分工 LECC_PORT_TRANSFER。问题与缩星线索由主对话交付。本文为 AI 推导与自查，未独立复核。目标是项目 GeneralListEdgeColoringSpec.lean 的 TargetWithWitness。下述结果没有证明一般猜想。

在线检查　全部表先固定，允许看完整表后改造小图并选择延拓。  
核定向检查　普通分解只给行号和缺度。没有假定任意线图存在核完美定向。  
DP 检查　每条实边在两端使用同一个真色，跨口的比较与同表块的计数均依赖这一点。

**结果速查**

| 问题 | 结论 |
|---|---|
| 任意 $k$ 的严格少边 | [§3](#mixed) 与 [§4](#column) 可缩去 $K_{k-1,k}$ 中的一整行或一整列逐边异表的情形，其余各行分别同表。另有 [§5](#square) 的异表方块，须再最大化平行边对数 |
| 单星规则会在哪里失败 | [§6](#three) 对每个 $k\ge3$ 给出两岸都失败的简单二部图，允许星上任意改表、逐口保留旧色并任意补其余位置 |
| 两岸普通行怎样同时利用 | [§8.2](#antidiag) 同一普通异行割上，若有两段分别允许全部异色对且各含内边，可同时改段，保留原口表并严格下降 |
| 一般两端口替换 | [§9](#onebundle) 的一束改表允许单端重挑。两束以单边串联、两端各一条外接边的 $k-1$ 重平行束可压成一束，不要求原边同表。式 (11) 计两次共同必占色 |
| 多行与分散外端 | [§10](#many) 精确实现多项同时避色，[§11](#spread) 保留多口间的实际配对。均有适用条件 |
| 未闭合与 Lean 验证 | [§12](#status) 分开列明手证和内核核验范围，§13 内嵌独立编译所需的全部项目代码 |

## 1　权限与原条件

取有限无自环多重图，平行边分开计。固定普通正常 $k$ 边染色，边表至少 $k$ 项，可先截成 $k$ 项。若存在反例，可按 $k$、边数 $M$ 依次极小化。于是每个严格少于 $M$ 条边、有普通 $k$ 边染色的图，任意全长表都有解。同边数改表、在同一份解中实现多次独立的小图调用，均无此保证。

边界为 $k$ 条实边 $i\in I$，原表 $P_i$，在普通见证中行号互异。若一岸所有点满度且点数为奇数，每行在割上出现奇数次，所以这个行号条件自动成立。称这种满度奇岸的 $k$ 边割为紧奇割。这里不要求所有未纳入给定分解的完美匹配也恰穿割一次。

一岸 $A$ 的字集 $R_A$ 包含且仅包含在该岸可同时实现的边界字 $x\in\prod_iP_i$。包括同一内端不同口的冲突。只要两岸字集相交，内解可独立选择再粘合。给子表 $S_i\subseteq P_i$，记

$$
d_S(x)=\bigl|\{x_i:i\in I,\ x_i\in S_i\}\bigr|.
$$

原充分条件是某岸有内边，且存在 $1\le r\le k$ 及每口 $r$ 项的 $S_i$，使 $d_S(x)\ge r$ 的全部字都在该岸字集。删此岸内边，合为一颗星，口表改成 $S_i$ 加共有的 $k-r$ 个新色。严格少边，普通行保留。小图解在新星上至多用 $k-r$ 个新色。保持所有真色位置，将其余口逐个在外端按原表重选，每次至多避开 $k-1$ 色。所得字在两岸都能实现。主对话的 LECC_STAR_PORTS.lean 已处理这部分。

<a id="failure"></a>
## 2　每个 $k\ge4$ 都能使两岸同时不满足原条件

**命题。** 有连通、简单、二部、$k$ 正则的图，一条紧奇割的两岸各有 $k$ 个互异口点，所有口表都是 $P=\{1,\ldots,k\}$。每岸对任意 $r$ 和任意 $S$ 都有一个 $d_S(x)\ge r$ 的不可延拓字。全图却有完整列表解。因而不能单从图形、口点互异、普通行及全长表推出两岸中至少一岸通过原条件。

**构件。** 采用 LECC_RETHINK_GENERAL.md §5.3 式 (5) 的关系，并在这里给出简单图实现。$B(W)$ 表示 $K_{k,k}$ 去一条边，内部均给 $k$ 元表 $W$，两个缺度端各接一条端边。设端色为 $x,y$。能填内部当且仅当

$$
|\{x,y\}\cap W|\le1.
$$

每个缺度点的内部用色在 $W$ 中缺一个颜色，每个颜色在二部两边的使用数相等，故两处缺色相同。反向，选缺色覆盖出现在 $W$ 中的端色，按循环拉丁方染完原 $K_{k,k}$，使去掉的边恰为缺色即可。

给 $a\ne b\in P$，令 $Q=P\cup\{z\}$，$z\notin P$。从口向内依次是表 $P$ 的口边、$B(P)$、表 $Q\setminus\{a\}$ 的中间边、$B(Q\setminus\{b\})$、表 $P$ 的星臂。相邻两块共用中间边。给口色 $x$，可取的星臂色恰为

$$
F_{a,b}(x)=
\begin{cases}
\{b\} & x=a,\\
P & x=b,\\
\{x,b\} & x\notin\{a,b\}.
\end{cases} \tag{1}
$$

第一块使中间边只能取 $x$ 或 $z$，还须在中间表里。若取 $z$ 则星臂只能取 $b$，若取 $b$ 则星臂自由，其余情形由第二块直接读出。

**一岸。** $k$ 条这样的臂共用一个星心，各块顶点互异。前四臂的 $(a_i,b_i)$ 依次为

$$
(3,1),\quad(4,1),\quad(3,2),\quad(4,2).
$$

多出的臂任取上述类型。岸内有 $1+4k^2$ 个点。每臂普通行可从口贯穿到星心，只需每块把缺边置于该行。取相同的两岸，逐号共用口边，使两星心处于相反的二部类。全图简单二部，所有点满度。按前述普通行填法有普通 $k$ 行。另一方面，每臂令 $x_i=b_i$ 可使两侧星臂自由，各星取一排列即可，所以全图列表可染。

**失败证明。** 取任意给定的 $r,S$。在尚未指定的互异位置补足 $r$ 个不同的命中色时，已有命中色少于 $r$，下一张子表恰含 $r$ 色，所以总能继续。

1. 若 $r\le k-2$，令 $x_1=3,x_2=4$，从其余位置补足 $r$ 个命中色。前两条星臂被同迫为 1。
2. 若 $r=k$，仍令 $x_1=3,x_2=4$，再补成排列。
3. 若 $r=k-1$，前四臂若有一条满足 $a_i\in S_i$，让它与同 $b$ 的另一臂都取各自的 $a$。计第一条为一个命中，另 $k-2$ 处补齐即可。余下情形是前四张 $S_i$ 分别恰删 $a_i$。令 $x_1=3,x_2=2,x_3=1$，后两个位置是不同命中，从剩余 $k-3$ 处补足。前三条星臂可选色并集只有 $\{1,2\}$，不能互异。

这证明所有量词。构件内另有可收缩的部位，所以此命题没有排除通过最少边条件选取更小的割，也没有证明严格小图权限无效。

<a id="mixed"></a>
## 3　任意 $k\ge3$ 的正向缩图，允许一整颗星逐边异表

**定理。** 内岸是 $K_{k-1,k}$。称大部的 $k$ 点为列，每列有一口，口表任意。小部的一个点为特殊行，入各列的边可取任意 $k$ 表 $A_i$。其余 $k-2$ 行的边表只要求在各自行内一致，行间无需相同。则本岸满足第 1 节原条件，$r$ 可取 $k$ 或 $k-1$。故此岸不见于全长表最少边反例，外岸任意，可以非二部，可以有共用外端。

这里的行是矩阵的一行，与普通边染色的行号分开。证明使用 JOINT_BOUNDARY_RESELECT.md §1.3 的两遍稳定匹配。先给出如何接入它。

### 3.1　两项禁色的同时处理

特殊行已用互异的 $y_i\in A_i$，列口取 $x_i\ne y_i$。把每列的两个禁色画为真色之间的一条边 $\{x_i,y_i\}$，允许重边。若每种色出现至多两次，且不出现下面的孤立情形，则可以填完全部其余行。

> 唯二的一次色恰是同一列的两个禁色。

**分号。** 有 $s$ 个二次色时，一次色有 $2(k-s)$ 个。每个二次色独占一号，一次色两两配对共用一号，要求一对不在同列。一次色被禁配的边为匹配。若至少有四个一次色，从任意配对开始，把一对不合法的和任一另一对交叉重配，两个新对都合法。若只有两个一次色，假设保证可配。故有 $k$ 个号，每号正好禁止两列，每列正好禁止两号。未出现的真色随便分号。

**安排临时普通行号。** 列和号的允许二部图是 $(k-2)$ 正则图。反复按 Hall 取完美匹配，分成 $k-2$ 份，分别给诸行。这样每个剩余格子有一个临时号，同列不重复，每行用遍所有号。每列的缺号正是两个禁号。

**两遍稳定匹配的自含证明。** 列喜小临时号，行喜大临时号。每轮在指定的空格上取稳定匹配，可让各列依偏好提议，各行只保留迄今最喜欢的一格，直到无法提议。每个落选参与格在某端有更优获选格。每格只提议一次，故有限终止。

按色号把每个行表分批，若该行第 $t$ 批有 $m$ 种真色，暂用 $(t,1),\ldots,(t,m)$ 代替。先按 $t=k,\ldots,1$ 处理所有首名 $(t,1)$，只考虑行表有该名、临时号至少 $t$ 且列不缺 $t$ 的空格。再任意次序处理所有次名 $(t,j)$，$j>1$，考虑行表有该名的所有空格。各轮把匹配填入所处理的名字。

若临时号 $i$ 的格子最后空着，向该行表的 $k$ 个名字分别收取一个不同的位置。可用位置只有该列小于 $i$ 及该行大于 $i$ 的临时号位，共 $k-1$ 个，允许列内本来缺的号位。每个次名和本格参与的首名，有更优获选格可收。首名 $t\le i$ 而该列缺 $t$ 时，收此列的空缺号位 $t<i$。首名 $t>i$ 时，该行临时号 $t$ 的格此前不能参与，当前可参与且是其列中最优参与格，所以该行必获选一个号至少 $t$ 的格，收之。获选格仅用一次，缺号位也仅用一次，矛盾。

再在同一批内把下标 $j$ 当作新临时号。各列各行同批内的下标不重复。按任意顺序处理本批的真色，只让实际有此色且此列不禁此色的未填格参与。第 $j$ 格在行端的更优格至多 $m-j$，列端至多 $j-1$。若本列禁本批一色，前一步保证该列没有本批的首名，列端至多 $j-2$。同列两禁色不同号，所以本格实际可用色数分别为 $m$ 或 $m-1$，严格多于更优格数。若最后仍空，每次参与时须损失一个不同的更优格，矛盾。各批真色不交，填完即得所求。

### 3.2　口色全异时，失败至多一个排列型字

令 $x$ 为任一互异字。先给特殊行在 $A_i\setminus\{x_i\}$ 中取互异代表 $y_i$。每张至少 $k-1$ 项，故 Hall 失败当且仅当这些余表全为同一 $k-1$ 元集 $W$，即

$$
A_i=W\cup\{x_i\},\qquad x_i\notin W. \tag{2}
$$

此时 $W=\bigcap_i A_i$ 且每个例外项 $x_i$ 唯一。这里用到 $k\ge2$ 与 $x$ 互异。

若代表存在，先任选一组。每色出现至多两次。若 §3.1 的孤立情形发生在列 $h$，令 $X,Y$ 为两组用色。则 $X\setminus\{x_h\}=Y\setminus\{y_h\}$，其余 $k-1$ 列只用共享色。

* 若有 $i\ne h$ 可把 $y_i$ 换成 $Y$ 外的色，作此替换。若换入 $x_h$，新的两个一次色是旧 $y_i$ 与 $y_h$，分别在别列和第 $h$ 列。若换入其他色，出现四个一次色。
* 否则每个 $i\ne h$ 的余表包含整个 $Y\setminus\{x_i\}$，因为余表至少 $k-1$ 项且避 $x_i$。若 $h$ 能取某个 $y_i$，交换 $y_h,y_i$。若不能，$h$ 可取某个 $Y$ 外的色，且它不同于 $x_h$，因为 $k-1\ge2$。同时把任一别列的 $y_i$ 换成旧 $y_h$。前者使两个一次色分列，后者使一次色增至四个。

故代表存在时总能延拓。若没有 (2) 的互异字，取 $r=k,S_i=P_i$ 即可。

### 3.3　有唯一异常字时，只要牺牲一个命中

设 $A_i=W\cup\{a_i\}$，$a_i$ 两两不同且都不在 $W$。取 $r=k-1$，各口在 $P_i\setminus\{a_i\}$ 中任选 $k-1$ 项作 $S_i$。若 $d_S(x)\ge k-1$，则互异的 $x$ 已避开 (2)。余下只可能有一个色 $c$ 恰出现两次，其余均只出现一次。选定 $k-1$ 个互异命中，唯一余位的色必为 $c$。

特殊行先尝试 $y_i=a_i$。在命中位不会撞 $x_i$，余位也只可能撞 $c$。若 $a_j=c$，该下标至多一个，把 $y_j$ 改为 $W\setminus\{x_j\}$ 的任一色，因 $k\ge3$ 可以做到。于是 $y$ 互异，逐列避开 $x$，且整行避开 $c$。每个真色出现至多两次。若只有两个一次色，至少两个来自 $Y\setminus X$，因为 $|Y|=k$ 而 $|X\setminus\{c\}|=k-2$。二者位于不同列，§3.1 总适用。

综上用一次严格少边的调用，删去 $k(k-1)$ 条内边后即可保留外岸并接回。没有预设外岸能供应某个指定排列。若 $P_i=P=\{a_1,\ldots,a_k\}$，$W$ 与 $P$ 不交且特殊行满足 (2)，则全异字 $a$ 确实不可延拓，这时只检查 $r=k$ 会漏掉该严格下降。


<a id="column"></a>
## 4　另一方向的严格缩图，允许一整列任意

**定理。** 仍取 $K_{k-1,k}$，$k\ge3$。特选一列，记其口色为 $t$。令 $n=k-1$。其余 $n$ 列的 $n$ 行各自行内同表，依行记为 $B_i$，每张 $k$ 项。特殊列的 $n$ 条边有任意 $k$ 表 $A_i$。不对 $B_i$ 之间、$A_i$ 之间或口表作任何限制。则该岸可严格缩小，最多用 $k$ 条内边代替原来的 $k(k-1)$ 条。结论允许任意外岸，并且只用最少边权限。

### 4.1　删去一列后的填充

其余列的口色记为 $x_j$，现先要求它们互异，令 $X=\{x_j\}$，$K=\bigcap_i B_i$，$C=K\cap X$。特殊列内边取互异 $y_i\in A_i\setminus\{t\}$。若有至少 $|C|$ 个位置满足

$$
y_i\in C\quad\lor\quad y_i\notin B_i, \tag{3}
$$

则可以填完。每行从 $B_i$ 删一色，若 $y_i\in B_i$ 必删 $y_i$。已删去的 $C$ 色互异。尚未删过的每个 $C$ 色，都可分配一个不同的 $y_i\notin B_i$ 的行来删，因为 (3) 且 $C\subseteq B_i$ 对每行成立。其余行任删一色。余表 $D_i$ 大小 $n$，没有任何 $x_j$ 同时在所有 $D_i$ 中。

用辅助二部图，左部各行为点，再加一个新点，右部为真色。各行连其 $D_i$ 的每个颜色，新点连 $x_j$ 各一次。最大度 $n$。按 König 二部边染色定理用 $n$ 个列号染边，新点处整体换名令通往 $x_j$ 的边编号 $j$。每行去往颜色 $c$ 的边编号 $j$ 就将第 $j$ 列填 $c$。同列互异且避开口色，每行用遍 $D_i$，即得。

### 4.2　选择特殊列

设 $c=|C|$，定义 $H_i=A_i\setminus(B_i\setminus C)$。这是满足 (3) 的候选，$|H_i|\ge c$。若 $c=0$，从各 $A_i\setminus\{t\}$ 贪心取齐。若 $c>0$，只要

$$
\left|\bigcup_i(H_i\setminus\{t\})\right|\ge c,
$$

就能先在 $c$ 行满足 (3)。确实，若某行有至少 $c$ 项，选它和任意另 $c-1$ 行。否则每行恰 $c-1$ 项，取两张不同的再补到 $c$ 行（$c=1$ 时不进入这一分支）。这些行的任意真子族有 Hall 条件，全族由选择满足。余下各行从至少 $k-1=n$ 项的 $A_i\setminus\{t\}$ 中贪心补齐，不改已取值。

所以若此字不能延拓，则各 $H_i$ 必为同一个 $c$ 元集 $H$ 且 $t\in H$，并且 $B_i\setminus C\subseteq A_i$。于是存在**与行无关**的两集合

$$
D=B_i\setminus A_i=C\setminus H,\qquad
Z=A_i\setminus B_i=H\setminus C. \tag{4}
$$

必要条件还包括 $D\subseteq C$ 及 $t\in(C\setminus D)\cup Z$。这里没有假定 $t$ 与 $X$ 分离。

### 4.3　只在 (4) 可能时保留一束平行边

若各行的差集对不恒同，只须用第 1 节的普通缩星，确保 $x_j$ 互异，§4.2 即排除失败。若恒同，记为 $(D,Z)$，则 $D\subseteq K,\ Z\cap K=\varnothing,\ |D|=|Z|$。选含 $K$ 且与 $Z$ 不交的 $k$ 元集 $P$，可添新色补齐。记 $Q=(P\setminus D)\cup Z$。

改造为三个新点 $u,v,w$。普通列的 $n$ 个口接 $u$，特殊口接 $w$。加一条 $uv$ 边，表为 $P$，再加 $n$ 条 $vw$ 平行边，同表 $Q$。所有口仍用原表。普通分解用特殊口行给 $uv$，其余行给平行束，无环边。内边数变成 $k$，严格减少。

任一缩图解的 $x_j$ 互异，记 $uv$ 色为 $p$，则 $p\in P\setminus X$。若不能回填，由 §4.2 得 $D\subseteq C\subseteq X$，故 $p\in P\setminus D\subseteq Q$，而 $t\in(C\setminus D)\cup Z\subseteq Q$。平行束用掉 $Q$ 中 $k-1$ 个共同颜色，迫使 $p=t$。但 $p$ 不在 $Z$，故 $p=t\in C\subseteq X$，矛盾。这是保留部分约束后对每份小图解的读回。

### 4.4　可以省去平行束，恢复单星缩图

仍在 (4) 对所有行恒同的情形，$d=|D|=|Z|$。以下证明第 4 节更强的结论，直接给原条件第 1 节的子表，普通列的口色可以重复。

若 $1\le d< k$，取 $r=k-d$。普通口的 $r$ 项子表都避开 $D$，特殊口的 $r$ 项子表避开 $Z$。任一达标字选定恰 $r$ 个不同真色的命中位置，令 $J$ 为选中的普通列，$U$ 为未选中的普通列。若特殊口选中，则 $|U|=d$ 且 $t\notin Z$。否则 $|U|=d-1$。

任意一一配对普通列和行，并按对重新编号。若 $j\in J$ 且 $x_j\in B_j$ 且 $x_j\ne t$，直接给该行 $y_j=x_j$，因为 $x_j\notin D$。这批颜色互异，都不属于 $Z$。所有 $U$ 中的行，以及 $j\in J$ 满足 $x_j=t\in B_j$ 的行，用 $Z\setminus\{t\}$ 中的互异颜色。后者至多一个，若有，特殊口未选且 $t\notin Z$，所以容量足够。其余 $j\in J$ 都有 $x_j\notin B_j$，从 $A_j\setminus\{t\}$ 贪心补齐。

于是每对都满足 $|\{x_j,y_j\}\cap B_j|\le1$。按第 5 节 $\lambda=1$ 的辅助多重图同时填完，不要求 $x_j$ 互异。若 $d=k$，所有行都可在 $Z\setminus\{t\}$ 中互异取色，任何口字都通过，取 $r=1$ 即可。若 $d=0$，取 $r=k$，同样按命中位置直接赋值。非恒同情形已经由 §4.2 给出 $r=k$。

故特殊列和特殊行两种情形都用一次单星调用即可。§4.3 独立给出保持口表原样、允许改内图时的较小替换件。


<a id="square"></a>
## 5　方形子图可以悬在任意两侧，甚至不要求构成割

下面给出比第 4 节更一般的外部形状。该版本改变极小化的第二级，不能把同边数替换算成最少边权限。与 LECC_STAR_SCREEN_CUTS.md §§6.4–6.5 相比，允许各行有不同色盘，并用一张辅助图同时恢复各行。

**定理。** 在全长表的最少边坏图中再取平行边无序对总数 $\Pi$ 最大者。设 $s\ge2,\lambda\ge1,k=s\lambda+1$。不可能有两组各 $s$ 个互不相同的点，分别称行和列，两组不交，每个行列点对选定 $\lambda$ 条边，满足以下条件。每行各有一个 $k$ 元集 $B_i$，这一行到任一列的选定边束，都能将任意 $\lambda$ 元子集 $T\subset B_i$ 双射分配给它的 $\lambda$ 条边且符合原表。特别地，行内同表时适用，各行之间可完全不同。只要求所选边，允许弦、重边、缺度和任意外部。

束条件也可直接检验。对每个束中的非空子集 $J$ 要求 $|B_i\setminus\bigcup_{e\in J}L(e)|\le\lambda-|J|$。这恰使任取的 $T$ 在各 $J$ 上都满足 Hall，若不等式失败可先取 $\lambda-|J|+1$ 个看不见的色再补足 $T$。

**替换。** 每个行点、列点最多还有一个未选边端头，称为位置。固定普通染色，各点记其未被选定边所用的唯一普通行号，位置为空时仍记。每个普通行号在两侧位置的次数相同，因为选定边中此号每次在两侧各用掉一个点。逐号把两侧位置一一配对。删所有选定边，给每对放 $k-1$ 条平行边，用相应行点的表 $B_i$，普通行取配对号之外的各号。原位置和其他边不动，普通正常且无环边。

**为什么有小图权限。** 边数相同。所选部分内部的平行对数增加

$$
s\binom{s\lambda}{2}-s^2\binom{\lambda}{2}
=\frac{s^2\lambda^2(s-1)}2.
$$

与未选边之间至多损失 $s\lambda$ 对，因为每行至多一条未选的行列边。净增长严格，除非 $s=2,\lambda=1$ 且两行都还有未选的行列边。此例外的四个点全已满度，诱导一个二部连通分量，由 Galvin 定理可染。最少边坏图连通，不能有此分量。因此在其余情形替换图按第二级极小性必有列表解。

**逐解读回。** 对第 $i$ 对，行点、列点未选边的实际颜色分别为 $y_i,x_i$，空位给一个不在所有 $B_i$ 中且彼此不同的新色。新平行束传递

$$
|\{x_i,y_i\}\cap B_i|\le1.
$$

从 $B_i$ 删掉这一交集，不足一项再任删一项，余表 $D_i$ 有 $s\lambda$ 项。于是 $y_i,x_i$ 都不在 $D_i$。每种颜色 $a$ 作为列口色出现 $m_a$ 次，就至少在相应的 $m_a$ 张不同 $D_i$ 中缺席。

造二部多重图。左部把每行拆成 $\lambda$ 个点，右部为真色。把 $D_i$ 任意均分成 $\lambda$ 组各 $s$ 色，每组对应左部一点，连到组中各色。另加一个左部点，每个列位置 $i$ 连一条到 $x_i$ 的边，允许平行。色点 $a$ 的度至多 $(s-m_a)+m_a=s$，因为每行同一色只用一次。左部每点度恰为 $s$。按 König 定理用 $s$ 个列号正常染边，可令新点的各边恰对应各列。每个原行和列的格得到 $\lambda$ 个不同色，同一行不重复，同一列不重复且避开该列的 $x_i$。按束条件分配到原边。各行都避开 $y_i$，即得整图解。

这里配对允许任意重排，关键是每张 $D_i$ 在被配到的列口色上缺席，无须给所有 $B_i$ 用统一色名置换。没有向任意同边数图索取解。


<a id="three"></a>
## 6　只有三条指定臂也足以排除任意单星表，包含 $k=3$

在线检查　反例允许在读完全部输入后任意选择各口新表。  
核定向检查　只用真实同表块计数。  
DP 检查　重复颜色必须是同一个真名。

以下加强第 2 节，使用主对话 LECC_STAR_PORTS.md §3 的更宽规则。任取星上 $k$ 元表 $T_i$，定义 $M_i(c)=(T_i\setminus P)\cup(T_i\cap\{c\})$。逐口保留旧色位置、其余任意重挑的规则，要求只要 $M_i(x_i)$ 存在互异代表，$x$ 就能向内延拓。原阈值条件蕴含存在这样的 $T_i$。

每个 $k\ge3$ 仍用同一口表 $P=\{1,\ldots,k\}$，另取 $z\notin P$。两岸相同，各有一个中心。前两臂下标 $i=1,2$，各只用一块 $B((P\setminus\{i\})\cup\{z\})$，外接表为 $P$ 的口，内接表为 $(P\setminus\{3\})\cup\{z\}$ 的星臂。第三口直接接中心。其余臂各用一块 $B(P)$，两端均用表 $P$。两岸共用同号口。该图简单、二部、$k$ 正则，两岸各有 $1+2k(k-1)$ 个点。各臂取口色和星臂色都为 $i$ 即可完全染好，普通分解同第 2 节。也可把每个 $B(W)$ 换成 $k-1$ 条同表平行边，得更小的多重图版本。

对 $i=1,2$，只要口 $i$ 取 3，相应星臂被迫取 $i$。故 $x_i=3$ 与 $x_3=i$ 不可并存。若 $M_i(3),M_3(i)$ 能取互异代表，就可在其余每张 $T_j$ 上贪心补齐代表，属于 $P$ 时让 $x_j$ 取代表值，否则 $x_j$ 任取，矛盾。因此两个非空集合必须是同一个单元集。由于 $3\ne i$，这个单元必在 $P$ 外，故 $T_3$ 必恰好删去 $i$ 加一个表外色。对 1 和 2 不能同时如此。

特别地，这个失败对两岸均成立。它没有排除重新选择别的割、改动外侧内部表，或者联合两岸处理。

<a id="wire"></a>
## 7　两端口的压缩与任意长度的平行束链

在线检查　先固定整段静态表，替换时可以增加新色。  
核定向检查　单束的计算用 Hall，不要求一般图有核。  
DP 检查　“对角”是两个端表真实交集上的恒等关系，不能换成任意双射。

### 7.1　可以跨任意非二部余图的充分条件

考虑一段与其余图只通过两条不同端边连接的内部，记端表为 $L,R$，各有 $k$ 项，两条端边在普通见证中同行。两端的外部顶点因此不同。对每对 $(x,y)\in L\times R$，若给定端色后内部可染，则记入 $\mathcal R$。定义

$$
U=\{x:\{x\}\times R\subseteq\mathcal R\},\qquad
V=\{y:L\times\{y\}\subseteq\mathcal R\},\qquad
D=\{c\in (L\cap R)\setminus(U\cup V):(c,c)\in\mathcal R\}.
$$

**定理。** 若

$$
|U|+|V|+|D|\ge k, \tag{5}
$$

则用两束各 $k-1$ 条的平行边和一条中间边即可替代内部，保留两条原端边与原表，每份替换解都能按原端色接回。特别地，原内部超过 $2k-1$ 条边时有严格下降。

**证明。** 设 $d=|D|$。取非负 $a\le|U|,\ b\le|V|$，使 $a+b=k-d$。取两个不交的新色集 $A,B$，大小为 $a,b$。中间边表设为 $Q=D\cup A\cup B$。左束统一给一张包含 $D\cup A\cup(L\setminus U)$ 的 $k$ 表，右束统一给一张包含 $D\cup B\cup(R\setminus V)$ 的 $k$ 表。分别至多有 $a+k-|U|$ 和 $b+k-|V|$ 项，任用新色补齐即可。四个新点排成路径，依次为左束、中间边、右束。端边及中间边用原公共普通行，束用其余行。

给定任一小图解，若 $x\in U$ 或 $y\in V$，按定义可接回。否则左束的表包含 $x$，右束的表包含 $y$。中间色若在 $A$，左束要避开两种不同表色，不可能。若在 $B$ 同理。故中间色在 $D$，两束都迫使它等于相应端色，按 $D$ 定义可接回。这个论证允许补齐的颜色进一步删去可用端色对，不需要原关系有函数性。

也有更小的替换。若 $\left|(L\setminus U)\cup(R\setminus V)\right|\le k$ 且 $(L\setminus U)\cap(R\setminus V)\subseteq D$，只用一束，表包含前述并集即可。若 $|U\cup V\cup D|\ge k$，用这并集中任意 $k$ 色给外部两端之间的一条新边。新边取到 $D$ 则两端都照抄，取到 $U$ 或 $V$ 则只在相应端照抄，另一端从原表避开至多 $k-1$ 色即可。注意前两种替换保留两端色，末种允许重选一端。

### 7.2　(5) 对串联封闭

对端表 $L,R$ 上的任意关系，(5) 等价于它**包含**一个以下形式且含有完美匹配的子关系

$$
(U_0\times R)\ \cup\ (L\times V_0)\ \cup\
\{(c,c):c\in D_0\}. \tag{6}
$$

先取 $U_0=U,V_0=V,D_0=D$。若 $k-|U|\le |V|$，先将所有非自由输入配到不同自由输出，余下随意配齐。否则要多用 $k-|U|-|V|$ 条对角，由 (5) 足够，先配这些再配非自由输入即可。反过来，任一 (6) 中的完美匹配至多 $|U|$ 对从自由输入出发，至多 $|V|$ 对进入自由输出，其余只能是 $D$ 中的对角。

两段的相接端表须相同，把原两条端边合并为同一条边。取两份 (6) 的复合，完美匹配可复合，所以每个输入和输出都有配偶。任一通过中间色 $z$ 的端色对，若第一段在此步用自由输入，则整段输入自由，因为第二段覆盖所有输出。若第一段用自由输出 $z$，则整段输出自由，因为每个输入都可取该 $z$。第二段的自由输入和自由输出情形对称。余下只可能两步均取对角。故复合仍具有 (6) 的形式，并包含一份完美匹配。对真实关系只要保留该子关系即可。

单束内部有 $k-1$ 条边，若其表不全同，任意端色均可填。每条余表至少 $k-2$ 项，Hall 失败须全体余表同为 $k-2$ 项，故原表是共同余表加上同一对被删颜色，矛盾。若统一为 $W$，端色关系就是 $x\notin W$ 或 $y\notin W$ 或 $x=y$。其中

$$
|L\setminus W|+|R\setminus W|+|L\cap R\cap W|
=2k-|(L\cup R)\cap W|\ge k.
$$

**推论。** 全长表最少边坏图不能有任意三束连续的 $k-1$ 重平行束，束间各以一条单边连接，各束端点都只再接这一条连接边或端边。每束的表及连接表均可任意。两端原边不同且通向外部时，普通行沿链相同。长度为 $m\ge3$ 的链有 $mk-1$ 条内边，压缩后恰减 $(m-2)k$ 条。若链首尾另由一条边闭合，整段成为二部连通分量，直接用 Galvin 定理。若有空位可改用一条虚端边到新叶，或直接按开链从空位起贪心。一个缺口起步时先固定另一端色，再在各束选出互异的 $k-1$ 色避开已定色，往前的单边至少剩一色。整个证明无须规定外部解。

(5) 仍是充分条件。含完美匹配的任意关系未必满足 (5)，非恒等置换即为抽象反例。并未证明任意二部两端口关系都满足 (5)，更没有对一般非二部段作此断言。


<a id="antidiag"></a>
## 8　两束判据的真实反例与跨割同步下降

在线检查　使用整段的真实列表关系，允许两岸的普通行整体重排。  
核定向检查　普通行交换只验证缩图存在普通见证，列表解由最少边权限取得。  
DP 检查　替换为二边路必须传递所有异名端色对，任意对应下的“不匹配”不等价。

### 8.1　(5) 在任意 $k\ge3$ 的二部图上都可能失效

令 $T=\{1,\ldots,k-1\}$，$z,q$ 为两个互异的新色，$P=T\cup\{z\}$。内部有两个中心，左右各接一条表为 $P$ 的端边。两中心间放 $k-1$ 条独立线路。第 $i$ 条从左至右为一条表 $P$ 的单边、$k-1$ 条同表 $(T\setminus\{i\})\cup\{z,q\}$ 的平行束、一条表 $T\cup\{q\}$ 的单边。普通见证把两端边同取一行，其他行各贯穿一条线路。段内二部且每个内点计上端边后满度，平行束也可换成第 2 节的简单块 $B$。

**精确关系为**
$$
\mathcal R=P^2\setminus\{(i,i):i\in T\}. \tag{7}
$$

第 $i$ 条线路的左右臂色为 $a,b$ 时，它能接通当且仅当 $a=i$，或 $b=i$，或 $a=b\in T\setminus\{i\}$。这是单束计算。若两端均取 $j\in T$，每条线路都须占用一个 $T\setminus\{j\}$ 中的色作为凭据。前两种取本线路下标，第三种取共同色。同一色不能为两条线路作凭据，因为只有一条线路以它为下标，其余若用它作凭据必在两中心都占该色。$k-1$ 条线路只有 $k-2$ 个可用色，矛盾。

反向，对任意允许的端色 $x,y$，每条线路 $i$ 可找一个未被端色 $i$ 占住的中心，在那里给该臂取 $i$。这些已选色在各中心互异，余臂都可以贪心从 $k$ 表补齐，每次至多避 $k-1$ 色。各束都允许接通。于是 $U=V=\{z\},D=\varnothing$，式 (5) 左端只有 2。这也说明 (5) 虽对串联封闭，却不能一般推广到并联。

### 8.2　跨两岸同时处理，允许其余边及两岸任意

**定理。** 设普通 $k$ 边可染的底图中有一个割，其上普通行互异，条数可以小于 $k$。割上至少两条不同的底边各已由一段两端口图替代，各段内部没有其他连接，互相不交，端边分立且在普通见证中同行。每一入选段各至少有一条内边。只需它们满足

$$
x\in L,\ y\in R,\ x\ne y\quad\Longrightarrow\quad (x,y)\in\mathcal R. \tag{8}
$$

则实际图不是全局最少边坏图。端表可不同，段内及两岸不要求二部，也不要求同表。底图的其余边可以不作替代。若有其他已替代边，只须有同行的普通见证，且不改它们的列表约束。

**证明。** 任选两条合格底边，其行号为 $a,b$。同时用各一条二边路替代这两整段，保留两端表及外端，把原来两个内端都改接同一个新中点，每段各自使用新点。严格删去两段的所有内边。普通见证在第一岸不动，在第二岸整体交换 $a,b$。其余穿割边不占这两个号，保持原样。新二边路在第一岸用原号，在第二岸用交换后的号，两号不同。两岸内邻接自动正常，没有自环。对每个未改动的其余段可按所需端行整体换名。故有普通 $k$ 边染色。

由严格少边权限取**同一张缩图的一份解**。每条二边路两端色必不同，由 (8) 可分别沿原色补段，保留两岸所有外边的色。故不是坏例。特别地，紧奇割上的 (7) 型连接段不可能有两条。第 7 节可直接压缩的段与此节不同，(7) 甚至不包含满足 (5) 的子关系。

更一般地，可在底图同时指定任意多条 (8) 型边，条件是能在切开这些边后的所有半边上取一份普通 $k$ 色见证，使各原点同点异行、未切边两端同行、每条被切边的两端**异行**。这恰好是所用压缩图普通可染的条件。特别地，在任意普通见证下，若一条双色路含有一条这样的边，沿它到路端的一段交换两行即可只切开一条。若一个双色圈中有两条这样的边，沿二者之间一段交换两行即可同时切开二者。交换在圈的顶点处对两条关联半边同时进行，只有两道切口行号不合。于是最少边坏图中，选定此类互不相交内段并压成底边后，每条这样的边对任何另一行都必须在双色圈上，且该双色圈没有第二条这样的边。此断言量化到能给所有被压段恢复普通见证的底图分解，同行端口的段可独立整体换行。

### 8.3　恰有一段时，对另一岸的全部小图解仍有要求

删掉一段及其两端边，在外部顶点 $u,v$ 留口。任一余图解分别至少剩一种 $L,R$ 色。若整图是最少边坏例，由 (8) 两个可用集合必须都是同一个单元集 $\{c\}$，且 $(c,c)\notin\mathcal R$。所以两外点都满用另 $k-1$ 种相应表色。若两端删段后分属不同分量，在一侧整体换行即可改成二边路，已矛盾。否则这两个单元可以随同一份外部解改变，不能把它们当作预先固定的颜色。

单段的普通行确实可能阻止这一替换。令外图为 $k-1$ 条平行边，端点间再接一段 (7)。原图普通见证存在。替段成二边路后，两外点对同一组 $k-1$ 条平行边都只剩同一行，二边路不能正常染。若外图表也给 $P$，原图实际可令两端口都取 $z$，故这是普通行替换的局限。


<a id="onebundle"></a>
## 9　允许在外端重挑以后，一束就够。两岸同时得到的约束

在线检查　同时选择两张新的端表，取得同一份小图解后才决定保哪端。  
核定向检查　只用普通同行、平行边容量和少边归纳。  
DP 检查　两端新表的共同保留项都要读成同一真色，外端重挑也按原色名进行。

**本节加强 §7。** §7 的两束版本保留两端的原色，以下允许重挑一端，把替换成本再降 $k$ 条边。给出一般两端口关系的严格下降，也适用于两岸各自的外图，无须事先知道哪份外图解可用。

### 9.1　同时发出三种要求

设外图 $H$ 有一份普通正常 $k$ 边染色，两个不同点 $u,v$ 同缺某行。给定 $k$ 项要求，分成三组。

- $A$ 中每一色都单独要求 $u$ 不用这一色。
- $B$ 中每一色都单独要求 $v$ 不用这一色。
- $D$ 中每一色都单独要求 $u,v$ 同时不用这一色。

每组内部不重复，$D\cap(A\cup B)=\varnothing$。允许 $A\cap B\ne\varnothing$，这些共同色在总项数中各计两次。目标是三组总共至少实现**一项**，不是全部同时成立。

取互不相交的全新色集 $E,F$，大小分别是 $|A|,|B|$。在 $u,v$ 间放两条端边和中间的 $k-1$ 重平行束，两个内点新建。中间束统一给表 $W$，两端边分别给表 $P,Q$，其中

$$
W=D\cup E\cup F,\qquad P=A\cup D\cup F,\qquad Q=B\cup D\cup E. \tag{9}
$$

都是 $k$ 表。端边取共同缺行，束取其余行。任一列表解的左端取到 $A$，或右端取到 $B$，就已经完成一项。否则两色都在 $W$，平行束强迫二者相等，故同取 $D$ 中一色。反向，任给 $H$ 的解满足至少一项，单端要求按所给颜色填对应端，另一端在新表贪心，双端要求同时填指定色，束均可补。因此 (9) 精确实现这个析取。

**同时多对。** 给 $N_{\rm pairs}$ 个点对分别提出这种要求，端点两两不交，每对有自己的普通共同缺行，可不同。若
$$
|E(H)|+(k+1)\cdot N_{\rm pairs}<M, \tag{10}
$$
则存在**同一份** $H$ 解，每对各实现至少一项。直接把对应的辅助图同时装入，一次调用即可。只求正向保证时，允许不同对共享端点，只要各对所用缺行在共点处互异。该放宽不保证删除辅助边后的任意满足要求的解都可反向填回。

### 9.2　更强的严格下降

在 §7.1 的假设下，从 $U,V,D$ 各取一部分作 $A,B,D'$，总数取到 $k$。用 (9) 代替原段及其两端边。若对应外图解实现双端要求，按同色填回两条原端边。若实现左端要求，左端按该色填原端边，右端从原表 $R$ 任意避开外端至多 $k-1$ 个已用色，再用 $A\subseteq U$ 填内部。右端要求同理。

**故只要原段内边数大于 $k-1$，式 (5) 就给严格下降。** 新图只加 $k+1$ 条边。特别地，§7.2 的连续平行束上界由两束降为一束。两束以上的开链全部可约，任意边表，外部可非二部。这也解释了为何 §2 的两束臂虽然会挡住对指定割的直接缩星，却不能留在全长表最少边坏例中。

### 9.3　两个点的必占色，同一颜色可以计两次

对任意满足 $|E(H)|+k+1<M$ 的前述 $H,u,v$，让 $C_u(\phi)$ 为一份真实解在 $u$ 占到的颜色，定义
$$
F_u=\bigcap_\phi C_u(\phi),\quad F_v=\bigcap_\phi C_v(\phi),
\qquad J_{uv}=\bigcap_\phi(C_u(\phi)\cup C_v(\phi)).
$$
则必有
$$
\boxed{|J_{uv}|+|F_u\cap F_v|\le k-1.} \tag{11}
$$

否则从 $F_u,F_v,J_{uv}\setminus(F_u\cup F_v)$ 各取若干项，使三组总数为 $k$。总共可用项数正好是式 (11) 左端。每项要求单独都不可能，违反 §9.1。直接只加一边仅给 $|J_{uv}|\le k-1$，需要 $|E(H)|+1<M$。这里清楚多付了 $k$ 条边，不能对边数不够的外图冒用。若 $|J_{uv}|=k-1$ 且达到 (11) 的边数余量，则两点不能同时必占同一色。

**同时针对两岸。** 设删去两条普通同行的割边后，得到两个岸 $H_1,H_2$，各岸相应两口点不同，且内边数均大于 $k-1$。则每岸都可对自身全部解用 (11)。不必为另一岸指定任何解。若两条原表相同为 $P$，写 $D_j=P\setminus J^{(j)}_{uv}$，即第 $j$ 岸能取的同色对。坏性迫使 $D_1,D_2$ 不交，而 (11) 给出
$$
|D_j|\ge 1+|F^{(j)}_u\cap F^{(j)}_v|,\quad
\sum_{j=1}^2 |F^{(j)}_u\cap F^{(j)}_v|\le k-2.
$$

更一般地，不要求端表相同，若某段满足 §8 的 (8) 且内边数大于 $k-1$，令 $S$ 为 §8.3 中外图解的共同唯一剩色能取到的集合。每端都分别必占 $L\setminus S,R\setminus S$。式 (11) 左侧至少为 $2(k-|S|)$，故
$$
 |S|\ge \left\lceil(k+1)/2\right\rceil .
$$
这些颜色的对角必须全部被段拒绝。若端表相同，直接合并该段的两条端边为连接其两内端的一条同表边。普通同行保证内端不同，删掉外图并合边后严格少边，故至少一个对角被段接受。没有由此推出所有其他对角也被接受。


<a id="many"></a>
## 10　任意多行的双方同时避色。命中数和严格下降

**定理。** 仍在全长表最少边权限下。$u\ne v$ 在 $H$ 的同一份普通见证中共同缺少指定的 $t$ 行，$1\le t\le k$。取 $1\le r\le t$，按 §9.1 的三种要求取 $A,B,D$，仍允许 $A,B$ 相交，$D$ 与它们不交，改为

$$
|A|+|B|+|D|=k-t+r,\qquad |E(H)|+k+t<M. \tag{12}
$$

则存在同一份外图解 $\phi$，同时满足至少 $r$ 项。即令 $X=C_u(\phi),Y=C_v(\phi)$，有

$$
|A\setminus X|+|B\setminus Y|+|D\setminus(X\cup Y)|\ge r. \tag{13}
$$

这里不规定哪 $r$ 项。可以同时在若干对上施加不同参数的检验，各次占用的普通行在每个共用端点互异即可，边数条件换为 $|E(H)|+\sum_i(k+t_i)<M$。这保证同一份外图解在每个检验上满足各自下界。

**构造与精确性。** 用两个新点，两组外臂各有 $t$ 条平行边，中间束为 $k-t$ 条。外臂用共同缺行，束用其余行。取互不相交且不在任何原表和要求中的新色集 $E,F,N$，大小分别为 $|A|,|B|,t-r$。给中间束、左臂、右臂的表依次为

$$
W=D\cup E\cup F\cup N,\qquad
P=A\cup D\cup F\cup N,\qquad
Q=B\cup D\cup E\cup N. \tag{14}
$$

各表大小正好 $k$。任一辅助图解中，左臂在 $A$ 取 $a$ 种色，右臂在 $B$ 取 $b$ 种色。剩下两组分别有 $t-a$ 和 $t-b$ 个颜色属于 $W$。中间束占 $k-t$ 色，故两组在 $W$ 内的并至多 $t$，交至少 $t-a-b$。此交只在 $D\cup N$ 中，故至少有 $r-a-b$ 个 $D$ 色被两端同时使用。限制回 $H$ 即 (13)，即使 $r-a-b$ 为负数结论也成立。

反向，给定满足 (13) 的 $H$ 解，选恰 $r$ 个成功要求，三组数目为 $a,b,d$。左臂用选中的 $A,D$ 色、全部 $N$ 和 $F$ 中任意 $b$ 色，右臂用选中的 $B,D$ 色、全部 $N$ 和 $E$ 中任意 $a$ 色。各有 $t$ 色。两侧合计占用 $W$ 中正好 $d+t-r+a+b=t$ 色，余下 $k-t$ 色填束。这证明单对时辅助图对外图解的投影恰好由 (13) 描述。不同对没有共端点时也可同时反向填回。

**必占色推论。** 取 $r=1$，§9.3 的反证完全相同，所以
$$
|J_{uv}|+|F_u\cap F_v|\le k-t .
$$
该结论只使用 $|E(H)|+k+t<M$，不从同边数的任意小图取解。若 $t=k$，两个点原本孤立，交集为空，与此一致。

### 10.1　允许多条边同端的实际判据

设原图中删去一个内区及其 $2t$ 条口边后得到 $H$。外端仅有两个点 $u,v$，各有 $t$ 条口边，普通行在这两组上各出现一次且两组用同一行集。内区内边数记为 $p$。若
$$
p>k-t, \tag{15}
$$
则 (14) 严格少边，减少量为 $p+2t-(k+t)=p-k+t$。

可在完全不读外图解的情况下验证以下充分条件。令 $Q_u,Q_v$ 分别是本侧原口表和该端要求中出现的真色的并。找出一组 $r,A,B,D$ 满足 (12) 的项数条件，使对每个 $X\subseteq Q_u,Y\subseteq Q_v$，只要 $|X|,|Y|\le k-t$ 且 (13) 成立，就能在全部 $2t$ 张原口表上各取一色，同组互异，分别避开 $X,Y$，并能在内区同时延伸。若成立，所取小图解在 $u,v$ 所用的原外图颜色与 $Q_u,Q_v$ 相交后恰给这样的 $X,Y$，故必能整图读回。这个检验可以改成只看实际外图可达的 $X,Y$，但后者不再是纯内区条件。

多处替换还可以共用边数余量。若内区和它们在外图的端点分别互不相交，只需总减少量 $\sum_i(p_i-k+t_i)>0$，允许个别项为零或负。普通见证及恢复只用同一张联合小图的一份解。一条有 $k$ 个互异普通行的割未必具有这里要求的两组相同行，不能把 (15) 直接套给它。一个来源是在给定割的两岸各往里走一段，选出普通行贯穿、两端分别成束的子区。没有证明必能如此选取。


<a id="spread"></a>
## 11　分散外端的两组口。两边的命中允许事后配对

**定理。** 删去内区及两组各 $t$ 条口边后得 $H$。每口保留自己的外端，允许同一顶点收到多个口。只要求有一份普通见证使左组和右组的普通行各自互异，用的行集合相同；同一外点处的各口行号也须互异。设两组原口表为 $L_i,R_j$，各至少 $k$ 项。取非负 $a,b,d$ 和 $1\le r\le t$ 满足
$$
a+b+d=k-t+r.
$$
每个左口选 $a$ 个本口真色 $A_i\subseteq L_i$，每个右口选 $b$ 个本口真色 $B_j\subseteq R_j$。再取一个共同的 $d$ 元集 $D$，与所有 $A_i,B_j$ 不交。$D$ 可以含某些口原表没有的颜色。

用 §10 的辅助件，但每条臂接自己的原外端，改用各自的 $A_i$ 或 $B_j$。中间仍用 (14) 的同表平行束，$|E|=a,|F|=b,|N|=t-r$。普通行恰好合法。若 $p>k-t$，小图权限给出一份解。删去两个中心，保留取到原表色的口，剩下的在各自外端从原表逐个重挑。外端只用原图普通度数上界，即使多次出现也都能挑到。

**在同一个外部解和同一对口字上**，至少有 $r$ 项凭据，可选用的类型为

1. 一个左口命中自身的 $A_i$。
2. 一个右口命中自身的 $B_j$。
3. 一个左口和一个右口在辅助图中同取某个 $c\in D$。对该口原表含 $c$ 的一侧，回填后仍取 $c$。若原表不含，该侧不能作任何保证。

同一口不重复计，第三类构成左右位置间的部分匹配，所用共同色互异。每侧的第一类或第二类色在该侧也互异。证明是 §10 对并集、交集的计数，未使用各臂的外端相同。可按需要只保留恰 $r$ 项。若对每个拥有这组凭据的原口字均可向内接回，即为严格下降。与只看两岸个别命中数不同，第三类保留同一真色的配对位置，但不预定哪个位置配哪个。

### 11.1　对第 5 节方形子图的严格少边版

取第 5 节的 $s,\lambda,k$。此处假设只有所选边处于内区，每个列点和行点恰接一个向外的口，且列口普通行互异。行口普通行自动也是同一组，各自互异。左边是列口，右边是行口，$t=r=s$。以 $C_j$ 表示第 $j$ 行的内部色盘，以免与右口子表混淆。取 $a+b+d=k$ 并要求

- $A_i\subseteq L_i\setminus\bigcup_j C_j$；
- $B_j\subseteq R_j\setminus C_j$；
- 每个 $c\in D$ 和每对 $i,j$，若 $c\notin L_i$ 则 $c\in R_j\setminus C_j$，若 $c\notin R_j$ 则 $c\in L_i\setminus C_j$。

每个第三类配对恢复后的口色 $x_i,y_j$ 满足 $|\{x_i,y_j\}\cap C_j|\le1$。要么两端都是同色，要么至少一侧保证在 $C_j$ 外。先取这批配对。再将每个第一类左口配到一个未作凭据的右口，每个第二类右口配到未作凭据的左口。恰有 $s$ 项，故两侧数量分别正好相等。条件也保证这些配对都满足同一不等式。按 §5 任意重排并恢复原束，普通配对和实际配对无需一致。

所删内边数 $p=s^2\lambda=s(k-1)>k-s$，因此是纯少边下降。所有行的色盘没有公共色也可适用。例如选定每张 $L_i$ 都有 $a$ 个在全部 $C_j$ 外的色，每张 $R_j$ 另有 $b$ 个在各自 $C_j$ 外的色，剩余 $d$ 个共同色全部口原表都有。该条件不能覆盖所有 §5 输入；§5 在多用第二级极小性后不需这里的口表假设。

### 11.2　对任意 $k$ 的一个紧割真正能推出什么

若两岸各有内边，中央待恢复部分有左右各 $k$ 个口，普通行各用遍一次，则 $t=k$ 可以用上式，中间束为空，两颗星分开。即使中央没有内边，也能对每侧各用一份小图解，因为两岸外图彼此分离，且另一岸内边非空使每次调用都严格少边。共同的 $D$ 中的交集下界适用于**任何**这样的一对解。若中间的要求可按事后匹配兑现，就能接回。特别地，$r=d=k$、全端同表时，两组颜色是两个排列，因而总可按同色形成完美配对。

但原图若仅是一条给定的紧割，两侧的 $k$ 个半边**已经指定了原来的配对**，且中间没有可省的内边。两个排列按色配对可能错开，不能擅自换实边。故本节没有证明任意紧割可缩。§8.2 的同步换行适用于给定配对上的某些真实连接段，无须更换原配对。


<a id="status"></a>
## 12　正式范围、依赖和停止点

**手证自查。** §3、§4 给出两种可约的任意阶完整二部岸。§5 需第二级极小性。§6 排除了单星任意逐口改表的普遍保证，§8.1 另排除了把 §7 的充分条件推广到任意二部两端口。§8.2 与 §§9–11 提供不同的真正少边替换。§9.2 比 §7.1 在允许外端重选时少用 $k$ 条边。§10 的多行计数和 §11 的分散外端版本为手证，未纳入 Lean。没有待跑的证明性枚举。

**尚缺的量词。** 固定最小失败参数 $k$。对每个 $M$，假定每个小于 $M$ 边的普通 $k$ 边可染实例有任意全长表解。对每个有 $M$ 边的普通 $k$ 边可染实例、每个全长静态表系，若存在一个非平凡紧奇割，两边都含内边，仍未证明对这个割存在一个保持**原边身份**的字 $x$，使
$$
\exists x\in\prod_i P_i,\qquad
(\exists \phi_A\ \text{extending }x)\ \land\
(\exists \phi_B\ \text{extending }x).
$$
在普通行归约里还须另证无这种割时的主结论。§6 的构造只反驳所述全称回填规则，§8.1 是 (5) 的反例，两者均不反驳 LECC。有限抽样曾帮助检查两端口关系，真正的否定依据为 §8.1 的任意 $k$ 手证。没有将小图解的存在替换成任意指定解、任意预染或两个外部投影独立可合并。

**本路 Lean。** 使用 Lean 4.35.0 和本机同版 Mathlib。单独文件为 LECC_PORT_TRANSFER.lean，依赖 GeneralListEdgeColoringSpec.lean 与 LECC_STAR_PORTS.lean。末尾合并源码保留三份来源，并将 Mathlib 导入统一放在开头。

| 本路定理 | 已形式化的语义 | 没有随之形式化的部分 |
|---|---|---|
| commonCore、privateRepair、chooseThreshold | 一颗逐边异表星的 Hall 失败形状、例外位置修补、取解前选阈值 | §3.1 的两遍稳定匹配和 §3.2 单独一次色换位 |
| strictWithRow | 在剩余行可填的显式前提下，调用主对话的 strict 在一张小图上取解并读回 | 具体 $K_{k-1,k}$ 对此填充前提的验证 |
| switchBank、strictCut | §8.2 对一组端口的换行、构图、严格边数比较、取解及恢复。普通见证只需外端部分 | 将实际分段提取为联合延拓前提。二段各自满足 (8) 时由内部独立给出 |
| oneBundle、requests、occupiedBound | §9.1 单对实际小图，三种要求的至少一项，§9.3 式 (11) 的一般有限集版本 | §7 的串联关系证明、§9.2 一侧重选及多组复制 |

这里的 Smaller 是明确前提，适用于任意图的边数归纳一步。它不能代替 TargetWithWitness。未证明全图的一般归纳步。

**本机实测。** 单独源文件和从本文提取的 882 行合并代码均以 Lean 4.35.0 且警告视作错误复查通过。本路九项打印的定理均只依赖 propext、Classical.choice、Quot.sound。合并代码复查时只提供 Mathlib 及其依赖的搜索路径，不依赖项目缓存。正文数学片段以 KaTeX 0.16.25 严格解析，未检查特定 Markdown 阅读器的最终版式。

### 查新与来源

- 2026-12-31 检索 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22&sortBy=submittedDate&max_results=15)、[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22&sortBy=submittedDate&max_results=15)、[Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)（接口修订 4680）、[GitHub 美式](https://api.github.com/search/repositories?q=list%20edge%20coloring)、[英式](https://api.github.com/search/repositories?q=list%20edge%20colouring) 和 Crossref。另检索 tight cuts、multipoles、edge precoloring / precolouring extension、Latin rectangles、terminal、series-parallel、list coloring with requests。部分组合检索零结果，Crossref 英式请求曾返回 429。所查范围未核得一般静态证明或反例，不主张穷尽或首创。
- 读 [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean) 仍有占位，[R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 仍有前提。[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean) 的 G8_separation 区分静态三与在线四。[Galvin 多重图源码](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean) 的二部假设在 §5、§7 的封闭二部例外中满足。上述外部项目未重编。另读 [McDonald 的核定向引理](https://arxiv.org/pdf/1508.01820)、[Bernshteyn–Kostochka 的 DP 区别](https://arxiv.org/pdf/1705.04883)、[Fiol–Vilaltella 的多口件](https://arxiv.org/pdf/1308.0480) 及 [平面预染延拓](https://arxiv.org/pdf/1709.04027)。没有从平面、额外表长、三正则或任意对应规则外推。
- [Jafari 预印本](https://arxiv.org/pdf/2608.22895) 定理 1.1–1.2 针对奇素数参数的两个完全图族。[Goel 两端口原稿第 111–127 行](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127) 明列其必要条件以一般猜想成立为前提。它的 forced row 是恰好一个可行输出，本文的自由输入则允许所有输出。未将其必要条件当作无条件引理。另见 [特殊颜色支撑](https://github.com/david44hello/paper_list_edge_colouring_colour_supports) 和 [关联三表互异](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions) 的仓库主张，仅作专项线索。
- 实际用到 Hall 定理、König 的二部多重图普通边染色定理及稳定匹配。在形式化中直接调用 [Mathlib 有限 Hall](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Hall/Finite.lean)。项目内部对照 LECC_FULL_DOSSIER.md §§1–2、LECC_EARLY_ROWS.md §§1–2、LECC_RETHINK_GENERAL.md §§5–7、JOINT_BOUNDARY_RESELECT.md §1.3、LECC_STAR_SCREEN_CUTS.md §6、LECC_BOUNDARY_SIZE.md 及主对话 LECC_STAR_PORTS.md §3。未改其他组文件。

## 13　单文件 Lean 复核

将下方唯一的 Lean 代码块原样保存为 PortTransferReview.lean，在 Lean 4.35.0 配套 Mathlib 环境执行 `lake env lean -DwarningAsError=true PortTransferReview.lean`。代码不需要另行找到本项目其余模块。三份来源中前两份分别为已有规格和主对话的星替换接口，本路从 LECC.PortTransfer 命名空间起。

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Combinatorics.Hall.Finite

-- Source: GeneralListEdgeColoringSpec.lean
/-!
# Acceptance statement for offline list edge colouring

Each element of the finite edge type is a separate edge. Its unordered
endpoints do not identify parallel edges. Colours are natural numbers, which
can encode the finite union of all lists. This file specifies the conjecture
and checks two equivalent formulations. It does not prove the conjecture.

The chromatic-index formulation follows the public statement
OMA.S_wpc_list_edge_colouring_conjecture.main.
-/

namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f

noncomputable def chromaticIndex {V E : Type} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}

/-- The full target with optimal ordinary edge chromatic index. -/
def Target : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

/-- The same target with a supplied ordinary \(k\)-edge colouring. -/
def TargetWithWitness : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, k ≤ (L e).card) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

private theorem optimalWitness {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  classical
  have h : {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let ix := Fintype.equivFin E
    refine ⟨Fintype.card E, fun e => (ix e).val, ?_, fun e => (ix e).isLt⟩
    intro e f hef hEq
    exact hef.1 (ix.injective (Fin.ext hEq))
  exact Nat.sInf_mem h

theorem target_iff_targetWithWitness : Target ↔ TargetWithWitness := by
  classical
  constructor
  · intro proveOptimal V E _ ends noLoops k ordinary L large
    have hχ : chromaticIndex ends ≤ k := Nat.sInf_le ordinary
    have subsets : ∀ e, ∃ a : Finset ℕ, a ⊆ L e ∧ a.card = chromaticIndex ends :=
      fun e => Finset.exists_subset_card_eq (hχ.trans (large e))
    choose S hsub hcard using subsets
    obtain ⟨c, proper, inS⟩ := proveOptimal V E ends noLoops S hcard
    exact ⟨c, proper, fun e => hsub e (inS e)⟩
  · intro proveFromWitness V E _ ends noLoops L sizes
    exact proveFromWitness V E ends noLoops (chromaticIndex ends) (optimalWitness ends) L
      (fun e => (sizes e).ge)

#print axioms target_iff_targetWithWitness

end LECC.General

-- Source: LECC_STAR_PORTS.lean
/-!
# A cut with distinct ordinary rows, contracted to a star

Port edges may repeat an outside end. The colours used at an artificial
centre must be distinct, but the colours read back at different original
vertices need not be. Only colours from the designated sublists are kept.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Ports
noncomputable section
variable {V W E D I : Type}

/-- The outside graph is g. There is one more edge for each port. -/
def atOuter (g : E → Sym2 V) (o : I → V) (v : V) : E ⊕ I → Prop
  | .inl e => v ∈ g e
  | .inr i => v = o i

def Safe (g : E → Sym2 V) (o : I → V) (c : E ⊕ I → ℕ) :=
  ∀ v e f, atOuter g o v e → atOuter g o v f → e ≠ f → c e ≠ c f

def star (g : E → Sym2 V) (o : I → V) : E ⊕ I → Sym2 (Option V)
  | .inl e => (g e).map some
  | .inr i => s(some (o i),none)

def join (g : E → Sym2 V) (o : I → V) (h : D → Sym2 W) (w : I → W) :
    (E ⊕ I) ⊕ D → Sym2 (V ⊕ W)
  | .inl (.inl e) => (g e).map Sum.inl
  | .inl (.inr i) => s(Sum.inl (o i),Sum.inr (w i))
  | .inr d => (h d).map Sum.inr

theorem memStar (g : E → Sym2 V) (o : I → V) (v : V) (e : E ⊕ I) :
    some v ∈ star g o e ↔ atOuter g o v e := by
  cases e <;> simp [star,atOuter,Sym2.mem_map]

theorem memJoin (g : E → Sym2 V) (o : I → V) (h : D → Sym2 W) (w : I → W)
    (v : V) (e : E ⊕ I) :
    Sum.inl v ∈ join g o h w (.inl e) ↔ atOuter g o v e := by
  cases e <;> simp [join,atOuter,Sym2.mem_map]

theorem loopFree {g : E → Sym2 V} (o : I → V) (nl : ∀ e, ¬(g e).IsDiag) :
    ∀ e, ¬(star g o e).IsDiag := by
  rintro (e|i)
  · exact fun eq => nl e ((Sym2.isDiag_map (Option.some_injective V)).mp eq)
  simp [star]

theorem properStar {g : E → Sym2 V} {o : I → V} {c : E ⊕ I → ℕ} :
    Proper (star g o) c ↔
    Safe g o c ∧ Function.Injective (fun i => c (.inr i)) := by
  constructor
  · intro hc
    constructor
    · exact fun v e f he hf ne => hc e f
        ⟨ne,some v,(memStar ..).mpr he,(memStar ..).mpr hf⟩
    intro i j eq
    by_contra ne
    exact hc (.inr i) (.inr j) ⟨fun e => ne (Sum.inr.inj e),none,by simp [star],by simp [star]⟩ eq
  rintro ⟨safe,inj⟩ e f ⟨ne,v,he,hf⟩
  cases v with
  | some v => exact safe v e f ((memStar ..).mp he) ((memStar ..).mp hf) ne
  | none =>
    cases e <;> cases f <;> simp [star,Sym2.mem_map] at he hf
    exact fun eq => ne (congrArg Sum.inr (inj eq))

def Fits (h : D → Sym2 W) (w : I → W) (port : I → ℕ) (c : D → ℕ) :=
  Proper h c ∧
  (∀ i j, i ≠ j → w i = w j → port i ≠ port j) ∧
    ∀ i d, w i ∈ h d → port i ≠ c d

theorem properJoin {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {a : E ⊕ I → ℕ} {b : D → ℕ} (safe : Safe g o a)
    (ok : Fits h w (fun i => a (.inr i)) b) :
    Proper (join g o h w) (Sum.elim a b) := by
  rintro e f ⟨ne,v,he,hf⟩
  cases v with
  | inl v =>
    cases e <;> cases f
    · exact safe v _ _ ((memJoin ..).mp he) ((memJoin ..).mp hf)
        (fun eq => ne (congrArg Sum.inl eq))
    · simp [join,Sym2.mem_map] at hf
    · simp [join,Sym2.mem_map] at he
    · simp [join,Sym2.mem_map] at he
  | inr v =>
    rcases e with (e|i)|d <;> rcases f with (f|j)|t <;>
      simp [join,Sym2.mem_map] at he hf
    · exact ok.2.1 i j (fun e => ne (by rw [e])) (he.symm.trans hf)
    · exact ok.2.2 i t (he ▸ hf)
    · exact Ne.symm (ok.2.2 j d (hf ▸ he))
    exact ok.1 d t ⟨fun e => ne (congrArg Sum.inr e),v,he,hf⟩

theorem ordinaryStar {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s)
    (inj : Function.Injective fun i => s (.inl (.inr i))) :
    Proper (star g o) (fun e => s (.inl e)) := by
  apply properStar.mpr
  refine ⟨?_,inj⟩
  intro v e f he hf ne
  exact hr _ _ ⟨fun eq => ne (Sum.inl.inj eq),Sum.inl v,(memJoin ..).mpr he,(memJoin ..).mpr hf⟩

#print axioms properJoin
#print axioms ordinaryStar

variable [Fintype E] [Fintype I] {g : E → Sym2 V} {o : I → V} {k r : ℕ}

def outerEdges (g : E → Sym2 V) (o : I → V) (v : V) : Finset (E ⊕ I) :=
  univ.filter (atOuter g o v)

theorem outsideBound {c : E ⊕ I → ℕ} (safe : Safe g o c)
    (bd : ∀ e, c e < k) (v : V) : (outerEdges g o v).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn c
  · intro e _
    exact mem_range.mpr (bd e)
  intro e he f hf eq
  by_contra ne
  exact safe v e f (mem_filter.mp he).2 (mem_filter.mp hf).2 ne eq

/-- Recolour any specified port edges, preserving all outside constraints
and the values at all other edges. There is no restriction at the hub. -/
theorem repair {c : E ⊕ I → ℕ} (safe : Safe g o c) (P : I → Finset ℕ)
    (enough : ∀ i, (outerEdges g o (o i)).card ≤ (P i).card) (S : Finset I) :
    ∃ b : E ⊕ I → ℕ, Safe g o b ∧ (∀ e, b (.inl e) = c (.inl e)) ∧
      (∀ i ∉ S, b (.inr i) = c (.inr i)) ∧ ∀ i ∈ S, b (.inr i) ∈ P i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨c,safe,fun _ => rfl,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,sa,ea,ka,la⟩ := ih
    let A := outerEdges g o (o i)
    have mem : Sum.inr i ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have small : ((A.erase (.inr i)).image a).card < (P i).card :=
      card_image_le.trans_lt ((card_lt_card (erase_ssubset mem)).trans_le (enough i))
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card small
    have diff (f : E ⊕ I) (hf : atOuter g o (o i) f) (ne : f ≠ .inr i) : a f ≠ x :=
      fun eq => nx (mem_image.mpr ⟨f,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,eq⟩)
    refine ⟨Function.update a (.inr i) x,?_,?_,?_,?_⟩
    · intro v e f he hf ne
      by_cases ie : e = .inr i
      · subst e
        change v = o i at he
        subst v
        rw [Function.update_self,Function.update_of_ne ne.symm]
        exact Ne.symm (diff _ hf ne.symm)
      by_cases iff' : f = .inr i
      · subst f
        change v = o i at hf
        subst v
        rw [Function.update_self,Function.update_of_ne ie]
        exact diff _ he ie
      rw [Function.update_of_ne ie,Function.update_of_ne iff']
      exact sa v e f he hf ne
    · intro e
      rw [Function.update_of_ne (by simp),ea]
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne (by simpa using hj.1),ka j hj.2]
    intro j hj
    by_cases eq : j = i
    · subst j
      simpa using hx
    rw [Function.update_of_ne (by simpa using eq)]
    exact la j ((mem_insert.mp hj).resolve_left eq)

def score (S : I → Finset ℕ) (x : I → ℕ) : ℕ :=
  ((univ.filter fun i => x i ∈ S i).image x).card

omit [Fintype E] in
theorem keeps {S : I → Finset ℕ} {F : Finset ℕ} {a b : I → ℕ}
    (inj : Function.Injective a) (mem : ∀ i, a i ∈ S i ∪ F)
    (fix : ∀ i, a i ∉ F → b i = a i) :
    Fintype.card I - F.card ≤ score S b := by
  have small : (univ.image a) \ F ⊆ (univ.filter fun i => b i ∈ S i).image b := by
    intro x hx
    obtain ⟨hi,nx⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(fix i nx).symm ▸
      (mem_union.mp (mem i)).resolve_right nx⟩,fix i nx⟩
  have bd := card_le_card_sdiff_add_card (s := univ.image a) (t := F)
  rw [card_image_of_injective _ inj,card_univ] at bd
  exact (Nat.sub_le_iff_le_add.mpr bd).trans (card_le_card small)

#print axioms repair
#print axioms keeps

/-- Only an internal condition. The order of colours and the outside
graph play no role in this test. -/
def Extends (h : D → Sym2 W) (w : I → W) (P : I → Finset ℕ) (J : D → Finset ℕ)
    (S : I → Finset ℕ) (r : ℕ) : Prop :=
  ∀ x : I → ℕ, (∀ i, x i ∈ P i) → r ≤ score S x →
    ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d

variable {h : D → Sym2 W} {w : I → W} {L : E → Finset ℕ}
  {P S : I → Finset ℕ} {J : D → Finset ℕ} {F : Finset ℕ}

/-- The contracted graph has the original outside edges and one star.
A colouring of it can be lifted even when outside ends coincide. -/
theorem liftSolution
    (inside : Extends h w P J S r) (sub : ∀ i, S i ⊆ P i)
    (bound : r ≤ Fintype.card I - F.card)
    (cap : ∀ i, (outerEdges g o (o i)).card ≤ (P i).card)
    {a : E ⊕ I → ℕ} (ha : Proper (star g o) a)
    (listed : ∀ e, a e ∈ Sum.elim L (fun i => S i ∪ F) e) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨safe,inj⟩ := properStar.mp ha
  let T := univ.filter (fun i => a (.inr i) ∈ F)
  obtain ⟨b,sb,eq,keep,ok⟩ := repair safe P cap T
  have old (i) (hn : a (.inr i) ∉ F) : b (.inr i) = a (.inr i) :=
    keep i (fun hi => hn (mem_filter.mp hi).2)
  have selected : r ≤ score S (fun i => b (.inr i)) :=
    bound.trans (keeps inj (fun i => listed (.inr i)) old)
  have inP (i) : b (.inr i) ∈ P i := by
    by_cases hf : a (.inr i) ∈ F
    · exact ok i (mem_filter.mpr ⟨mem_univ _,hf⟩)
    rw [old i hf]
    apply sub i
    exact (mem_union.mp (show a (.inr i) ∈ S i ∪ F from listed (.inr i))).resolve_right hf
  obtain ⟨y,fit,inJ⟩ := inside _ inP selected
  refine ⟨Sum.elim b y,properJoin sb fit,?_⟩
  rintro ((e|i)|d)
  · change b (.inl e) ∈ L e
    rw [eq]
    exact listed (.inl e)
  · exact inP i
  exact inJ d

omit [Fintype E] in
theorem fillers (S : I → Finset ℕ) (n : ℕ) :
    ∃ F : Finset ℕ, F.card = n ∧ ∀ i, Disjoint (S i) F := by
  let A := univ.biUnion S
  have inf : (Set.univ \ (↑A : Set ℕ)).Infinite := Set.infinite_univ.sdiff A.finite_toSet
  obtain ⟨F,sub,sz⟩ := inf.exists_subset_card_eq n
  refine ⟨F,sz,fun i => disjoint_left.mpr ?_⟩
  intro c hi hf
  exact (sub hf).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

def Smaller (k m : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < m →
    ∀ (g : E → Sym2 V), (∀ e, ¬(g e).IsDiag) →
    ∀ (s : E → ℕ), Proper g s → (∀ e, s e < k) →
    ∀ T : E → Finset ℕ, (∀ e, k ≤ (T e).card) →
      ∃ a, Proper g a ∧ ∀ e, a e ∈ T e

/-- Only the contracted graph uses the smaller-instance hypothesis.
There is no induction hypothesis about the choice of the port sublists. -/
theorem strict [Fintype D] [Nonempty D]
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (inside : Extends h w P J S r) (sub : ∀ i, S i ⊆ P i)
    (rr : r ≤ Fintype.card I) (size : ∀ i, k ≤ (S i).card + (Fintype.card I - r)) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨T,sz,dj⟩ := fillers S (Fintype.card I - r)
  have fewer : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ I) ⊕ D) := by
    simp only [Fintype.card_sum]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have hstar := ordinaryStar hr inj
  have bstar (e : E ⊕ I) : s (.inl e) < k := bd _
  have big : ∀ e, k ≤ (Sum.elim L (fun i => S i ∪ T) e).card := by
    rintro (e|i)
    · exact large e
    change k ≤ (S i ∪ T).card
    rw [card_union_of_disjoint (dj _),sz]
    exact size i
  obtain ⟨a,ha,listed⟩ := smaller _ _ fewer _ (loopFree o nl) _ hstar bstar _ big
  apply liftSolution inside sub _ _ ha listed
  · omega
  intro i
  exact (outsideBound (properStar.mp hstar).1 bstar _).trans (ports i)

#print axioms liftSolution
#print axioms strict

end
end LECC.Ports

-- Source: LECC_PORT_TRANSFER.lean
/-!
# Static port transfer for list edge colouring

A row in this file is a single vertex with one edge to each column.
The first lifting result assumes a separate extension theorem for the
remaining rows. It calls LECC.Ports.strict on one smaller graph.
The remaining sections prove the simultaneous bank switch and the
single-bundle request theorem directly from the smaller-graph hypothesis.
-/

open Finset LECC.Ports LECC.General
open scoped Classical

namespace LECC.PortTransfer

variable {I : Type} [Fintype I] {k : ℕ} {A P : I → Finset ℕ} {x a : I → ℕ}

def SDR (A : I → Finset ℕ) (x y : I → ℕ) : Prop :=
  Function.Injective y ∧ ∀ i, y i ∈ A i ∧ y i ≠ x i

/-- For some position h the other positions have distinct colours, and
the special row avoids the colour at h entirely. -/
def Ready (x y : I → ℕ) : Prop :=
  Function.Injective x ∨ ∃ h, (∀ i j, i ≠ h → j ≠ h → x i = x j → i = j) ∧
    ∀ i, y i ≠ x h

omit [Fintype I] in
private theorem eraseBound (T : Finset ℕ) (c : ℕ) :
    T.card - 1 ≤ (T.erase c).card := by
  by_cases hc : c ∈ T
  · rw [card_erase_of_mem hc]
  rw [erase_eq_of_notMem hc]
  omega

/-- Hall failure is exactly the common core obstruction in the forward
direction used here. -/
theorem commonCore (count : Fintype.card I = k) (size : ∀ i, (A i).card = k)
    (no : ¬ ∃ y, SDR A x y) :
    ∃ W : Finset ℕ, W.card = k - 1 ∧ ∀ i, x i ∉ W ∧ A i = insert (x i) W := by
  let T := fun i => (A i).erase (x i)
  have fail : ¬ ∀ D : Finset I, D.card ≤ (D.biUnion T).card := by
    intro hall
    obtain ⟨y,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    exact no ⟨y,inj,fun i => (mem_erase.mp (mem i)).symm⟩
  obtain ⟨D,bad⟩ := not_forall.mp fail
  have lt := Nat.lt_of_not_ge bad
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  have lb (i : I) : k - 1 ≤ (T i).card := by
    rw [← size i]
    exact eraseBound _ _
  have lo := (lb j).trans (card_le_card (subset_biUnion_of_mem T hj))
  have hi := card_le_univ D
  have eq : D = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  refine ⟨D.biUnion T,by omega,fun i => ?_⟩
  have sub := subset_biUnion_of_mem T (show i ∈ D by rw [eq]; exact mem_univ _)
  have same : T i = D.biUnion T := eq_of_subset_of_card_le sub (by have := lb i; omega)
  have hx : x i ∈ A i := by
    by_contra hx
    have full : T i = A i := erase_eq_of_notMem hx
    have big := card_le_card sub
    rw [full,size] at big
    omega
  rw [← same]
  exact ⟨notMem_erase _ _,(insert_erase hx).symm⟩

private theorem almostAll (count : Fintype.card I = k) (hk : 3 ≤ k)
    {S : I → Finset ℕ} (hit : k - 1 ≤ score S x) :
    ∃ h, (∀ i, i ≠ h → x i ∈ S i) ∧
      ∀ i j, i ≠ h → j ≠ h → x i = x j → i = j := by
  let D := univ.filter fun i => x i ∈ S i
  change k - 1 ≤ (D.image x).card at hit
  have select (h : I) (inD : univ.erase h ⊆ D)
      (high : k - 1 ≤ ((univ.erase h).image x).card) :
      (∀ i, i ≠ h → x i ∈ S i) ∧
      ∀ i j, i ≠ h → j ≠ h → x i = x j → i = j := by
    have inj : Set.InjOn x (↑(univ.erase h) : Set I) := by
      apply card_image_iff.mp
      exact Nat.le_antisymm card_image_le (by rw [card_erase_of_mem (mem_univ _),card_univ,count]; exact high)
    have mem (i) (hi : i ≠ h) : i ∈ univ.erase h := mem_erase.mpr ⟨hi,mem_univ _⟩
    exact ⟨fun i hi => (mem_filter.mp (inD (mem i hi))).2,
      fun i j hi hj eq => inj (mem i hi) (mem j hj) eq⟩
  by_cases all : D = univ
  · rw [all] at hit
    by_cases hx : Function.Injective x
    · obtain ⟨h,_⟩ := card_pos.mp (show 0 < (univ : Finset I).card by rw [card_univ,count]; omega)
      exact ⟨h,fun i _ => (mem_filter.mp (show i ∈ D by rw [all]; exact mem_univ _)).2,
        fun _ _ _ _ e => hx e⟩
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨h,j,eq,ne⟩ := hx
    have sub : univ.image x ⊆ (univ.erase h).image x := by
      intro t ht
      obtain ⟨i,mi,rfl⟩ := mem_image.mp ht
      by_cases e : i = h
      · subst i
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq.symm⟩
      exact mem_image.mpr ⟨i,mem_erase.mpr ⟨e,mi⟩,rfl⟩
    exact ⟨h,select h (by rw [all]; exact subset_univ _) (hit.trans (card_le_card sub))⟩
  obtain ⟨h,_,miss⟩ := exists_mem_notMem_of_card_lt_card (show D.card < (univ : Finset I).card by
    rw [card_univ]; exact (card_lt_iff_ne_univ _).mpr all)
  have sub : D ⊆ univ.erase h := fun i hi =>
    mem_erase.mpr ⟨fun e => miss (e ▸ hi),mem_univ _⟩
  have eq : D = univ.erase h := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ _),card_univ,count]; exact hit.trans card_image_le)
  exact ⟨h,select h eq.ge (eq ▸ hit)⟩

/-- In the exceptional family the distinct private entries fill the row.
Only the one private entry, if any, equal to x h needs a repair. -/
theorem privateRepair (count : Fintype.card I = k) (hk : 3 ≤ k)
    {W : Finset ℕ} (sz : W.card = k - 1) (inj : Function.Injective a)
    (data : ∀ i, a i ∉ W ∧ A i = insert (a i) W)
    {S : I → Finset ℕ} (avoid : ∀ i, a i ∉ S i)
    (hit : k - 1 ≤ score S x) : ∃ y, SDR A x y ∧ Ready x y := by
  obtain ⟨h,ok,diff⟩ := almostAll count hk hit
  have good (i) (ne : a i ≠ x h) : a i ∈ A i ∧ a i ≠ x i := by
    refine ⟨by rw [(data i).2]; exact mem_insert_self ..,?_⟩
    by_cases eq : i = h
    · rw [eq] at ne ⊢; exact ne
    exact fun e => avoid i (e.symm ▸ ok i eq)
  by_cases coll : ∃ j, a j = x h
  · obtain ⟨j,eq⟩ := coll
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (W.erase (x j)).card by
      have := eraseBound W (x j); omega)
    obtain ⟨nt,tw⟩ := mem_erase.mp mt
    have other (i : I) (hi : i ≠ j) : a i ≠ x h := fun e => hi (inj (e.trans eq.symm))
    let y := Function.update a j t
    have yn (i) (hi : i ≠ j) : y i = a i := Function.update_of_ne hi ..
    have yj : y j = t := Function.update_self ..
    refine ⟨y,⟨?_,?_⟩,Or.inr ⟨h,diff,?_⟩⟩
    · intro i l e
      by_cases hi : i = j
      · subst i
        by_contra hl
        rw [yj,yn l (Ne.symm hl)] at e
        exact (data l).1 (e ▸ tw)
      by_cases hl : l = j
      · subst l
        rw [yj,yn i hi] at e
        exact False.elim ((data i).1 (e.symm ▸ tw))
      rw [yn i hi,yn l hl] at e
      exact inj e
    · intro i
      by_cases hi : i = j
      · subst i; rw [yj,(data j).2]; exact ⟨mem_insert_of_mem tw,nt⟩
      rw [yn i hi]; exact good i (other i hi)
    intro i
    by_cases hi : i = j
    · subst i; rw [yj,← eq]; exact fun e => (data j).1 (e ▸ tw)
    rw [yn i hi]; exact other i hi
  have all (i : I) : a i ≠ x h := fun e => coll ⟨i,e⟩
  exact ⟨a,⟨inj,fun i => good i (all i)⟩,Or.inr ⟨h,diff,all⟩⟩

/-- Choose a threshold and all sublists before seeing the outside solution. -/
theorem chooseThreshold (count : Fintype.card I = k) (hk : 3 ≤ k)
    (size : ∀ i, (A i).card = k) (ports : ∀ i, k ≤ (P i).card) :
    ∃ (r : ℕ) (S : I → Finset ℕ), (r = k ∨ r = k - 1) ∧
      (∀ i, S i ⊆ P i) ∧ (∀ i, r ≤ (S i).card) ∧
      ∀ x, r ≤ score S x → ∃ y, SDR A x y ∧ Ready x y := by
  by_cases bad : ∃ a : I → ℕ, Function.Injective a ∧ ¬ ∃ y, SDR A a y
  · obtain ⟨a,inj,no⟩ := bad
    obtain ⟨W,sz,data⟩ := commonCore count size no
    refine ⟨k-1,fun i => (P i).erase (a i),Or.inr rfl,fun _ => erase_subset ..,?_,
      fun _ hit => privateRepair (S := fun i => (P i).erase (a i)) count hk sz inj data
        (fun _ => notMem_erase _ _) hit⟩
    intro i
    exact (Nat.sub_le_sub_right (ports i) 1).trans (eraseBound _ _)
  refine ⟨k,P,Or.inl rfl,fun _ => Finset.Subset.refl _,ports,?_⟩
  intro x hit
  have inj : Function.Injective x := by
    have sub : (univ.filter fun i => x i ∈ P i).image x ⊆ univ.image x :=
      image_subset_image (filter_subset ..)
    have hi : k ≤ (univ.image x).card := hit.trans (card_le_card sub)
    have eq : (univ.image x).card = (univ : Finset I).card :=
      Nat.le_antisymm card_image_le (by rw [card_univ,count]; exact hi)
    exact fun i j e => (card_image_iff.mp eq) (mem_univ i) (mem_univ j) e
  obtain ⟨y,sd⟩ := Classical.byContradiction fun no => bad ⟨x,inj,no⟩
  exact ⟨y,sd,Or.inl inj⟩

/-- The graph-level step leaves the extension of the remaining rows explicit.
In particular, this is not a proof of the full conjecture. -/
theorem strictWithRow {V W E D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {L : E → Finset ℕ} {J : D → Finset ℕ}
    (count : Fintype.card I = k) (hk : 3 ≤ k)
    (size : ∀ i, (A i).card = k)
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (finish : ∀ x y, (∀ i, x i ∈ P i) → SDR A x y → Ready x y →
      ∃ z : D → ℕ, Fits h w x z ∧ ∀ d, z d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨r,S,rr,sub,sz,ok⟩ := chooseThreshold count hk size ports
  have inside : Extends h w P J S r := by
    intro x xp hit
    obtain ⟨y,sd,avail⟩ := ok x hit
    exact finish x y xp sd avail
  apply LECC.Ports.strict smaller nl hr bd inj large ports inside sub
  · omega
  intro i
  have := sz i
  omega

#print axioms commonCore
#print axioms privateRepair
#print axioms chooseThreshold
#print axioms strictWithRow

section Simultaneous

variable {V W B E D : Type}
variable {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W} {group : I → B}

/-- Contract only the internal pieces. Each group of ports has its own centre. -/
def centres (g : E → Sym2 V) (o : I → V) (group : I → B) : E ⊕ I → Sym2 (V ⊕ B)
  | .inl e => (g e).map Sum.inl
  | .inr i => s(Sum.inl (o i),Sum.inr (group i))

omit [Fintype I] in
theorem properCentres {c : E ⊕ I → ℕ} :
    Proper (centres g o group) c ↔ Safe g o c ∧
      ∀ i j, i ≠ j → group i = group j → c (.inr i) ≠ c (.inr j) := by
  have mem (v : V) (e : E ⊕ I) :
      Sum.inl v ∈ centres g o group e ↔ atOuter g o v e := by
    cases e <;> simp [centres,atOuter,Sym2.mem_map]
  constructor
  · intro hc
    refine ⟨fun v e f he hf ne => hc e f ⟨ne,Sum.inl v,(mem ..).mpr he,(mem ..).mpr hf⟩,?_⟩
    intro i j ne eq
    exact hc _ _ ⟨fun e => ne (Sum.inr.inj e),Sum.inr (group i),
      by simp [centres],by simp [centres,eq]⟩
  rintro ⟨sf,inside⟩ e f ⟨ne,v,he,hf⟩
  cases v with
  | inl v => exact sf v e f ((mem ..).mp he) ((mem ..).mp hf) ne
  | inr b =>
    cases e <;> cases f <;> simp [centres,Sym2.mem_map] at he hf
    exact inside _ _ (fun eq => ne (congrArg Sum.inr eq)) (he.symm.trans hf)

omit [Fintype I] in
/-- The cut may contain undeleted edges, provided that the permutation fixes
their ordinary colours. All ends in the same group lie on opposite banks and
have the same old ordinary colour, which the permutation moves. -/
theorem switchBank {s : E ⊕ I → ℕ} (safe : Safe g o s) (bd : ∀ e, s e < k)
    (side : V → Prop) (σ : ℕ ≃ ℕ) (lim : ∀ a, a < k → σ a < k)
    (cross : ∀ e v v', v ∈ g e → v' ∈ g e → side v → ¬side v' →
      σ (s (.inl e)) = s (.inl e))
    (move : ∀ i j, i ≠ j → group i = group j →
      (side (o i) ↔ ¬side (o j)) ∧ s (.inr i) = s (.inr j) ∧
      σ (s (.inr i)) ≠ s (.inr i)) :
    ∃ b, Proper (centres g o group) b ∧ ∀ e, b e < k := by
  let b := fun e => if ∃ v, atOuter g o v e ∧ side v then σ (s e) else s e
  have atv (v : V) (e : E ⊕ I) (inc : atOuter g o v e) :
      b e = if side v then σ (s e) else s e := by
    by_cases hs : side v
    · exact (ite_eq_left (show ∃ u, atOuter g o u e ∧ side u from ⟨v,inc,hs⟩)).trans
        (ite_eq_left hs).symm
    rw [ite_eq_right hs]
    unfold b
    split
    next hsome =>
      obtain ⟨u,mu,su⟩ := hsome
      cases e with
      | inl e => exact cross e u v mu inc su hs
      | inr i =>
        change u = o i at mu
        change v = o i at inc
        exact False.elim (hs ((mu.trans inc.symm) ▸ su))
    next => rfl
  refine ⟨b,properCentres.mpr ⟨?_,?_⟩,?_⟩
  · intro v e f he hf ne
    rw [atv v e he,atv v f hf]
    split
    · exact fun eq => safe v e f he hf ne (σ.injective eq)
    exact safe v e f he hf ne
  · intro i j ne eq
    obtain ⟨opp,same,moved⟩ := move i j ne eq
    rw [atv (o i) (.inr i) rfl,atv (o j) (.inr j) rfl,← same]
    by_cases hj : side (o j)
    · rw [ite_eq_right (fun hi => (opp.mp hi) hj),ite_eq_left hj]; exact moved.symm
    rw [ite_eq_left (opp.mpr hj),ite_eq_right hj]; exact moved
  intro e
  unfold b
  split
  · exact lim _ (bd e)
  exact bd e

/-- Section 8.2. The inner hypothesis is joint and word-wise. It is met by
disjoint pieces which each allow every pair of distinct colours. -/
theorem strictCut [Fintype E] [Fintype D] [Nonempty D]
    {L : E → Finset ℕ} {J : D → Finset ℕ}
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : E ⊕ I → ℕ} (sf : Safe g o s) (bd : ∀ e, s e < k)
    (side : V → Prop) (σ : ℕ ≃ ℕ) (lim : ∀ a, a < k → σ a < k)
    (cross : ∀ e v v', v ∈ g e → v' ∈ g e → side v → ¬side v' →
      σ (s (.inl e)) = s (.inl e))
    (move : ∀ i j, i ≠ j → group i = group j →
      (side (o i) ↔ ¬side (o j)) ∧ s (.inr i) = s (.inr j) ∧
      σ (s (.inr i)) ≠ s (.inr i))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (extend : ∀ x : I → ℕ, (∀ i, x i ∈ P i) →
      (∀ i j, i ≠ j → group i = group j → x i ≠ x j) →
      ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧ ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨b,good,small⟩ := switchBank sf bd side σ lim cross move
  have no : ∀ e, ¬(centres g o group e).IsDiag := by
    rintro (e|i)
    · exact fun eq => nl e ((Sym2.isDiag_map (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ B))).mp eq)
    simp [centres]
  have few : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ I) ⊕ D) := by
    rw [Fintype.card_sum (α := E ⊕ I)]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have long : ∀ e, k ≤ (Sum.elim L P e).card := by
    rintro (e|i)
    · exact large e
    exact ports i
  obtain ⟨a,ha,listed⟩ := smaller _ _ few _ no _ good small _ long
  obtain ⟨out,sep⟩ := properCentres.mp ha
  obtain ⟨y,fit,mem⟩ := extend (fun i => a (.inr i)) (fun i => listed (.inr i)) sep
  refine ⟨Sum.elim a y,properJoin out fit,?_⟩
  rintro (e|d)
  · exact listed e
  exact mem d

#print axioms switchBank
#print axioms strictCut
end Simultaneous


section Bundle

variable {V E : Type} {g : E → Sym2 V} {u v : V} {L : E → Finset ℕ}
  {s : E → ℕ} {m j : ℕ}

def Free (g : E → Sym2 V) (c : E → ℕ) (u : V) (x : ℕ) : Prop :=
  ∀ e, u ∈ g e → c e ≠ x

/-- A real auxiliary graph: two new vertices, two port edges and k-1
parallel edges. Equal ordinary rows are required only at these two ports. -/
theorem oneBundle [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    {P Q W : Finset ℕ} (p : P.card = k) (q : Q.card = k) (w : W.card = k) :
    ∃ (c : E → ℕ) (x y : ℕ), Proper g c ∧ (∀ e, c e ∈ L e) ∧
      x ∈ P ∧ y ∈ Q ∧ Free g c u x ∧ Free g c v y ∧ (x ∈ W → y ∈ W → x = y) := by
  let Z := (range k).erase j
  have cz : Z.card = k - 1 := by
    rw [show Z = (range k).erase j from rfl,card_erase_of_mem (mem_range.mpr hj),card_range]
  let o : Bool → V := fun i => if i then v else u
  let h : ↥Z → Sym2 Bool := fun _ => s(false,true)
  let T : Bool → Finset ℕ := fun i => if i then Q else P
  let a : E ⊕ Bool → ℕ := Sum.elim s (fun _ => j)
  have safe : Safe g o a := by
    rintro r (e|i) (f|l) he hf diff
    · exact ordinary e f ⟨fun eq => diff (congrArg Sum.inl eq),r,he,hf⟩
    · change r = o l at hf
      subst r
      cases l
      · exact mu e he
      exact mv e he
    · change r = o i at he
      subst r
      cases i
      · exact Ne.symm (mu f hf)
      exact Ne.symm (mv f hf)
    change r = o i at he
    change r = o l at hf
    have eq := he.symm.trans hf
    cases i <;> cases l <;> simp [o,ne,Ne.symm ne] at eq diff
  have fit : Fits h id (fun _ => j) (fun d => d.val) := by
    refine ⟨fun d f adj eq => adj.1 (Subtype.ext eq),
      fun _ _ diff eq => False.elim (diff eq),?_⟩
    exact fun _ d _ => Ne.symm (mem_erase.mp d.property).1
  have loop : ∀ e, ¬(join g o h id e).IsDiag := by
    rintro ((e|i)|d)
    · exact fun eq => nl e ((Sym2.isDiag_map (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ Bool))).mp eq)
    · simp [join]
    simp [join,h]
  have fewer : Fintype.card ((E ⊕ Bool) ⊕ ↥Z) < m := by
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_coe,cz]
    omega
  have bd : ∀ e, (Sum.elim a (fun d : ↥Z => d.val)) e < k := by
    rintro ((e|i)|d)
    · exact lim e
    · exact hj
    exact mem_range.mp (mem_erase.mp d.property).2
  have large : ∀ e, k ≤ (Sum.elim (Sum.elim L T) (fun _ : ↥Z => W) e).card := by
    rintro ((e|i)|d)
    · exact len e
    · cases i
      · exact p.ge
      exact q.ge
    exact w.ge
  have ord : Proper (join g o h id) (Sum.elim a fun d : ↥Z => d.val) :=
    properJoin safe fit
  obtain ⟨b,good,lis⟩ := smaller _ _ fewer _ loop _ ord bd _ large
  let x := b (.inl (.inr false))
  let y := b (.inl (.inr true))
  refine ⟨fun e => b (.inl (.inl e)),x,y,?_,fun e => lis (.inl (.inl e)),
    lis (.inl (.inr false)),lis (.inl (.inr true)),?_,?_,?_⟩
  · rintro e f ⟨ef,r,he,hf⟩
    exact good _ _ ⟨fun eq => ef (Sum.inl.inj (Sum.inl.inj eq)),Sum.inl r,
      (memJoin ..).mpr he,(memJoin ..).mpr hf⟩
  · intro e he
    exact good _ _ ⟨by simp,Sum.inl u,(memJoin ..).mpr he,(memJoin ..).mpr rfl⟩
  · intro e he
    exact good _ _ ⟨by simp,Sum.inl v,(memJoin ..).mpr he,(memJoin ..).mpr rfl⟩
  intro hx hy
  by_contra diff
  let f := fun d : ↥Z => b (.inr d)
  have inj : Function.Injective f := by
    intro d e eq
    by_contra dne
    exact good (.inr d) (.inr e)
      ⟨fun z => dne (Sum.inr.inj z),Sum.inr false,by simp [join,h],by simp [join,h]⟩ eq
  have sub : univ.image f ⊆ (W.erase x).erase y := by
    intro r hr
    obtain ⟨d,_,rfl⟩ := mem_image.mp hr
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,lis (.inr d)⟩⟩
    · exact good (.inr d) (.inl (.inr true))
        ⟨by simp,Sum.inr true,by simp [join,h],by simp [join]⟩
    exact good (.inr d) (.inl (.inr false))
      ⟨by simp,Sum.inr false,by simp [join,h],by simp [join]⟩
  have yx : y ∈ W.erase x := mem_erase.mpr ⟨Ne.symm diff,hy⟩
  have lower := card_pos.mpr (show (W.erase x).Nonempty from ⟨y,yx⟩)
  rw [card_erase_of_mem hx,w] at lower
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,cz,
    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm diff,hy⟩),card_erase_of_mem hx,w] at cnt
  omega

#print axioms oneBundle


private theorem fresh (S : Finset ℕ) (r : ℕ) :
    ∃ T : Finset ℕ, T.card = r ∧ Disjoint S T := by
  obtain ⟨T,h,d⟩ := fillers (fun _ : Unit => S) r
  exact ⟨T,h,d ()⟩

/-- A disjunction of k requests. A and B are allowed to intersect. -/
theorem requests [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    {A B D : Finset ℕ} (ad : Disjoint A D) (bd : Disjoint B D)
    (total : A.card + B.card + D.card = k) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧
     ((∃ x ∈ A, Free g c u x) ∨ (∃ y ∈ B, Free g c v y) ∨
      ∃ z ∈ D, Free g c u z ∧ Free g c v z) := by
  obtain ⟨X,hx,dx⟩ := fresh (B ∪ D) A.card
  obtain ⟨Y,hy,dy⟩ := fresh ((A ∪ D) ∪ (D ∪ X)) B.card
  have hdy := disjoint_union_left.mp dy
  have dX := (disjoint_union_left.mp dx).2
  have e : Disjoint X Y := (disjoint_union_left.mp hdy.2).2
  have p : ((A ∪ D) ∪ Y).card = k := by
    rw [card_union_of_disjoint hdy.1,card_union_of_disjoint ad,hy]; omega
  have q : ((B ∪ D) ∪ X).card = k := by
    rw [card_union_of_disjoint dx,card_union_of_disjoint bd,hx]; omega
  have w : ((D ∪ X) ∪ Y).card = k := by
    rw [card_union_of_disjoint hdy.2,card_union_of_disjoint dX,hy,hx]; omega
  obtain ⟨c,x,y,hc,lc,mx,my,fx,fy,eq⟩ :=
    oneBundle smaller room nl ordinary lim ne hj mu mv len p q w
  refine ⟨c,hc,lc,?_⟩
  by_cases ax : x ∈ A
  · exact Or.inl ⟨x,ax,fx⟩
  by_cases by' : y ∈ B
  · exact Or.inr (Or.inl ⟨y,by',fy⟩)
  have xp : x ∈ D ∨ x ∈ Y := by
    rcases mem_union.mp mx with t|t
    · exact Or.inl ((mem_union.mp t).resolve_left ax)
    exact Or.inr t
  have yp : y ∈ D ∨ y ∈ X := by
    rcases mem_union.mp my with t|t
    · exact Or.inl ((mem_union.mp t).resolve_left by')
    exact Or.inr t
  have same := eq (Or.elim xp (fun h => mem_union_left _ (mem_union_left _ h))
    (fun h => mem_union_right _ h)) (mem_union_left _ (mem_union.mpr yp))
  subst y
  exact Or.inr (Or.inr ⟨x,xp.resolve_right (fun t =>
    disjoint_left.mp e (yp.resolve_left (fun d => disjoint_left.mp hdy.2
      (mem_union_left _ d) t)) t),fx,fy⟩)

#print axioms requests

/-- F and G are sets of colours occupied at u and v respectively in all
solutions. Every colour in Z is occupied at u or v in every solution. -/
theorem occupiedBound [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    (F G Z : Finset ℕ) (sz : F ∪ G ⊆ Z)
    (occ : ∀ c, Proper g c → (∀ e, c e ∈ L e) →
      (∀ x ∈ F, ¬ Free g c u x) ∧ (∀ y ∈ G, ¬ Free g c v y) ∧
        (∀ z ∈ Z, ¬ (Free g c u z ∧ Free g c v z))) :
    Z.card + (F ∩ G).card < k := by
  by_contra! big
  have un := card_union_add_card_inter F G
  have diff := card_sdiff_add_card_eq_card sz
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (show min F.card k ≤ F.card from min_le_left ..)
  obtain ⟨B,sb,cb⟩ := exists_subset_card_eq
    (show min G.card (k - A.card) ≤ G.card from min_le_left ..)
  obtain ⟨D,sd,cd⟩ := exists_subset_card_eq
    (show k - A.card - B.card ≤ (Z \ (F ∪ G)).card by omega)
  have ad : Disjoint A D := disjoint_left.mpr fun _ ma md =>
    (mem_sdiff.mp (sd md)).2 (mem_union_left _ (sa ma))
  have bd : Disjoint B D := disjoint_left.mpr fun _ mb md =>
    (mem_sdiff.mp (sd md)).2 (mem_union_right _ (sb mb))
  obtain ⟨c,pr,ls,one⟩ := requests smaller room nl ordinary lim ne hj mu mv len ad bd (by omega)
  obtain ⟨ou,ov,oz⟩ := occ c pr ls
  rcases one with ⟨x,ax,fx⟩|⟨y,by',fy⟩|⟨z,dz,both⟩
  · exact ou _ (sa ax) fx
  · exact ov _ (sb by') fy
  exact oz _ (mem_sdiff.mp (sd dz)).1 both

#print axioms occupiedBound
end Bundle
end LECC.PortTransfer
```
