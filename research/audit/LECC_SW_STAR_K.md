# 一般 $k$ 的满度根邻点重接与严格缩图

2027-01-01 · SW_STAR_K · 原任务 [$U_k$ 的定义](LECC_D4_DEPENDENCIES_2026-12-30.md#root) · [此前的上限](LECC_ROOT_DESCENT.md#limit) · [小图权限](LECC_SW_ROOT_LEAN.md)

**结论。** 设在一份最少实边的 $U_k$ 坏例中，根 $p$ 有 $d\ge2$ 条臂，$t=k-d$。下面三类构型不可能出现。外端指根的邻点，满度指在原图度为 $k$。所选外端必须互异且全部满度，每点恰一条根臂，所选点之间无边。把所选 $m$ 点的其余实边排成 $k-1$ 列，每列每点一条。**公共列**要求这一列所有实边的远端相同且列表相同。列与列之间允许远端重复、列表不同。至多指定一列为**私有列**时，该列远端和列表可逐边任意。

| 选取范围 | 排列与短表条件 | 在何图调用少边权限 |
|---|---|---|
| 全部 $d$ 点 | 全部公共列，短表不全相同 | 少 $d$ 边的重接图 |
| 全部 $d$ 点 | 短表相同，$t=1$，允许一列私有。或短表相同、全部公共列且 $d>(t-1)^2$ | 通常从少 $d+1$ 边的图钉住一个真色。更一般条件见定理 2 |
| 只选 $m=d-1\ge3$ 点 | 所选点全部公共列，所选短表并集大小至少 $k+1$。剩下一臂任意，仍须满足所选点各恰一条根臂 | 留在原根，净少一边。定理 3 还允许保留更多臂 |

**边界也能精确检验。** [§6.3](#twoprivate) 对每个 $k\ge3$ 给出同短表的两列私有反例。固定给定普通行后，每一种上述重接都存在满足钉色的解，单是保留其外部边取值，已经无法回填。原图有解。

整表为**手证**，未独立复核。Lean 覆盖有指定普通见证、连通性和输入表条件的真实重接图归纳及回填，另有局部引理，范围列在 §7。一般 $U_k$ 和静态 LECC 仍未证。

**在线检查**　先读取所有静态表，再选重接和钉色，读回允许整体改色。  
**核定向检查**　普通行用来证明新图仍有普通见证。只对辅助二部多重图作匹配分解，不假设一般线图有核完美定向。  
**DP 检查**　每条边在两端使用同一个真色，按色名统计重数及重排。任意对应染色缺少这项前提。

## 1　对象、权限与改进所在

固定 $k\ge3$。有限连通无自环多重图 $G$ 具普通正常 $k$ 边染色，根度 $1\le d<k$，臂 $pq_i$ 的表 $A_i$ 各长 $k-1$，其余表各长 $k$。平行边有身份。反设有坏例，只在此类中按实边数最少取 $n=|E(G)|$，即允许换图、根、表和普通见证。只用 $\mathrm{Below}(k,n)$，即严格少于 $n$ 边的连通正度缺度根实例可解。全长表小分量若有缺度点，可在那里缩表求解。孤点忽略。没有叠加全长表的极小性。

删根得 $H$。坏性说的是**每一种**合法的互异根色安排都不能与同一份 $H$ 解共存。下文先构造严格小图，再从一份解选取根色、重排整组非根边，使一种合法安排和一份真正的外图解同时出现。这里并不指定外图解，也不要求重接前后同一条非根边颜色不变。

[根边下降定理 8](LECC_ROOT_DESCENT.md#limit) 覆盖互异满度外端且每张邻表含相应短表的情形。旧式 (6) 逐臂计数必败。这里允许一整列的颜色改派到不同外端，在一份小图解里给每个真色统计**总共能用几次**。没有沿用旧式 (6)。[同表方块](LECC_STAR_SCREEN_CUTS.md#exclude) 的分解工具可借用，但其排除条件要求整块同表、每岸选中度为 $k-1$，此处只要逐列相同，且可留一列不可置换。

## 2　从原行号得到重接

选择上表所述的 $m\ge2$ 个点，记 $I$ 为其指标集，$r=d-m$ 条臂暂留在 $p$。令 $s=k-m$，删去所选臂，保留所选点的 $m(k-1)$ 条非根实边的远端和表，称这些边为位置。把每个位置原来在所选点的一端重新接到 $m$ 个新点之一，分别为 $u$ 和 $m-1$ 个点 $F$。原来所选点不再使用。**外部**指去掉所选点及这些位置后的剩余部分，保留其所有边，含未选臂。若删尽根臂则忽略孤立的 $p$。

普通见证中，所选根臂使用 $m$ 个互异行号。每个这样的行号在位置里出现 $m-1$ 次，其余 $s$ 个行号各出现 $m$ 次，后者记为 $J$。这是每个所选点满度且删臂后恰缺一行的用途。每个 $j\in J$ 任选一个该行位置接到 $u$，其余每行的 $m-1$ 个位置任意双射到 $F$。因此 $u$ 度为 $s$，各 $F$ 点度为 $k$。远端的行号和邻接不变。若 $r>0$，还可在 $p,u$ 间加至多 $m-1$ 条平行边，任选互异的已删根臂行号。两端都没有用这些行。

**连通性细节。** 可以只靠交换同一普通行中两个位置在 $F$ 侧的端点，让 $F$ 的所有点连在一起。固定通向 $u$ 的位置不动。先任取 $k-2$ 个公共列，只看这些列中连接 $F$ 和列远端的位置，顶点取 $F$ 和这些边实际使用的远端。边数至少 $m(k-2)-s$，点数至多 $(m-1)+(k-2)$。前者至少为后者减一，差额为 $(m-2)(k-2)$。

改看**全部**从 $F$ 出发的位置构成的图，含私有边。添加漏记边每次至多增加一个远端，故仍有边数至少为顶点数减一。任一分量都含 $F$ 点。若有多个分量，边数界保证必有圈，平行边形成的二圈也算。选其中一条圈边及另一分量的同行位置，交换它们的 $F$ 端。圈边删去后原分量仍连通。另一分量即使断成两片，也由两条交叉边接到前者。每步减少一个分量，行号合法，位置的表和远端不动。于是所有 $F$ 点连通。

若 $u$ 所接某个远端也有位置接到 $F$，则整个支撑连通。原外部每个分量原先都要经至少一个位置连向所选点，或经未选臂和 $p$ 连向它们。后一种在 $r>0$ 时由新增平行边接回。若全部公共列且可自由选通向 $u$ 的位置，总能让某远端两边都有位置。否则换掉任一 $j\in J$ 送到 $u$ 的位置，同行的另一个位置远端必不同。被换下的远端原来至少有 $m$ 个位置全接 $u$，现在分接两边。

还会用到一个旧事实，最少边短星坏例没有桥，见 [§6.4](LECC_STAR_SCREEN_CUTS.md#ties) 的论证。简述如下。桥的非根侧若有内边，先把桥的这一端改接叶，解含根侧连同桥，再在另一侧桥端避开桥色。非根侧若仅一个叶，删叶边后补色即可，根度若归零则原图只有此边。两步都只用严格少边。

## 3　同一份外解怎样回填

在一份重接图列表解中，记 $S$ 为通向 $u$ 的 **$s$ 个原位置**所用的真色集，$W$ 为未选的 $r$ 条根臂色集，均不含新增平行边的贡献。对所有位置计数，颜色 $c$ 的总次数 $N_c$ 满足

$$
N_c\le m,\qquad c\notin S\ \Longrightarrow\ N_c\le m-1. \tag{1}
$$

这是 $m$ 个新点共同给出的界。若能选 $m$ 个互异根色避开 $S\cup W$，各属各自短表，则添加这组颜色作为第 $k$ 列，连同 $k-1$ 个原列一起分解。具体地，左岸为列，右岸为真色，每出现一次便连一条边。左度恒为 $m$，右度由 (1) 至多为 $m$。所以能拆成 $m$ 个各覆盖所有列的匹配。可在小岸补虚点，将两岸等大后按缺度补边至 $m$ 正则，再逐次用 Hall 取完美匹配。原左岸没有新增边。

- 全部公共列时，按新根色列的边把匹配编号为 $i\in I$，使每个 $q_i$ 正好取得给它选的根色。
- 若允许一列私有且所选短表全为同一张 $A$，则按私有列的实边给匹配编号，每条私有边留在原来那个 $q_i$，颜色完全不变。私有列中允许真色重复。各根色在 $A$ 中，随匹配安排即可。
- 每个匹配的其余颜色按列放回该点。同一公共列只在同远端、同表的位置间置换，故远端所有颜色及表约束保留。即便多列使用同一远端或与私有位置共端也成立。每个 $q_i$ 上无重复，根上无重复，外图其余边不变。

私有位置和不同短表若同时都要指定编号，这个证明一般不能同时实现两个指定。§6 给出明确的局部障碍。

## 4　两种严格下降

### 定理 1　短表不全相同

取 $m=d$，全部公共列。令 $S$ 如上，$W=\varnothing$。按 §2 选到连通重接，$u$ 度为 $t$ 且 $1\le t<k$，共 $n-d$ 条边，故可直接在 $u$ 缩表取解。每个 $A_i\setminus S$ 大小至少 $d-1$，足够任意真子集。短表不全相同，全集并至少 $k$，去掉 $S$ 还剩至少 $d$ 色。Hall 再用 §3，矛盾。这里不要求 $d$ 接近 $k$。$\square$

### 定理 2　短表相同，允许一列私有

取 $m=d$，全部短表同为 $A$。按 §2 选通向 $u$ 的 $t$ 个位置，假设重接支撑连通。其中有一个位置 $e=uv$ 和一个 $x\in L(e)\setminus A$ 满足

$$
   \text{每个接到 }u\text{ 且列表含 }x\text{ 的位置，其远端都是 }v. \tag{2}
$$

此为重接前可查的输入条件。删除 $e$，剩 $n-d-1$ 条边，在 $v$ 所有剩余关联表上避开 $x$。该点因删边已缺度，若孤立则无需避色。即使图断开，另一片也有缺度点 $u$。小图权限给一份解。由 (2)，在 $u$ 和 $v$ 都可补 $e=x$。于是 $S$ 至多用掉 $A$ 的 $t-1$ 色，$|A\setminus S|\ge d$，按 §3 回填，矛盾。$\square$

**自动适用的两组参数。**

1. $t=1$。唯一接到 $u$ 的位置自动有表外于 $A$ 的颜色且满足 (2)。它的远端所处外部分量还接收至少一个别的位置，否则这条实边本来就是桥。由 §2 支撑连通。这给出所有 $k\ge3,\ d=k-1$ 的一列私有版本。
2. 全部公共列，$d>(t-1)^2$。对每个 $j\in J$ 记 $F_j$ 为有该普通行的列集。同行不能在同列出现两次，故 $|F_j|=d$，它在 $k-1$ 列中漏掉 $t-1$ 列。因 $t(t-1)<k-1$，存在每行都出现的公共列。把这列的 $t$ 个相应位置送往 $u$，它们共用远端 $v$，自动满足 (2)。若 $d>t$，该列还连接 $F$，可直接应用定理 2。更一般地，只要找到了这样的列且 $d>t$，无需数值阈值。

**第二项的边界 $d=t=2$。** 这是 $d\ge2$ 且满足阈值却不满足 $d>t$ 的唯一情形。$k=4$，三列每列两条边。仍选含两个 $J$ 行的列 $D_0$ 连接 $u$，其余两列 $D_1,D_2$ 接唯一的 $F$ 点。若支撑不连通，则 $D_0$ 所在外部分量与另两列分离。若 $F$ 分量有缺度点，在该分量另缩表即可，$u$ 分量照常钉色。否则 $F$ 分量正则，$D_1,D_2$ 在外部必连通。若不然，$D_1$ 的外部分量在正则重接图中只被两条异行边切出，但正则图每个普通行都是完美匹配，对任何割的穿越边数同奇偶，矛盾。

最后这个正则分支可以直接改普通见证。余两列合计含两个 $J$ 行各一次，另有两个根臂行各一次。若有一列已同时含两个 $J$ 行，改用该列接 $u$，它与另一列在外部连通。否则设 $D_1$ 含 $a,c$，$D_2$ 含 $b,e'$，其中 $J=\{a,b\}$。在 $D_0$ 的整个独立外部分量连同它的两条位置上互换普通行 $b,c$。于是出现两次的行变为 $a,c$，两条单次行变为 $b,e'$。将 $D_1$ 接 $u$，$D_0,D_2$ 接 $F$，两点各自行号互异且支撑连通。这里直接给出新重接图普通染色即可，无需在原图实现该换行。仍按 (2) 钉色。

## 5　只改部分根邻点，净少一条实边

### 定理 3　指定一条不加回的臂

选择 $m\ge2$ 个满足 §2 的点，要求所选 $k-1$ 列全部公共，$r=d-m\ge1$。对非空 $B\subseteq I$ 写 $U_B=\bigcup_{i\in B}A_i$。令 $\nu(B)$ 为 $r$ 条未选根臂与 $U_B$ 之间按表项连边的最大匹配数。若可指定 $a\in I$，使

$$
        |U_B|\ \ge\ k-m+|B|+\nu(B)
        \quad\text{对一切 }a\in B\subseteq I, \tag{3}
$$

则可严格下降。也可用 $r$ 替代 $\nu(B)$ 作较粗的充分条件。

按 §2 重接，在 $p,u$ 之间为每个 $i\in I\setminus\{a\}$ 加一条公共端点的平行实边，表为 $A_i$，普通行取所删第 $i$ 臂的行。两点现分别度 $d-1,k-1$，支撑连通，**原根 $p$ 继续作缺度根**。剩 $n-m+(m-1)=n-1$ 条边。这一次只调用一份小图解。

从解中读出 $S,W$ 和新增边色 $y_i$。每个 $y_i\in A_i\setminus(S\cup W)$，且彼此不同。故不含 $a$ 的任何臂集已经有互异代表。若 $a\in B$，在 $U_B$ 中实际被 $W$ 用掉的颜色至多 $\nu(B)$ 个，因为这些占用本身就是匹配。再扣掉 $S$ 的 $k-m$ 色，式 (3) 保证剩余并集大小至少为 $|B|$。用 Hall 重新选齐全部 $m$ 色，再用 §3 回填，矛盾。这里 $y_i$ 只负责证明部分 Hall 不等式，无需在原图中保留。$\square$

**直接推论。** $r=1,\ m\ge3,\ |U_I|\ge k+1$ 即可。对 $|B|\le m-2$，右端至多 $k-1$。全集由假设保证。大小 $m-1$ 的子集只有短表全部相同时才可能失败。这样的子集至多一个，因为两个会相交，迫使全部短表相同。若存在就选唯一不在其中的 $a$，否则任选。未选那条臂的表和远端的其他结构均无需附加条件。

## 6　分开旧判据与新规则的实例

### 6.1　任意 $k\ge4$ 都有真实的单点删项阻碍

令 $d=k-1$，取 $p,q_i,w_i\ (i\in\mathbb Z_d)$ 和 $v_j\ (1\le j<d)$，其中 $p$ 只有一个。用 $v_0=p$ 简记。连全部 $q_i v_j$ 和每条 $q_i w_i$，再在 $w_i$ 上连完全图。普通行给 $q_i v_j$ 用 $i+j\bmod d$，给 $q_i w_i$ 用 $d$，给 $w_iw_h$ 用 $i+h\bmod d$。这是无桥简单图，含三角形，所有 $q_i$ 满度。令短表均为 $A$，$|A|=d$。第 $j\ge1$ 公共列用 $A\cup\{x_j\}$，私有列 $q_iw_i$ 用 $A\cup\{z_i\}$，所有附加色互异且不在 $A$。完全图的边各用与前述颜色及彼此不交的新 $k$ 项表。

首先 [定理 8](LECC_ROOT_DESCENT.md#limit) 的包含条件处处成立，且没有 [旧排除定理](LECC_STAR_SCREEN_CUTS.md#exclude) 所用的同表方块，每种长表的支撑至多为一颗星。再看 [单点删项](LECC_STAR_SCREEN.md#general)。任定 $q_i$ 和该点每个非根位置各删一项。先试给这些 $d$ 个位置分配互异的 $A$ 色。若失败，因每个位置至少还含 $d-1$ 个 $A$ 色，Hall 迫使所有位置删的都是同一个 $\alpha\in A$。先在纸面上令私有位置用 $\alpha$，其余位置用互异的 $A\setminus\{\alpha\}$。无论哪种情形，都得到纸面上一整行 $A$ 的排列。把这行循环移位填给其余 $q_h$，将各自私有位置视作同一列。每个公共列全异。若出现了纸面的禁色 $\alpha$，只把 $q_iw_i$ 改为 $z_i$。完全图可独立染完。

故每种删法都漏掉一份**真实**外图解，且每个 $h\ne i$ 在 $q_h$ 已用完 $A$。这类解不能原样接根。定理 2 的一列私有版本却在全族适用。该族本身可染，也可直接把所有私有边取 $z_i$，用普通行在 $q_i v_j$ 上换名为 $A$ 色。这里只分开几项判据，不主张排除了所有旧方法。

### 6.2　一列私有再加异短表，任取小图解的规则会失败

取 $k=3,d=2$，私有远端为 $w_1,w_2$，公共列远端为 $v$。下表中 $12$ 等简记真色集合，普通行独立于真色。重接时删除两臂，把 $q_1w_1$ 接到 $u$，其余三个位置接到唯一满度新点 $f$。最后一列给原图的一份不同解。

| 实边 | 列表 | 普通行 | 重接图解 | 原图解 |
|---|---|---:|---:|---:|
| $pq_1$ | 13 | 1 | — | 3 |
| $pq_2$ | 14 | 2 | — | 4 |
| $q_1v$ | 134 | 2 | 1 | 1 |
| $q_2v$ | 134 | 3 | 3 | 3 |
| $q_1w_1$ | 123 | 3 | 1 | 2 |
| $q_2w_2$ | 124 | 1 | 2 | 1 |
| $w_1w_2$ | 245 | 2 | 4 | 4 |
| $vw_1$ | 456 | 1 | 5 | 5 |

重接图支撑连通，$S=\{1\}$。两个短表避开 $S$ 后分别只剩 $3,4$。这些颜色各自在私有位置均无冲突，新增后每色总次数也不超过 2。可是私有颜色 $1,2$ 固定时，第一臂外端不能取公共列的 $1$，也不能取 $3$，因为这正是它唯一可用的根色。即使放弃根色避开 $S$ 的要求，第一臂也不能取私有位置已用的 $1$。所以保持私有位置、只置换公共列无法读回该解。改变私有位置则可解，见最后一列。这个反例只否定了对任意给定重接解的这种解码，不否定重新求解或 $U_3$。

<a id="twoprivate"></a>
### 6.3　任意 $k\ge3$ 两列私有时，所有沿给定普通行的重接都可能交回坏的外部取值

下面的顺序比固定一个重接更强。在**同一个可染输入和同一份普通见证**上，任取 §2 中沿原行的重接，都有一份满足定理 2 钉色要求的解。只保留这份解在位置以外的颜色，即使所有位置都允许重新求解，也不能接回根。这里并未声称该重接没有别的好解。

令 $d=k-1\ge2$，下标在 $\mathbb Z_d$ 中，短表都为 $A$，$|A|=d$。点为 $p,q_i,w_i,z_i$，另有 $v_c,y_c$（$2\le c\le d-1$，$d=2$ 时为空）。普通行包括模 $d$ 的行和额外一行 $d$。取 $A$ 外的颜色 $X_i,Y_i,T_c$，彼此都不同。

| 边 | 普通行 | 表 |
|---|---|---|
| $pq_i$ | $i$ | $A$ |
| $q_i v_c$ | $i+c\bmod d$ | $A\cup\{T_c\}$ |
| $q_i w_i$ | $i+1\bmod d$ | $A\cup\{X_i\}$ |
| $q_i z_i$ | $d$ | $A\cup\{Y_i\}$ |
| $w_i z_{i+1}$ | $i$ | $X_i,Y_{i+1}$ 及 $k-2$ 个新色 |
| $v_c y_c$ | $d$ | $T_c$ 及 $k-1$ 个新色 |
| $y_c w_c$ | $c-1$ | $k$ 个新色 |

所有新色逐边分离。最后三行称为外部边。$w_c$ 的行 $c+1,c,c-1$ 模 $d$ 各异，因为出现该第三条边时 $d\ge3$。其余各点的行也直接互异。图简单且无桥，各 $w_i z_{i+1}$ 通过相邻两条臂闭合，每个 $v_c y_c w_c$ 通过 $q_c$ 闭合，公共列的边也在四圈上。原图可染。根和公共列按其普通行换名到 $A$，两列私有位置各用自己的 $X_i,Y_i$，外部边各取新色。

现在任取沿表中普通行的重接。$u$ 唯一位置必为某条通往 $z_j$ 的边，令它用 $Y_j$，这就是钉色步骤允许的唯一 $A$ 外色。每个满度新点恰有一条通往某 $z_i$ 的边。看通往 $w_j$ 的位置所在的满度新点，设它的另一条通往 $z_b$ 的位置指标为 $b$，则 $b\ne j$。

1. 通往 $w_j$ 的位置用 $X_j$，所有通往 $z_i$ 且 $i\ne b$ 的位置用 $Y_i$。这样每个满度新点恰好分到一个 $A$ 外色。剩余位置在各满度新点的度都是 $d$，在每个公共列远端也是 $d$，其余远端至多 1。按二部多重图的匹配分解给剩余位置正常分配 $A$ 色。每个 $A$ 色都有 $d-1$ 次，完全符合 (1)。
2. 外部边 $w_b z_{b+1}$ 用 $X_b$，$w_{b-1}z_b$ 用 $Y_b$，这是两条不同的边。每条 $v_cy_c$ 用 $T_c$，其他外部边各用新色。$w_b,z_b$ 的位置都在上一步的 $A$ 色部分，故这些取值正常。即便 $d=2$，两条外部边仍不同，所有附加色也互异。此解删掉钉色边后，$z_j$ 仍避开 $Y_j$，所以确实来自允许的小图取值。
3. 只固定第 2 步的外部边颜色，回到原端点。$q_b$ 的两条私有边分别被挡掉 $X_b,Y_b$，每条公共列边被挡掉 $T_c$，根臂本来就只用 $A$。于是 $q_b$ 处 $k$ 条边全被迫取 $k-1$ 色。无论怎样置换或重染所有位置都不可能成功。

这类重接确有连通实例。可固定 $j=0$，把每个 $q_i$（$i\ne0$）的所有位置送到独立的满度新点 $f_i$，再将 $q_0$ 的各非 $d$ 行位置送到行号对应的 $f_i$，最后一条接 $u$。有公共列时各 $f_i$ 经该列连通，无公共列时仅一个 $f_i$。$u$ 通过 $z_0 w_{d-1}$ 接入。此例阻止的是**每次选好重接后，任意满足钉色的小图解都能保留外部的保证**。它不排除重选外部解、用别的普通见证或不同缩图。

## 7　核验边界与查新

### Lean 覆盖

- [Hall 模块](LECC_SW_STAR_K_Hall.lean) 的 `through`、`splitRows` 移植自 [项目方块分解](LECC_STAR_SCREEN_PANEL.lean) 的前两条定理，计入本次复编数，未计作新方法。
- [重排模块](LECC_SW_STAR_K.lean) 的 `rectangular` 允许右度不齐，保留指定一列的每个位置。`reserve`、`spare`、`rebuild`、`lifted`、`retain` 核对同一短表下的容量、选色、增列、按出现次数读回和远端保色。
- [实图模块](LECC_SW_STAR_K_Graph.lean) 的 `liftNat`、`decode`、`pinned`、`strict`、`one` 使用项目原规格。`strict` 的左侧含 `Below`、外部无自环、**重接图**普通 $k$ 行与支撑连通、长表下界、公共列可换、同一短表、$m+\deg u\le k$ 及 (2)。右侧是原始端点类型上真正的正常列表染色。小图求解调用 `LECC.SWRoot.Below.restrict`。`one` 在 $d=k-1$ 且 $u$ 仅一条位置时去掉表项检验。这里 $m=d$，没有保留根臂。
- [计数模块](LECC_SW_STAR_K_Count.lean) 的 `different` 证明定理 1 中的短表互异代表，`commonColumn` 证明定理 2 的漏列计数。`fromPartial` 证明定理 3 中利用已有的部分互异代表和实际占色交集补齐 Hall 条件。

**手证范围。** 从任意图识别列、重编边类型、选普通行、交换连通、桥及 $d=t=2$ 分支、定理 1 和 3 的整图应用、§6 的实例均为手证。没有从任意最小坏例构造满足这些假设的重接图。四个本分支模块加八个项目依赖在独立目录复编。附录包含可单文件复核的版本，将用到的项目定义和依赖证明按原文摘出，去掉项目内导入和无关定理。Lean 4.35.0，Windows x86_64，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。单线程，警告视作错误。16 条本分支命题各自的 `#print axioms` 只列出 `propext, Classical.choice, Quot.sound`。单文件亦已编译通过。

**小例自查。** 附录的 Python 代码检查 §6.2 两张图的指定取值、普通行及所有根色与两种列置换，检查 §6.1 在 $k=4,5$ 下分别 $3\cdot4^3=192$、$4\cdot5^4=2500$ 种单点逐边删法的失败见证。对 §6.3 在 $k=3,4,5$ 沿给定普通行的全部带标号重接分别检查 2、48、31,104 种，包括可能不连通的选择。每种都检查重接图取值、原图另解和固定外部后一个满度点的全表被压到 $A$。有限检查不外推为全参数证明。

### 本轮资料

本轮主动查询 arXiv 与 Palomar（本次返回 revision 4680），使用 list edge coloring / colouring、edge precoloring / precolouring extension、multigraphs prescribed vertex star、edge cuts bipartite 等词，并查两种拼写的 GitHub 仓库，复用主线 twin-ports 抓取。一般静态命题或这里的短根重接没有检出可直接使用的全解。检索范围有限，以下区分论文、预印本和读过的源码。

1. [Palomar](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring) 的在线反例条目和 [G8 源仓库](https://github.com/truth-mines/online-list-edge-colouring-counterexample) 针对在线版。另见 [Bernshteyn–Kostochka](https://arxiv.org/abs/1705.04883) 的正则图 DP 下界以及 [Jessica McDonald](https://arxiv.org/abs/1508.01820) 对 Galvin 定向适用范围的讨论。本稿没有把这三个方向当作静态等价。
2. [新完全图族预印本](https://arxiv.org/abs/2608.22895) 处理奇素数参数下的若干完全图及删匹配版本。[平面图预染延伸](https://arxiv.org/abs/1709.04027) 需要简单平面图、额外表长等，不能为一般多重图提供本文的钉色。
3. [Goldbach LECC 的 OfflineParentConnector](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean) 要另排除其全长表极值类的 Rigid 和 Loose。已读声明及相关文件，未独立复编外仓，未继承其能量极大性。[GalvinMultigraph/Local/Main.lean](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean) 的局部列表界适用于二部多重图且逐边至少为端度最大值。短臂另一端满度时不满足。实际采用的是 [Mathlib 有限 Hall 定理](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Hall/Finite.lean) 与本地真实图接口。

## 8　剩余问题

本轮排除了可按列重排的若干满度耦合，尤其是 §6.1 同时挡住旧局部计数和单点删项的情形。一般最小坏例可能连 $k-2$ 个公共列也凑不齐。最近的具体缺口是 $d=k-1$、同一短表、只有 $k-3$ 个公共列时，另外两列的远端和列表都可逐位置不同。§6.3 说明，若沿原普通行重接，不能只钉一个表外色再任取小图解。至少要能在取解前约束外部，保证每个所选点的一条非根边在远端还留有本臂短表外的真色，或找到不同的缩图。这条逐点条件只是必要条件，并不保证能同时回填。未据此断言剩余输入无解。

## 附录 A　Lean 4.35.0 单文件源码

以下代码块只导入 Mathlib。提取到独立文件 `StarK.lean` 后，在已有相应 Mathlib 的环境运行 `lake env lean -j1 -DwarningAsError=true StarK.lean`。模块版的原文件链接见 §7。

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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/- Local dependencies excerpted unchanged from the project for standalone replay. -/
namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f
end LECC.General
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
end
end LECC.Ports
open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {e f : E} {T : Finset E}
  {L : E → Finset ℕ}

theorem flip (h : Adj g e f) : Adj g f e := by
  obtain ⟨ne,v,ve,vf⟩ := h
  exact ⟨ne.symm,v,vf,ve⟩
def Valid (g : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop :=
  (∀ e ∈ T, c e ∈ L e) ∧ ∀ e ∈ T, ∀ f ∈ T, Adj g e f → c e ≠ c f

def Feasible (g : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ) : Prop :=
  ∃ c, Valid g T L c
end
end LECC.Hole
open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {e f : E} {u v : V}
  {L : E → Finset ℕ} {s c : E → ℕ} {k x : ℕ}
def Sol (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∃ c, Proper g c ∧ ∀ e, c e ∈ L e
def starAt (g : E → Sym2 V) (u : V) := univ.filter (fun i => u ∈ g i)
end
end LECC.Hole
open LECC.General LECC.Hole Finset
open scoped Classical

namespace LECC.SWRoot
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {k n : ℕ} {p q : V} {T : Finset E} {e : E}

/-- Connectedness on the support. Every nontrivial cut of the real edges
has an incident pair across it. No finiteness of the unused labels is needed. -/
def Linked (g : E → Sym2 V) : Prop :=
  ∀ P : E → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
    ∃ i j, P i ∧ ¬ P j ∧ Adj g i j

def subgraph (g : E → Sym2 V) (T : Finset E) (i : ↥T) := g i.val

/-- Extract a nonempty connected obstruction inside any failed restriction.
The two sides of a separating cut can use unrelated solutions. -/
theorem badPiece (no : ¬ Feasible g T L) :
    ∃ U ⊆ T, U.Nonempty ∧ Linked (subgraph g U) ∧ ¬ Feasible g U L := by
  let B := T.powerset.filter fun U => ¬ Feasible g U L
  obtain ⟨U,hu,low⟩ := exists_min_image B card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp hu
  have ut := mem_powerset.mp sub
  have pos : U.Nonempty := by
    by_contra h
    exact fail ⟨fun _ => 0,fun i hi => (h ⟨i,hi⟩).elim,
      fun i hi => (h ⟨i,hi⟩).elim⟩
  have solve (A : Finset E) (ha : A ⊆ U) (i) (hi : i ∈ U) (out : i ∉ A) :
      Feasible g A L := by
    by_contra h
    have lt := card_lt_card (show A ⊂ U from ⟨ha,fun h' => out (h' hi)⟩)
    exact (not_le.mpr lt) (low A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans ut),h⟩))
  refine ⟨U,ut,pos,?_,fail⟩
  rintro P ⟨a,pa⟩ ⟨b,pb⟩
  by_contra sep
  let R (i : E) := ∃ h : i ∈ U, P ⟨i,h⟩
  obtain ⟨c,hc⟩ := solve (U.filter R) (filter_subset _ _) b b.property
    (fun h => pb (mem_filter.mp h).2.choose_spec)
  obtain ⟨d,hd⟩ := solve (U.filter (fun i => ¬ R i)) (filter_subset _ _) a a.property
    (fun h => (mem_filter.mp h).2 ⟨a.property,pa⟩)
  have cross (i j : E) (hi : R i) (hj : j ∈ U) (nj : ¬ R j) (adj : Adj g i j) : False := by
    obtain ⟨ui,pi⟩ := hi
    exact sep ⟨⟨i,ui⟩,⟨j,hj⟩,pi,fun pj => nj ⟨hj,pj⟩,
      fun eq => adj.1 (congrArg Subtype.val eq),adj.2⟩
  apply fail
  refine ⟨fun i => if R i then c i else d i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact hc.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
    · exact hd.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
  intro i hi j hj adj
  dsimp only
  by_cases ri : R i <;> by_cases rj : R j
  · rw [ite_eq_left ri,ite_eq_left rj]
    exact hc.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj
  · exact (cross i j ri hj rj adj).elim
  · exact (cross j i rj hi ri (LECC.Hole.flip adj)).elim
  rw [ite_eq_right ri,ite_eq_right rj]
  exact hd.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj

variable [Fintype E]

/-- The degree test agrees with the missing-row witness on real edges. -/
theorem degree_iff (ok : Proper g s) (bd : ∀ i, s i < k) (p : V) :
    (starAt g p).card < k ↔ ∃ j < k, ∀ i, p ∈ g i → s i ≠ j := by
  let A := (starAt g p).image s
  have size : A.card = (starAt g p).card := by
    apply card_image_of_injOn
    intro i hi f hf eq
    by_contra ne
    exact ok i f ⟨ne,p,(mem_filter.mp hi).2,(mem_filter.mp hf).2⟩ eq
  rw [← size]
  constructor
  · intro lt
    obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (range k).card by rwa [card_range])
    exact ⟨j,mem_range.mp hj,fun i pi eq =>
      out (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pi⟩,eq⟩)⟩
  rintro ⟨j,hj,free⟩
  have sub : A ⊂ range k := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bd i)
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp (h (mem_range.mpr hj))
    exact free i (mem_filter.mp hi).2 eq
  exact (card_lt_card sub).trans_eq (card_range _)

/-- Exact connected positive-root version of the short-list problem. -/
structure Short (k : ℕ) (g : E → Sym2 V) (p : V) (L : E → Finset ℕ) : Prop where
  loopless : ∀ i, ¬(g i).IsDiag
  rows : ∃ t, Proper g t ∧ ∀ i, t i < k
  linked : Linked g
  positive : 0 < (starAt g p).card
  defect : (starAt g p).card < k
  sizes : ∀ i, (L i).card = if p ∈ g i then k-1 else k

def Below (k n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < n →
    ∀ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Short k g p L → Sol g L
theorem Below.solve (sm : Below k n) (lt : Fintype.card E < n)
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (touch : ∃ i, p ∈ g i)
    (free : ∃ j < k, ∀ i, p ∈ g i → s i ≠ j)
    (sh : ∀ i, p ∈ g i → k-1 ≤ (L i).card)
    (lo : ∀ i, p ∉ g i → k ≤ (L i).card) : Sol g L := by
  have bound (i) : (if p ∈ g i then k-1 else k) ≤ (L i).card := by
    split
    · exact sh i (by assumption)
    · exact lo i (by assumption)
  choose A sub sz using fun i => exists_subset_card_eq (bound i)
  obtain ⟨i,hi⟩ := touch
  have H : Short k g p A :=
    ⟨nl,⟨s,ok,bd⟩,link,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,
      (degree_iff ok bd p).mpr free,sz⟩
  obtain ⟨c,pr,fit⟩ := sm V E lt g p A H
  exact ⟨c,pr,fun j => sub j (fit j)⟩
theorem Below.restrict (sm : Below k (Fintype.card E))
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (lt : T.card < Fintype.card E)
    (free : ∃ j < k, ∀ i ∈ T, p ∈ g i → s i ≠ j)
    (sh : ∀ i ∈ T, p ∈ g i → k-1 ≤ (M i).card)
    (lo : ∀ i ∈ T, p ∉ g i → k ≤ (M i).card) : Feasible g T M := by
  by_contra no
  obtain ⟨U,ut,ne,conn,fail⟩ := badPiece no
  have small := (card_le_card ut).trans_lt lt
  have size : Fintype.card ↥U < Fintype.card E := by rwa [Fintype.card_coe]
  have pr : Proper (subgraph g U) (fun i => s i.val) := by
    intro i j a
    exact ok _ _ ⟨fun eq => a.1 (Subtype.ext eq),a.2⟩
  have solve (v : V) (touch : ∃ i ∈ U, v ∈ g i)
      (miss : ∃ j < k, ∀ i ∈ U, v ∈ g i → s i ≠ j)
      (short : ∀ i ∈ U, v ∈ g i → k-1 ≤ (M i).card)
      (full : ∀ i ∈ U, v ∉ g i → k ≤ (M i).card) : False := by
    obtain ⟨e',he',ve⟩ := touch
    obtain ⟨r,hr,away⟩ := miss
    obtain ⟨c,hc,mem⟩ := sm.solve (L := fun i : ↥U => M i.val) (p := v)
      size (fun i => nl i.val) pr (fun i => bd i.val) conn ⟨⟨e',he'⟩,ve⟩
      ⟨r,hr,fun i => away i.val i.property⟩
      (fun i => short i.val i.property) (fun i => full i.val i.property)
    apply fail
    let d (i : E) := if hi : i ∈ U then c ⟨i,hi⟩ else 0
    have eq (i : E) (hi : i ∈ U) : d i = c ⟨i,hi⟩ := dite_eq_left hi
    refine ⟨d,fun i hi => ?_,?_⟩
    · rw [eq i hi]
      exact mem _
    intro i hi j hj a
    rw [eq i hi,eq j hj]
    exact hc _ _ ⟨fun h => a.1 (congrArg Subtype.val h),a.2⟩
  by_cases touch : ∃ i ∈ U, p ∈ g i
  · obtain ⟨j,hj,away⟩ := free
    exact solve p touch ⟨j,hj,fun i hi => away i (ut hi)⟩
      (fun i hi => sh i (ut hi)) (fun i hi => lo i (ut hi))
  have full (i) (hi : i ∈ U) : k ≤ (M i).card :=
    lo i (ut hi) (fun pi => touch ⟨i,hi,pi⟩)
  have out : ∃ j, j ∉ U := by
    by_contra h
    exact ((card_lt_iff_ne_univ U).mp small) (eq_univ_of_forall fun i =>
      by_contra fun m => h ⟨i,m⟩)
  obtain ⟨a,b,ha,hb,_,v,va,vb⟩ := link (fun i => i ∈ U) ne out
  exact solve v ⟨a,ha,va⟩
    ⟨s b,bd b,fun i hi vi => ok i b ⟨fun h => hb (h ▸ hi),v,vi,vb⟩⟩
    (fun i hi _ => (Nat.sub_le k 1).trans (full i hi)) (fun i hi _ => full i hi)
end
end LECC.SWRoot

/- LECC_SW_STAR_K_Hall.lean -/
open Finset
open scoped Classical
/- through and splitRows are adapted from LECC_STAR_SCREEN_PANEL.lean, lines 17-139.
   Lean 4.35 spellings and an independent namespace. -/
namespace LECC.SWStarK

section Decomposition
variable {R C J : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] [DecidableEq J]


/-- A regular bipartite multigraph admits a perfect matching through
    any prescribed edge. M counts parallel edges. -/
theorem through (M : R → C → ℕ) (s : ℕ) (pos : 0 < s)
    (size : Fintype.card R = Fintype.card C)
    (row : ∀ i, ∑ c, M i c = s) (col : ∀ c, ∑ i, M i c = s)
    (d : R) (z : C) (edge : 0 < M d z) :
    ∃ f : R → C, Function.Bijective f ∧ f d = z ∧ ∀ i, 0 < M i (f i) := by
  let A (i : R) : Finset C := if i = d then {z} else univ.filter (fun c => 0 < M i c)
  have hall (S : Finset R) : S.card ≤ (S.biUnion A).card := by
    let N := S.biUnion A
    have bound : (∑ i ∈ S, ∑ c ∈ N, M i c) ≤ N.card * s := by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun c _ => ?_) (le_of_eq (sum_const_nat fun _ _ => rfl))
      exact (sum_le_sum_of_subset (f := fun i => M i c) (subset_univ S)).trans_eq (col c)
    have full (i : R) (hi : i ∈ S) (hne : i ≠ d) : ∑ c ∈ N, M i c = s := by
      rw [← row i]
      apply sum_subset (subset_univ _)
      intro c hc hno
      by_contra h
      apply hno
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      simp only [A,ite_eq_right hne]
      exact mem_filter.mpr ⟨hc,Nat.pos_of_ne_zero h⟩
    change S.card ≤ N.card
    by_contra h
    have bad : N.card < S.card := lt_of_not_ge h
    by_cases hd : d ∈ S
    · have hz : z ∈ N := mem_biUnion.mpr ⟨d,hd,by simp [A]⟩
      have keep : 0 < ∑ c ∈ N, M d c :=
        edge.trans_le (single_le_sum (fun c _ => Nat.zero_le (M d c)) hz)
      have eq : (∑ i ∈ S.erase d, ∑ c ∈ N, M i c) = (S.erase d).card * s :=
        sum_const_nat fun i hi => full i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      rw [← sum_erase_add S _ hd,eq,card_erase_of_mem hd] at bound
      have hle := Nat.mul_le_mul_right s (show N.card ≤ S.card - 1 by omega)
      omega
    · have eq : (∑ i ∈ S, ∑ c ∈ N, M i c) = S.card * s :=
        sum_const_nat fun i hi => full i hi (fun h => hd (h ▸ hi))
      rw [eq] at bound
      exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right bad pos)) bound
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have he : f d = z := by simpa only [A,ite_eq_left rfl,mem_singleton] using ha d
  refine ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,size⟩,he,?_⟩
  intro i
  by_cases hi : i = d
  · rwa [hi,he]
  · have := ha i
    simp only [A,ite_eq_right hi] at this
    exact (mem_filter.mp this).2

/-- The copy of the prescribed dummy row removed in each column is
    fixed in advance. Each real row has the specified multiplicities. -/
theorem splitRows (size : Fintype.card R = Fintype.card C)
    (d : R) (z : J → C) (S : Finset J) (M : R → C → ℕ)
    (row : ∀ i, ∑ c, M i c = S.card) (col : ∀ c, ∑ i, M i c = S.card)
    (dummy : ∀ c, M d c = ∑ j ∈ S, if z j = c then 1 else 0) :
    ∃ f : J → R → C, (∀ j ∈ S, Function.Bijective (f j) ∧ f j d = z j) ∧
      ∀ i c, M i c = ∑ j ∈ S, if f j i = c then 1 else 0 := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨fun j _ => z j,by simp,?_⟩
    intro i c
    simp only [sum_empty]
    have eq := row i
    rw [card_empty] at eq
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp eq c (mem_univ _)
  | @insert a S ha ih =>
    simp only [card_insert_of_notMem ha] at row col
    have edge : 0 < M d (z a) := by
      rw [dummy,sum_insert ha,ite_eq_left rfl]
      omega
    obtain ⟨g,hg,hfix,hpos⟩ :=
      through M (S.card+1) (Nat.succ_pos _) size row col d _ edge
    let W (i : R) (c : C) := if g i = c then (1:ℕ) else 0
    let B (i : R) (c : C) := M i c - W i c
    have sub (i : R) (c : C) : M i c = W i c + B i c := by
      refine (Nat.add_sub_of_le ?_).symm
      simp only [W]
      split
      · rename_i h
        subst c
        exact hpos i
      · exact Nat.zero_le _
    have rows (i : R) : ∑ c, B i c = S.card := by
      have eq := row i
      simp_rw [sub i] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ c, W i c = 1 := by simp [W]
      omega
    have cols (c : C) : ∑ i, B i c = S.card := by
      have eq := col c
      simp_rw [fun i => sub i c] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ i, W i c = 1 := by
        obtain ⟨j,rfl⟩ := hg.2 c
        simp [W, hg.1.eq_iff]
      omega
    have chosen (c : C) : B d c = ∑ j ∈ S, if z j = c then 1 else 0 := by
      have eq := dummy c
      rw [sub,sum_insert ha] at eq
      simp only [W,hfix] at eq
      exact Nat.add_left_cancel eq
    obtain ⟨f,hf,heq⟩ := ih B rows cols chosen
    let x (j : J) := if j = a then g else f j
    refine ⟨x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa only [x,ite_eq_left rfl] using And.intro hg hfix
      · have ne : j ≠ a := fun h => ha (h ▸ hj)
        simpa only [x,ite_eq_right ne] using hf j hj
    · intro i c
      rw [sub,heq,sum_insert ha,show x a = g by simp [x]]
      refine congrArg (W i c + ·) (sum_congr rfl ?_)
      intro j hj
      have ne : j ≠ a := fun h => ha (h ▸ hj)
      simp only [x,ite_eq_right ne]
end Decomposition
#print axioms through
#print axioms splitRows
end LECC.SWStarK

/- LECC_SW_STAR_K.lean -/
/-! # Redistributing an aggregated star, with one prescribed column
The number of positions per column is d. Colours may have load below d.
Indices in the output are the original neighbours of the root.
-/

open Finset LECC.General
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {R C I : Type} [Fintype R] [Fintype C] [Fintype I]
  [DecidableEq R] [DecidableEq C] [DecidableEq I]

/-- Rectangular version, also prescribing the private positions in row r₀.
The two new blocks add fictitious matches only on the colour side. -/
theorem rectangular (M : R → C → ℕ) (r₀ : R) (z : I → C)
    (row : ∀ r, ∑ c, M r c = Fintype.card I)
    (col : ∀ c, ∑ r, M r c ≤ Fintype.card I)
    (spec : ∀ c, M r₀ c = ∑ i, if z i = c then 1 else 0) :
    ∃ f : I → R → C, (∀ i, Function.Injective (f i) ∧ f i r₀ = z i) ∧
      ∀ r c, M r c = ∑ i, if f i r = c then 1 else 0 := by
  let B : R ⊕ C → C ⊕ R → ℕ
    | .inl r, .inl c => M r c
    | .inl _, .inr _ => 0
    | .inr b, .inl c => if b = c then Fintype.card I - ∑ r, M r b else 0
    | .inr c, .inr r => M r c
  have sz : Fintype.card (R ⊕ C) = Fintype.card (C ⊕ R) := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.add_comm]
  have rs (a : R ⊕ C) : ∑ b, B a b = (univ : Finset I).card := by
    rw [Fintype.sum_sum_type,card_univ]
    cases a with
    | inl r => simp [B,row]
    | inr c =>
      simp only [B]
      rw [sum_ite_eq,ite_eq_left (mem_univ _),Nat.sub_add_cancel (col c)]
  have cs (b : C ⊕ R) : ∑ a, B a b = (univ : Finset I).card := by
    rw [Fintype.sum_sum_type,card_univ]
    cases b with
    | inr r => simp [B,row]
    | inl c =>
      simp only [B]
      rw [sum_ite_eq',ite_eq_left (mem_univ _),Nat.add_sub_of_le (col c)]
  have sp (b : C ⊕ R) :
      B (.inl r₀) b = ∑ i, if Sum.inl (z i) = b then 1 else 0 := by
    cases b <;> simp [B,spec]
  obtain ⟨g,hg,he⟩ := splitRows sz (Sum.inl r₀) (fun i => Sum.inl (z i)) univ B rs cs sp
  have real (i : I) (r : R) : ∃ c, g i (.inl r) = Sum.inl c := by
    cases eq : g i (.inl r) with
    | inl c => exact ⟨c,rfl⟩
    | inr a =>
      have h := he (.inl r) (.inr a)
      have pos := single_le_sum (s := univ)
        (f := fun j => if g j (.inl r) = .inr a then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [← h,ite_eq_left eq] at pos
      exact (Nat.not_succ_le_zero 0 pos).elim
  choose f hf using real
  refine ⟨f,fun i => ⟨?_,?_⟩,?_⟩
  · intro r s h
    apply Sum.inl.inj (β := C)
    apply (hg i (mem_univ _)).1.1
    rw [hf,hf,h]
  · exact Sum.inl.inj ((hf i r₀).symm.trans (hg i (mem_univ _)).2)
  · intro r c
    simpa only [B,hf,Sum.inl.injEq] using he (.inl r) (.inl c)

#print axioms rectangular


omit [Fintype C] in
/-- The star of d new root colours consumes one unit of each unused
colour at the small centre. No choice is made before seeing the solution. -/
theorem reserve (I : Type) [Fintype I] (A T : Finset C)
    (room : Fintype.card I + T.card ≤ A.card) :
    ∃ a : I → C, Function.Injective a ∧ ∀ i, a i ∈ A ∧ a i ∉ T := by
  let L : I → Finset C := fun _ => A \ T
  have hall (S : Finset I) : S.card ≤ (S.biUnion L).card := by
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have sub : A \ T ⊆ S.biUnion L := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      exact (card_le_univ S).trans ((show Fintype.card I ≤ A.card - T.card by omega).trans
        ((le_card_sdiff _ _).trans (card_le_card sub)))
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
      exact Nat.zero_le _
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨a,ha,fun i => mem_sdiff.mp (hm i)⟩

omit [Fintype C] in
/-- One position outside A at the small centre pays for the last arm. -/
theorem spare {k : ℕ} (I : Type) [Fintype I] (A S : Finset C) {x : C}
    (ha : A.card = k - 1) (size : Fintype.card I + S.card ≤ k)
    (present : x ∈ S) (out : x ∉ A) :
    Fintype.card I + (A ∩ S).card ≤ A.card := by
  have sub : A ∩ S ⊆ S.erase x := by
    intro y hy
    obtain ⟨p,q⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun h => out (h ▸ p),q⟩
  have bd := card_le_card sub
  rw [card_erase_of_mem present] at bd
  have := card_pos.mpr (show S.Nonempty from ⟨x,present⟩)
  omega

/-- M counts ALL non-root incidences, including the one marked row r₀
of private incidences whose individual colours must be left unchanged.
Each remaining row represents d interchangeable positions at one vertex.
The root row is inserted, then all rows are split at once. -/
theorem rebuild (M : R → C → ℕ) (r₀ : R) (z : I → C)
    (row : ∀ r, ∑ c, M r c = Fintype.card I)
    (spec : ∀ c, M r₀ c = ∑ i, if z i = c then 1 else 0)
    (A S : Finset C) {k : ℕ} {x : C}
    (ha : A.card = k - 1) (size : Fintype.card I + S.card ≤ k)
    (present : x ∈ S) (out : x ∉ A)
    (capacity : ∀ c, ∑ r, M r c ≤ Fintype.card I)
    (away : ∀ c, c ∉ S → ∑ r, M r c < Fintype.card I) :
    ∃ f : I → R → C, ∃ b : I → C,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = z i) ∧
      (∀ r c, M r c = ∑ i, if f i r = c then 1 else 0) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  obtain ⟨a,inj,avo⟩ := reserve I A (A ∩ S) (spare I A S ha size present out)
  let B : Option R → C → ℕ
    | none,c => ∑ i, if a i = c then 1 else 0
    | some r,c => M r c
  have rs (r : Option R) : ∑ c, B r c = Fintype.card I := by
    cases r with
    | none =>
      simp only [B]
      rw [sum_comm]
      simp
    | some r => exact row r
  have cs (c : C) : ∑ r, B r c ≤ Fintype.card I := by
    rw [Fintype.sum_option]
    by_cases h : ∃ i, a i = c
    · obtain ⟨i,rfl⟩ := h
      have h1 : B none (a i) = 1 := by simp [B,inj.eq_iff]
      rw [h1,Nat.add_comm]
      exact away (a i) (fun h => (avo i).2 (mem_inter.mpr ⟨(avo i).1,h⟩))
    · have h0 : B none c = 0 := sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ⟨i,hi⟩))
      rw [h0,Nat.zero_add]
      exact capacity c
  obtain ⟨f,ok,mul⟩ := rectangular B (some r₀) z rs cs spec
  let b (i : I) := f i none
  have eq (c : C) : (∑ i, if a i = c then (1:ℕ) else 0) =
      ∑ i, if b i = c then (1:ℕ) else 0 := mul none c
  have origin (i : I) : ∃ j, a j = b i := by
    by_contra h
    have bd := single_le_sum (s := univ)
      (f := fun j => if b j = b i then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [← eq,ite_eq_left rfl,sum_eq_zero (fun j _ => ite_eq_right (fun hj => h ⟨j,hj⟩))] at bd
    omega
  refine ⟨fun i r => f i (some r),b,fun i => ⟨(ok i).1.comp (Option.some_injective _),
    (ok i).2⟩,fun r => mul (some r),?_,?_⟩
  · intro i j h
    obtain ⟨l,hl⟩ := origin i
    have one : (univ.filter (fun t => b t = b i)).card = 1 := by
      rw [card_filter,← eq,← hl]
      simp [inj.eq_iff]
    exact card_le_one.mp one.le i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      j (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  · intro i
    obtain ⟨j,hj⟩ := origin i
    exact ⟨hj ▸ (avo j).1,fun r h => (show (some r : Option R) ≠ none by simp) ((ok i).1 h)⟩

#print axioms reserve
#print axioms spare
#print axioms rebuild



/-- Incidence version. The map h records the centre used temporarily.
There is no injectivity requirement on the colours of a private column. -/
theorem lifted (w : R × I → C) (h : R × I → I) (r₀ : R) (u : I)
    (ok : ∀ e e', h e = h e' → w e = w e' → e = e')
    (A : Finset C) {k : ℕ} (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ w e ∉ A) :
    ∃ f : I → R → C, ∃ b : I → C,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = w (r₀,i)) ∧
      (∀ r c, (univ.filter (fun i => w (r,i) = c)).card =
        (univ.filter (fun i => f i r = c)).card) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  let M (r : R) (c : C) := (univ.filter (fun i => w (r,i) = c)).card
  let S := (univ.filter (fun e => h e = u)).image w
  let D (c : C) := univ.filter (fun e => w e = c)
  have inj (c : C) : Set.InjOn h (D c) := by
    intro e he f hf heq
    exact ok e f heq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  have mass (c : C) : ∑ r, M r c = ((D c).image h).card := by
    rw [card_image_of_injOn (inj c)]
    simp only [M,D,card_filter,Fintype.sum_prod_type]
  have rs (r : R) : ∑ c, M r c = Fintype.card I := by
    simp only [M,card_filter]
    rw [sum_comm]
    simp
  have cs (c : C) : ∑ r, M r c ≤ Fintype.card I := (mass c).le.trans (card_le_univ _)
  have off (c : C) (hc : c ∉ S) : ∑ r, M r c < Fintype.card I := by
    rw [mass]
    apply card_lt_univ_of_notMem (x := u)
    intro hu
    obtain ⟨e,he,eq⟩ := mem_image.mp hu
    exact hc (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,(mem_filter.mp he).2⟩)
  obtain ⟨e,eq,out⟩ := escape
  have hS : w e ∈ S := mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩
  have small : Fintype.card I + S.card ≤ k := (Nat.add_le_add_left card_image_le _).trans sz
  obtain ⟨f,b,hf,mb,ib,fit⟩ := rebuild M r₀ (fun i => w (r₀,i)) rs
    (fun c => card_filter _ _) A S ha small hS out cs off
  exact ⟨f,b,hf,fun r c => (mb r c).trans (card_filter _ _).symm,ib,fit⟩

#print axioms lifted

omit [Fintype C] [DecidableEq I] in
/-- One column with no repeats outside is returned to the same vertex with
exactly the same set of true colours, still with no repeats. -/
theorem retain (v w : I → C) (iv : Function.Injective v)
    (same : ∀ c, (univ.filter (fun i => v i = c)).card =
        (univ.filter (fun i => w i = c)).card) :
    Function.Injective w ∧ univ.image w = univ.image v := by
  have eq : univ.image w = univ.image v := by
    ext c
    have hh (f : I → C) :
        c ∈ univ.image f ↔ 0 < (univ.filter (fun i => f i = c)).card := by
      simp [card_pos,Finset.Nonempty]
    rw [hh,hh,same]
  have inj : Set.InjOn w (↑(univ : Finset I) : Set I) := by
    apply card_image_iff.mp
    rw [eq,card_image_of_injective _ iv]
  exact ⟨fun a b h => inj (mem_univ a) (mem_univ b) h,eq⟩

#print axioms retain

end
end LECC.SWStarK

/- LECC_SW_STAR_K_Count.lean -/
open Finset
open scoped Classical
namespace LECC.SWStarK
noncomputable section

/-- Unequal short lists admit a prescribed root row outside the set of
colours used at the small centre. The detachable rows must all be free
to permute in this version. -/
theorem different {I C : Type} [Fintype I] [DecidableEq C] {k : ℕ}
    (B : I → Finset C) (size : ∀ i, (B i).card = k-1)
    (a b : I) (ne : B a ≠ B b)
    (S : Finset C) (cap : Fintype.card I + S.card ≤ k) :
    ∃ z : I → C, Function.Injective z ∧ ∀ i, z i ∈ B i ∧ z i ∉ S := by
  let T (i) := B i \ S
  have hall (J : Finset I) : J.card ≤ (J.biUnion T).card := by
    by_cases top : J = univ
    · subst J
      have big : k ≤ (B a ∪ B b).card := by
        by_contra! small
        have h1 : B a = B a ∪ B b := eq_of_subset_of_card_le subset_union_left
          (by rw [size]; omega)
        have h2 : B b = B a ∪ B b := eq_of_subset_of_card_le subset_union_right
          (by rw [size]; omega)
        exact ne (h1.trans h2.symm)
      have sub : (B a ∪ B b) \ S ⊆ univ.biUnion T := by
        intro x hx
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
        rcases mem_union.mp h1 with h|h
        · exact mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨h,h2⟩⟩
        exact mem_biUnion.mpr ⟨b,mem_univ _,mem_sdiff.mpr ⟨h,h2⟩⟩
      have q := (le_card_sdiff S (B a ∪ B b)).trans (card_le_card sub)
      rw [card_univ]
      omega
    by_cases pos : J.Nonempty
    · obtain ⟨i,hi⟩ := pos
      have sub : B i \ S ⊆ J.biUnion T := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
      have h := (le_card_sdiff S (B i)).trans (card_le_card sub)
      have := (card_lt_iff_ne_univ _).mpr top
      rw [size] at h
      omega
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨z,hz,fun i => mem_sdiff.mp (hm i)⟩

/-- F j comprises the exchangeable columns seen by missing ordinary row j.
This statement checks the counting threshold, not graph connectivity. -/
theorem commonColumn {R J : Type} [Fintype R] [Fintype J] [DecidableEq R]
    (F : J → Finset R) {d t : ℕ} (pos : 0 < t)
    (size : Fintype.card R = d + (t-1)) (miss : Fintype.card J = t)
    (rows : ∀ j, (F j).card = d)
    (enough : (t-1)*(t-1) < d) :
    ∃ r, ∀ j, r ∈ F j := by
  let L (j : J) := univ \ F j
  have n (j : J) : (L j).card = t-1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (F j))
    rw [card_univ,size,rows] at h
    dsimp [L]
    omega
  have lim : (univ.biUnion L).card < (univ : Finset R).card := by
    have h := card_biUnion_le (s := univ) (t := L)
    rw [sum_const_nat (fun j _ => n j),card_univ,miss] at h
    have id : t * (t-1) = (t-1)*(t-1) + (t-1) := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] using (Nat.succ_mul (t-1) (t-1))
    rw [card_univ,size]
    omega
  obtain ⟨r,_,hn⟩ := exists_mem_notMem_of_card_lt_card lim
  exact ⟨r,fun j => by_contra fun no =>
    hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,no⟩⟩)⟩

#print axioms different
#print axioms commonColumn

/-- Keep m-1 short parallel edges in the smaller instance. Their colours
protect all subsets not containing a, even when many lists are equal.
For every remaining subset we charge only its actual overlap with W. -/
theorem fromPartial {I C : Type} [Fintype I] [DecidableEq C]
    (B : I → Finset C) (a : I) (S W : Finset C) (y : I → C)
    (inj : ∀ i j, i ≠ a → j ≠ a → y i = y j → i = j)
    (fit : ∀ i, i ≠ a → y i ∈ B i ∧ y i ∉ S ∧ y i ∉ W)
    (room : ∀ J : Finset I, a ∈ J →
      J.card + S.card + (J.biUnion B ∩ W).card ≤ (J.biUnion B).card) :
    ∃ b : I → C, Function.Injective b ∧ ∀ i, b i ∈ B i ∧ b i ∉ S ∧ b i ∉ W := by
  let T := fun i => (B i \ W) \ S
  have hall (J : Finset I) : J.card ≤ (J.biUnion T).card := by
    by_cases ha : a ∈ J
    · have sub : ((J.biUnion B) \ W) \ S ⊆ J.biUnion T := by
        intro x hx
        obtain ⟨p,q⟩ := mem_sdiff.mp hx
        obtain ⟨r,s⟩ := mem_sdiff.mp p
        obtain ⟨i,hi,xi⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xi,s⟩,q⟩⟩
      have lim := (le_card_sdiff S ((J.biUnion B) \ W)).trans (card_le_card sub)
      have eq := card_sdiff_add_card_inter (J.biUnion B) W
      have := room J ha
      omega
    have ne (i) (hi : i ∈ J) : i ≠ a := fun h => ha (h ▸ hi)
    apply card_le_card_of_injOn y
    · intro i hi
      obtain ⟨p,q,r⟩ := fit i (ne i hi)
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p,r⟩,q⟩⟩
    exact fun i hi j hj => inj i j (ne i hi) (ne j hj)
  obtain ⟨b,hb,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨b,hb,fun i => ?_⟩
  obtain ⟨p,q⟩ := mem_sdiff.mp (hm i)
  exact ⟨(mem_sdiff.mp p).1,q,(mem_sdiff.mp p).2⟩

#print axioms fromPartial

end
end LECC.SWStarK

/- LECC_SW_STAR_K_Graph.lean -/
/-! From the smaller connected short-star hypothesis to an actual solution.
The ordinary witness and the support connectivity test concern the rewired graph.
-/

open Finset LECC.General LECC.Ports LECC.SWRoot
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {V E R I : Type} [Fintype R] [Fintype I]
  {k : ℕ} {A : Finset ℕ}

/-- Natural colours are restricted to the union of the used colours and A. -/
theorem liftNat (w : R × I → ℕ) (h : R × I → I) (r₀ : R) (u : I)
    (ok : ∀ e e', h e = h e' → w e = w e' → e = e')
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ w e ∉ A) :
    ∃ f : I → R → ℕ, ∃ b : I → ℕ,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = w (r₀,i)) ∧
      (∀ r c, (univ.filter (fun i => w (r,i) = c)).card =
        (univ.filter (fun i => f i r = c)).card) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  let U := A ∪ univ.image w
  let W (e : R × I) : ↥U := ⟨w e,mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)⟩
  let T := univ.filter (fun c : ↥U => c.val ∈ A)
  have eq : T.image Subtype.val = A := by
    ext a
    constructor
    · intro ha'
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ha'
      exact (mem_filter.mp hc).2
    · exact fun h' => mem_image.mpr ⟨⟨a,mem_union_left _ h'⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
  have ht : T.card = k-1 := by
    rw [← card_image_of_injective T Subtype.val_injective,eq,ha]
  obtain ⟨e,he,out⟩ := escape
  obtain ⟨f,b,good,cnt,inj,mem⟩ := lifted W h r₀ u
    (fun _ _ a c => ok _ _ a (congrArg Subtype.val c)) T ht sz
    ⟨e,he,fun hc => out (mem_filter.mp hc).2⟩
  refine ⟨fun i r => (f i r).val,fun i => (b i).val,
    fun i => ⟨Subtype.val_injective.comp (good i).1,congrArg Subtype.val (good i).2⟩,
    ?_,Subtype.val_injective.comp inj,fun i => ⟨(mem_filter.mp (mem i).1).2,fun r h' =>
      (mem i).2 r (Subtype.ext h')⟩⟩
  intro r c
  by_cases hc : c ∈ U
  · simpa only [Subtype.ext_iff,W] using cnt r ⟨c,hc⟩
  have left (i : I) : w (r,i) ≠ c := fun h' => hc (h' ▸ (W (r,i)).property)
  have right (i : I) : (f i r).val ≠ c := fun h' => hc (h' ▸ (f i r).property)
  simp [left,right]

def wired (g : E → Sym2 V) (o : R × I → V) (h : R × I → I) :
    E ⊕ (R × I) → Sym2 (V ⊕ I)
  | .inl e => (g e).map Sum.inl
  | .inr e => s(Sum.inl (o e),Sum.inr (h e))

def spoke (i : I) : Sym2 (Option I) := s(none,some i)

def original (g : E → Sym2 V) (o : R × I → V) :=
  join g o spoke (fun t => some t.2)

variable {g : E → Sym2 V} {o : R × I → V} {h : R × I → I}
  {P : E ⊕ (R × I) → Finset ℕ} {c : E ⊕ (R × I) → ℕ}

/-- Reconstruct on the original edge types, with arbitrary outside graph. -/
theorem decode (r₀ : R) (u : I)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (pr : Proper (wired g o h) c) (fit : ∀ e, c e ∈ P e)
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ c (.inr e) ∉ A) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  let w (t : R × I) := c (.inr t)
  have same (v : V) (e : E ⊕ (R × I)) :
      Sum.inl v ∈ wired g o h e ↔ atOuter g o v e := by
    cases e <;> simp [wired,atOuter,Sym2.mem_map]
  have sf : Safe g o c := fun v i j vi vj ne =>
    pr i j ⟨ne,.inl v,(same v i).mpr vi,(same v j).mpr vj⟩
  have clean (t s : R × I) (eq : h t = h s) (col : w t = w s) : t = s := by
    by_contra ne
    exact pr (.inr t) (.inr s) ⟨fun a => ne (Sum.inr.inj a),.inr (h t),
      by simp [wired],by simp [wired,eq]⟩ col
  obtain ⟨f,b,good,cnt,inj,mem⟩ := liftNat w h r₀ u clean ha sz escape
  have each (r : R) : ∃ π : I → I, Function.Injective π ∧
      ∀ i, f i r = w (r,π i) ∧ o (r,π i) = o (r,i) ∧ P (.inr (r,π i)) = P (.inr (r,i)) := by
    by_cases hh : r = r₀
    · subst r
      exact ⟨id,Function.injective_id,fun i => ⟨(good i).2,rfl,rfl⟩⟩
    have iv : Function.Injective (fun i => w (r,i)) := by
      intro i j he
      by_contra ne
      exact sf (o (r,i)) (.inr (r,i)) (.inr (r,j)) rfl (swap r hh i j).1
        (fun h' => ne (Prod.mk.inj (Sum.inr.inj h')).2) he
    obtain ⟨iff',eq⟩ := retain _ (fun i => f i r) iv (cnt r)
    have hit (i : I) : ∃ j, w (r,j) = f i r := by
      have hm : f i r ∈ univ.image (fun j => w (r,j)) := by
        rw [← eq]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      exact ⟨j,hj⟩
    choose π hp using hit
    refine ⟨π,?_,fun i => ⟨(hp i).symm,swap r hh (π i) i⟩⟩
    intro i j h'
    apply iff'
    exact (hp i).symm.trans ((congrArg (fun z => w (r,z)) h').trans (hp j))
  choose π ip tr using each
  let q : E ⊕ (R × I) → E ⊕ (R × I) := Sum.map id (fun t => (t.1,π t.1 t.2))
  have iq : Function.Injective q := by
    rintro (e|⟨r,i⟩) (a|⟨s,j⟩) he <;> simp [q] at he ⊢
    · exact he
    · obtain ⟨rfl,eq⟩ := he
      exact ⟨rfl,ip _ eq⟩
  have keep (v : V) (e) (hv : atOuter g o v e) : atOuter g o v (q e) := by
    rcases e with e|⟨r,i⟩
    · exact hv
    exact Eq.trans hv (tr r i).2.1.symm
  have safe : Safe g o (c ∘ q) :=
    fun v i j hi hj ne => sf v _ _ (keep v i hi) (keep v j hj) (fun a => ne (iq a))
  have ok : Fits spoke (fun t : R × I => some t.2) (fun t => (c ∘ q) (.inr t)) b := by
    refine ⟨fun i j a he => a.1 (inj he),?_,?_⟩
    · rintro ⟨r,i⟩ ⟨s,j⟩ ne eq he
      change some i = some j at eq
      obtain rfl := Option.some.inj eq
      exact ne (Prod.ext ((good i).1 ((tr r i).1.trans (he.trans (tr s i).1.symm))) rfl)
    · rintro ⟨r,i⟩ j hj he
      simp [spoke] at hj
      subst j
      exact (mem i).2 r ((tr r i).1.trans he)
  refine ⟨_,properJoin safe ok,?_⟩
  rintro ((e|⟨r,i⟩)|i)
  · exact fit (.inl e)
  · change c (.inr (r,π r i)) ∈ P (.inr (r,i))
    rw [← (tr r i).2.2]
    exact fit (.inr (r,π r i))
  · exact (mem i).1
#print axioms liftNat
#print axioms decode



/-- Prescribe an edge colour at one end by using Below on a proper
restriction. The far-end test is on input lists, including parallel edges. -/
theorem pinned {U F : Type} [Fintype F] {a : F → Sym2 U} {s : F → ℕ}
    {L : F → Finset ℕ} (sm : Below k (Fintype.card F))
    (nl : ∀ e, ¬(a e).IsDiag) (pr : Proper a s) (bd : ∀ e, s e < k)
    (ln : Linked a) (large : ∀ e, k ≤ (L e).card)
    (t : F) (v : U) (tv : v ∈ a t) (x : ℕ) (xt : x ∈ L t)
    (shield : ∀ i, Adj a t i → x ∈ L i → v ∈ a i) :
    ∃ c, Proper a c ∧ (∀ e, c e ∈ L e) ∧ c t = x := by
  let M (e : F) := if v ∈ a e then (L e).erase x else L e
  let T := univ.erase t
  have sh (i) (_ : i ∈ T) (hv : v ∈ a i) : k-1 ≤ (M i).card := by
    simp only [M,hv,↓reduceIte]
    by_cases hi : x ∈ L i
    · rw [card_erase_of_mem hi]
      exact Nat.sub_le_sub_right (large i) 1
    rw [erase_eq_of_notMem hi]
    exact (Nat.sub_le k 1).trans (large i)
  obtain ⟨b,hb,pb⟩ := sm.restrict (T := T) (M := M) (p := v) nl pr bd ln
    ((card_erase_lt_of_mem (mem_univ t)).trans_eq card_univ)
    ⟨s t,bd t,fun i hi vi => pr i t ⟨(mem_erase.mp hi).1,v,vi,tv⟩⟩
    sh (fun i _ hv => by simpa [M,hv] using large i)
  have on (i : F) (ne : i ≠ t) : i ∈ T := mem_erase.mpr ⟨ne,mem_univ i⟩
  have old (i : F) (ne : i ≠ t) : b i ∈ L i := by
    have z := hb i (on i ne)
    by_cases hv : v ∈ a i
    · exact (mem_erase.mp (show b i ∈ (L i).erase x by simpa [M,hv] using z)).2
    simpa [M,hv] using z
  have free (i : F) (adj : Adj a t i) : b i ≠ x := by
    intro eq
    have ne := Ne.symm adj.1
    have vi := shield i adj (eq ▸ old i ne)
    have m := hb i (on i ne)
    simp [M,vi,eq] at m
  refine ⟨fun i => if i = t then x else b i,?_,?_,by simp⟩
  · intro i j hij
    by_cases it : i = t
    · subst i
      simpa [Ne.symm hij.1] using Ne.symm (free j hij)
    by_cases jt : j = t
    · subst j
      simpa [it] using free i (LECC.Hole.flip hij)
    simpa [it,jt] using pb i (on i it) j (on j jt) hij
  intro i
  dsimp only
  split
  · next hi => exact hi.symm ▸ xt
  · next hi => exact old _ hi

variable [Fintype E]

/-- The enlarged real edge type consists of the outside graph, the
array of nonroot edges, and exactly one root edge per original centre.
Only the first two groups survive in the connected rewiring, and one
more edge is absent in the invocation of the short-star hypothesis. -/
theorem strict (r₀ : R) (u : I)
    (sm : Below k (Fintype.card ((E ⊕ (R × I)) ⊕ I)))
    (nl : ∀ e, ¬(g e).IsDiag) (s : E ⊕ (R × I) → ℕ)
    (pr : Proper (wired g o h) s) (bd : ∀ e, s e < k)
    (ln : Linked (wired g o h)) (large : ∀ e, k ≤ (P e).card)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (t : R × I) (ht : h t = u) (x : ℕ) (xt : x ∈ P (.inr t)) (out : x ∉ A)
    (shield : ∀ i, h i = u → x ∈ P (.inr i) → o i = o t) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  have low : Below k (Fintype.card (E ⊕ (R × I))) := by
    intro W D inst lt
    exact sm W D (lt.trans_le (by rw [Fintype.card_sum (α := E ⊕ (R × I))]
                                  exact Nat.le_add_right _ _))
  have loop (e) : ¬ (wired g o h e).IsDiag := by
    cases e with
    | inl i => exact fun diag => nl i ((Sym2.isDiag_map Sum.inl_injective).mp diag)
    | inr i => simp [wired]
  have protect (i) (adj : Adj (wired g o h) (.inr t) i) (xi : x ∈ P i) :
      Sum.inl (o t) ∈ wired g o h i := by
    obtain ⟨_,v,hv,vi⟩ := adj
    simp only [wired,Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact vi
    cases i with
    | inl e => simp [wired,Sym2.mem_map] at vi
    | inr i =>
      simp [wired] at vi
      have eq := shield i (vi.symm.trans ht) xi
      simp [wired,eq]
  obtain ⟨c,ok,mem,eq⟩ := pinned low loop pr bd ln large (.inr t)
    (Sum.inl (o t)) (by simp [wired]) x xt protect
  exact decode r₀ u swap ok mem ha sz ⟨t,ht,eq.symm ▸ out⟩

#print axioms pinned
#print axioms strict
end
end LECC.SWStarK


open LECC.General LECC.Ports LECC.SWRoot
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {V E R I : Type} [Fintype E] [Fintype I] [Fintype R]
  {k : ℕ} {A : Finset ℕ} {P : E ⊕ (R × I) → Finset ℕ}
  {g : E → Sym2 V} {o : R × I → V} {h : R × I → I}

/-- When exactly one position is sent to u, the list test disappears. -/
theorem one (r₀ : R) (u : I)
    (sm : Below k (Fintype.card ((E ⊕ (R × I)) ⊕ I)))
    (nl : ∀ e, ¬(g e).IsDiag) (s : E ⊕ (R × I) → ℕ)
    (pr : Proper (wired g o h) s) (bd : ∀ e, s e < k)
    (ln : Linked (wired g o h)) (large : ∀ e, k ≤ (P e).card)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (ha : A.card = k-1) (deg : Fintype.card I + 1 = k)
    (t : R × I) (uniq : ∀ e, h e = u ↔ e = t) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (P (.inr t)).card from lt_of_lt_of_le (by omega) (large _))
  have sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k := by
    have eq : univ.filter (fun e => h e = u) = {t} := by ext e; simp [uniq]
    rw [eq,card_singleton,deg]
  exact strict r₀ u sm nl s pr bd ln large swap ha sz t ((uniq t).mpr rfl)
    x hx out (fun e he _ => congrArg o ((uniq e).mp he))

#print axioms one
end
end LECC.SWStarK
```

## 附录 B　实例复核代码

Python 3.10 或更新版本，只用标准库。

```python
from itertools import product,combinations
from itertools import permutations
def normal(edges,lists,cols):
    seen=set()
    for (a,b),L,c in zip(edges,lists,cols,strict=True):
        assert c in L and (a,c) not in seen and (b,c) not in seen
        seen.update([(a,c),(b,c)])
edges=['pa','pb','av','bv','ax','by','xy','vx']
L=['13','14','134','134','123','124','245','456']
normal(edges,len(edges)*['123'],'12233121')
normal(edges,L,'34132145')
H=['fv','fv','ux','fy','xy','vx']
normal(H,len(H)*['123'],'233121')
normal(H,L[2:],'131245')
assert not any(c!='1' and e!='2' and a not in '1'+c and b not in '2'+e and a!=b for a,b in product('13','14') for c,e in ['13','31'])
print('6.2 pass')
tot=0
for d in [3,4]:
    k=d+1; A=set(range(d)); rows=range(d)
    E=[(f'q{i}',f'v{j}' if j else f'w{i}') for i in rows for j in rows]
    lists=[A|{d+j if j else 2*d+i} for i in rows for j in rows]
    K=[(f'w{i}',f'w{j}') for i,j in combinations(rows,2)]
    LK=[set(range(3*d+k*j,3*d+k*(j+1))) for j in range(len(K))]
    arm=[('p',f'q{i}') for i in rows]
    ordinary=[(i+j)%d if j else d for i in rows for j in rows]+[(i+j)%d for i,j in combinations(rows,2)]+list(rows)
    normal(E+K+arm,[range(k)]*(len(E)+len(K)+d),ordinary)
    full=[(i+j)%d if j else 2*d+i for i in rows for j in rows]+[min(T) for T in LK]+list(rows)
    normal(E+K+arm,lists+LK+[A]*d,full)
    count=0
    for i in rows:
        for z in product(*lists[i*d:(i+1)*d]):
            B=lists[:]
            for j in rows:B[i*d+j]=B[i*d+j]-{z[j]}
            x=next((p for p in permutations(A) if all(p[j]!=z[j] for j in rows)),None)
            if x is None:
                assert len(set(z))==1 and z[0] in A
                x=[z[0],*sorted(A-{z[0]})]
            C=[x[(j+h-i)%d] for h in rows for j in rows]
            if C[i*d]==z[0]: C[i*d]=2*d+i
            normal(E+K,B+LK,C+[min(T) for T in LK])
            assert all(h==i or set(C[h*d:h*d+d])==A for h in rows)
            count+=1
    print('k',k,'omissions',count)

# 6.3. Enumerate every labelled rewiring of the stated ordinary rows.
for d in (2,3,4):
    k=d+1; I=range(d); J=range(2,d); A=set(I); F=tuple('f'+str(i) for i in range(1,d))
    def q(i):return 'q'+str(i)
    def w(i):return 'w'+str(i)
    def z(i):return 'z'+str(i)
    def v(c):return 'v'+str(c)
    def y(c):return 'y'+str(c)
    def X(i):return d+i
    def Y(i):return 2*d+i
    def T(c):return 3*d+c
    arms=[('p',q(i),i,A,i) for i in I]
    loc=[(q(i),v(c),(i+c)%d,A|{T(c)},(i+c)%d) for c in J for i in I]
    loc+=[(q(i),w(i),(i+1)%d,A|{X(i)},X(i)) for i in I]
    loc+=[(q(i),z(i),d,A|{Y(i)},Y(i)) for i in I]
    def fresh(a,b,row,s):
        h=10*d+k*len(ext)
        ext.append((a,b,row,s|set(range(h,h+k-len(s))),h))
    ext=[]
    for i in I:fresh(w(i),z((i+1)%d),i,{X(i),Y((i+1)%d)})
    for c in J:
        fresh(v(c),y(c),d,{T(c)});fresh(y(c),w(c),c-1,set())
    def check(rows,cs):
        edges=[r[:2] for r in rows]
        normal(edges,[range(k)]*len(rows),[r[2] for r in rows])
        normal(edges,[r[3] for r in rows],cs)
    G=arms+loc+ext
    assert all(len(r[3])==k-(r[0]=='p') for r in G)
    check(G,[r[4] for r in G])
    orders=[list(permutations(F))]*d+[list(permutations(F+('u',)))]
    total=0
    for o in product(*orders):
        assign=list(map(iter,o))
        E=[(next(assign[t]),r,t,L,a) for _,r,t,L,a in loc]
        centres={r:l for l,r,*_ in E if r[0] in 'wz'}
        j=next(i for i in I if centres[z(i)]=='u')
        b=next(i for i in I if centres[z(i)]==centres[w(j)])
        assert j!=b
        outside={w(j):X(j),**{z(i):Y(i) for i in I if i!=b}}
        free=[(l,r) for l,r,*_ in E if r not in outside]
        used={a:set() for e in free for a in e}
        fill={}
        def solve(pos):
            if pos==len(free):return True
            l,r=free[pos]
            for a in A-used[l]-used[r]:
                used[l].add(a);used[r].add(a);fill[pos]=a
                if solve(pos+1):return True
                used[l].remove(a);used[r].remove(a)
            return False
        assert solve(0)
        seq=iter(fill[i] for i in range(len(free)))
        cs=[outside[r] if r in outside else next(seq) for l,r,*_ in E]
        assert all(cs.count(c)==d-1 for c in A)
        ec=[r[4] for r in ext]
        ec[b]=X(b);ec[(b-1)%d]=Y(b)
        for c in J:ec[d+2*(c-2)]=T(c)
        check(E+ext,cs+ec)
        forbidden={a:set() for e in ext for a in e[:2]}
        for e,color in zip(ext,ec):
            for a in e[:2]:forbidden[a].add(color)
        choices=[L-forbidden.get(r,set()) for l,r,_,L,_ in loc if l==q(b)]
        assert len(choices)==d and all(B==A for B in choices)
        total+=1
    print('6.3 k',k,'labelled rewirings',total)
```
