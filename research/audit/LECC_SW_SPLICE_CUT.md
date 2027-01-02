# 同行二边割的严格缩图　一个任意异表星、强制桥与两岸重选

独立分支 LECC_SW_SPLICE_CUT。问题与范围由陈冯鹏宇的主线对话指定，推导、编程和自查由 Codex 完成。未独立审查。一般静态 LECC 与任意二边割仍未解。本文末附可单独编译的 Lean 源和标准 Python 检查程序。

在线检查　完整静态表先给定。允许重选普通行、改辅助图的表、再选原图内解。  
核定向检查　只在明确的二部余图上用稳定匹配。一般外图只用普通见证和严格少边权限。  
DP 检查　不同边的真色同名关系贯穿两次匹配、两端复制和串联。任意对应不保这些条件。

## 1　实际排除了什么

固定 $k\ge3$。若存在有普通正常 $k$ 边染色而某份全长表无解的有限无自环多重图，取其中实边数 $M$ 最少的一个。平行边逐条计数。可把列表截到恰 $k$ 项。唯一用的小图权限是严格少于 $M$ 条边且有普通 $k$ 边染色的任意图，对任意全长表有解。不用同阶改表，不用正则化后的更大图求列表解，也不需要先按其他指标极小。

删去两条割边。记待替换的内岸为 $H$，内边数为 $h$，端点为 $x,t$。外岸为 $G_0$，相应外端为 $u,v$，割边依次为 $ux,vt$，表为 $P,Q$。本稿的同行要求只需 $G_0$ 有一份普通 $k$ 边染色，$u\ne v$ 且两点同缺一行。原图两割边曾同行即足够。内部端口按两条独立新叶边理解，实际端色 $a,b$ 指两条原割边的真色。说“接回”总要求同一份 $H$ 解同时避开两端指定色。

**主定理。** 假定 $H$ 连通二部，二分为 $X,Y$，$x\in X,t\in Y$。计入两条端边后最大度至多 $k$。在 $Y$ 上，除至多一个点 $w$ 外，每点关联的**内部边**各用本点的一张 $k$ 表，点与点之间任意。$w$ 的关联表完全任意，允许 $w=t$。没有共同色条件，$P,Q$ 任意。若外端满足上面的同行要求且 $h\ge k$，则**这样的岸在最少边坏例中不存在**。可同时交换两部与两端。外图允许非二部，无须另一岸满足任何表条件。

换去 $H$ 和两条割边，代价恰为 $k+1$ 条实边，严格少 $h-k+1$ 条。必要时先把内岸从一条必经的桥处分成两段，再将两段合计压到这个代价。只取一份小图解。见第 3 至 6 节。

- **满度推论。** 若某岸每个点计割边后度数都是 $k$ 且该岸二部，则 $k(|X|-|Y|)$ 等于两部口数之差，故两口必分居两部，点数为偶。每一普通行在该岸的出口数为偶，所以两条割边同行。若该岸连通且至少四点，两部上的异表星数必须**分别至少二**。一颗星只要其内部边表不全相等便计一次。
- **非二部推论。** 第 4 节可直接处理某些非二部岸。特别是满度且能取独立集 $Y$ 满足 $|V(H)\setminus Y|-|Y|=2$，所有 $Y$ 星各自同表，两端均在 $V(H)\setminus Y$ 时，$h\ge k$ 即排除。独立集外的全部边可逐条异表。
- **最短岸。** 对有内边且两内端不同的同行割，$h\le k-1$ 时，最小性只留下 $k-1$ 重平行束。第 7 节用外岸同色支撑的连通性再排掉一部分。未把等边数替换算成归纳。

**另一项下降。** 第 8 节处理任意图上只可能拒绝若干同色对的内岸。以外岸支撑分量的匹配作为可检验条件，无须内岸满足星条件。三色只拒绝两个对角的旧障碍上，任取两种被拒色的外端支撑分量，只要有一对没有共同实边就可下降。

旧稿 [LECC_PORT_TRANSFER §§7–9](LECC_PORT_TRANSFER.md#onebundle) 已给关系判据、串联封闭、单束构件和重选一端的请求引理。本稿的结构进展是证明上述整类真实岸满足这些判据，特别是处理例外星不在端点、其同行位置又可能唯一的情况。两遍匹配来自 [JOINT_BOUNDARY_EXCHANGE §2](JOINT_BOUNDARY_EXCHANGE.md)，适用范围在下文重证。与 [LECC_HOLE_SPLICE](LECC_HOLE_SPLICE.md) 的三边界共同色匹配不同。本稿没有给出任意二部关系的单束刻画，也不使用 三色串并联矩阵报告 的大规模封闭性计算。

## 2　怎样让剩余同表星同时完成

取一张二部多重图，点为 $X,Y'$，每条边已有正常普通行号 $i(e)\in[k]$。每个 $y\in Y'$ 的所有边同表 $B_y$，大小 $k$。点 $p\in X$ 有禁色集 $F_p$。若可以把真色分到 $k$ 批，使每个 $F_p$ 中的颜色各在不同批，且各批号都是 $p$ 处二部余图未用的普通行号，则存在同时避开所有禁色的正常列表解。

使用时，先染好若干整颗星及其他边。只在 $X$ 处读取它们的真色作为禁色。只要这些位置上**相同真色总属同一普通行**，即可按行分批。同行位置可以使用不同真色。共点位置的普通行互异，故已有颜色合法，禁色满足上条条件。

证明如下。把 $B_y$ 的第 $r$ 批的 $m_{yr}$ 种色暂编为 $(r,1),\ldots,(r,m_{yr})$。每轮在参与边中选稳定匹配，$X$ 偏好小行，$Y'$ 偏好大行。可让 $X$ 逐边提议，另一端暂留最优并拒绝其余。拒绝过的边不再提出，有限终止。落选参与边必在至少一端有更优获选边。平行边按身份比较。

先按 $r=k,\ldots,1$ 处理各首名 $(r,1)$，只让尚空、临时表含该名、$i(e)\ge r$ 且 $X$ 端原余图行集中有 $r$ 的边参与。以后处理其余名字，尚空且有此名的边均参与。每轮匹配染当轮名字并移出。若最后有空边 $py$，行号为 $i$，让它的 $k$ 个临时名字分别占据 $p$ 端小于 $i$ 或 $y$ 端大于 $i$ 的一个行位，共仅 $k-1$ 个位置，包含原本无边处。

1. 参加过的名字由更优获选边占一个行位。
2. 首名 $r\le i$ 因 $p$ 缺行未参加，取 $p$ 的空位 $r<i$。
3. 首名 $r>i$ 若 $y$ 缺该行，取该空位。否则 $y$ 的原第 $r$ 行边此前不能参加，本轮参加且在对端最优。因此 $y$ 必获得一条行号至少 $r$ 的边，取该边行位。

空位互异，获选边只用一次，矛盾。随后逐批恢复真色。第 $r$ 批内令第二下标 $j$ 作行号，按任意顺序逐真色为允许且尚空的边取稳定匹配。每边在 $y$ 端至多 $m_{yr}-j$ 条更优边，另一端至多 $j-1$ 条。若被禁一色，该端原来缺第 $r$ 行，所以没有首名，后一上界降至 $j-2$。本边可用色数始终严格大于更优邻边总数，故不会留空。不同批真色不交。

## 3　只需保证的两种端色关系

记
$$
 B_T(a,b) \iff (a\in T\ \land\ b\in T\Rightarrow a=b),\qquad |T|=k .
$$
它恰是两条端边夹着 $k-1$ 条同表 $T$ 平行边的可行条件。实际单束能用的 $T$ 色至少有 $k-1$ 个，当且仅当两口合计至多占去一种 $T$ 色。

对任意不超过 $k-1$ 张 $k$ 表，同时避开 $a,b$ 去取互异代表。失败只能是恰有 $k-1$ 张、全同为某张 $T$ 且 $a,b$ 是其中两个不同色。每张至少余 $k-2$ 项，Hall 失败只能是全集的并只有 $k-2$ 项，回加两色即得。见 Lean 的 `apart`。

若 $H$ 能实现 $B_T$ 中全部端色对，用一束替换即可。外端保持原端表 $P,Q$，两端普通行取外部共同缺行，束用其余行。若 $H$ 只保证以下条件，仍只付一束的代价，但要允许换表和重选一端。
$$
 R(a,b)\iff \exists z\in C,\quad B_S(a,z)\land B_T(z,b),
 \qquad |S|=|T|=|C|=k .
$$
第 6 节直接证明这一步。这里 $C$ 可以是内桥的原表。


## 4　无需二部内岸的情形及例外星在端点的情形

令 $V(H)=X\sqcup Y'$，其中 $Y'$ 独立且各星分别同表，两个端点都在 $X$。对带叶端的 $H$ 给一份普通见证，两条端边同行 $r$。假定对每个 $i\ne r$，所有属于第 $i$ 行的 $X$ 内边列表一致，允许该行在 $X$ 内为空。第 $r$ 行的 $X$ 内边可以逐条异表。

给每个非空的非 $r$ 行在 $X$ 内取一种代表色，同行的这些内边均用该色。要求代表色互异且避开 $a,b$。第 3 节说明，只要出现的行数不足 $k-1$ 或其代表表不全相同，所有 $a,b$ 均可。其余情形能保证 $B_T$，$T$ 为公共表。然后每条第 $r$ 行的 $X$ 内边各自在原表中避开已取至多 $k-1$ 种代表色，彼此可以重复。两个端色也标为第 $r$ 行。第 2 节同时补全 $Y'$ 诸星。由此，$h\ge k$ 时直接适用单束替换。若所有端色对都允许，直接删去本岸，在外图取解后两端各自重选即可。

若全岸计端边后满度，$|X|=|Y'|+2$，同行由偶阶性给出。除 $r$ 外每行恰有一条 $X$ 内边，第 $r$ 行没有。故得第 1 节非二部推论。

回到主定理。$H+xt$ 是最大度至多 $k$ 的二部多重图，普通二部边染色定理给 $k$ 行。把新添实边切开，正好是同行的两端。若 $t$ 是唯一可能的异表星，把 $t$ 移入上文的 $X$，此时 $X$ 内边正是原来 $t$ 星的边，于每个非 $r$ 行至多一条。特别地，若 $t$ 星不全同表，所有端色对均能接回。若 $t$ 星同表 $T$，至少保证 $B_T$。这也处理了完全没有例外星的情形。

**异行的附带结论。** 若原两割边异行，且 $H$ 二部、两端分处两部、除 $t$ 外的 $Y$ 星各自同表，则可以直接缩成两臂星，只须 $h>0$。此时需另一份内岸见证，端边普通行分别为 $r\ne s$，原图所给见证已足够。缩星解给出 $a\ne b$。在 $t$ 星取互异代表，第 $r$ 行只避 $b$，其他行避 $a,b$。若 $r$ 行不出现，至多 $k-2$ 条边。若出现，其余表至少 $k-2$ 项，第 $r$ 行至少 $k-1$ 项。故 Hall 总成立。在 $X$ 一端，唯一额外禁色 $a$ 只可能与第 $r$ 行代表同名。依第 2 节完成。外端可共点。这里未证明在异行时能再放宽到内部另一个异表星。

## 5　例外星在内部时，普通匹配决定怎样拆岸

现在 $w\ne t$，$w$ 星的表不全相同，$t$ 星同表 $T$。封口图记为 $H+f$，$f=xt$ 是一条新实边。用一个左右互换的副本，将每点与副本对应点间补上恰好所缺的平行边数，得到 $k$ 正则二部多重图 $K$。只用 $K$ 取**普通完美匹配**。不为它调用任何列表可染性结论。原 $w$ 上补出的槽任配 $k$ 表，原星已有的差异不会消失。原 $t$ 上除 $f$ 外补出的槽均用 $T$。

令 $F$ 为 $w$ 的 $k$ 条有身份实边中，与 $f$ 共属某个完美匹配的那些边。$K$ 可分为 $k$ 个完美匹配，故 $F$ 非空。每个入选的匹配都可以指定为第 $r$ 行，剩下的正则二部图再分行即可。

### 5.1　至少两个可选位置

给定 $B_T(a,b)$。先选特殊位置 $i\in F$。令 $A_i$ 为该位置的表。可取 $z\in A_i$，使
$$
 |\{a,b,z\}\cap T|\le 1.
$$
若 $A_i\ne T$，选 $A_i$ 中不属于 $T$ 的色。否则有已占的 $T$ 色就复用它，若无则任选。令 $w$ 的该边用 $z$。要为其余 $k-1$ 条边取互异代表，避开 $a,z$。若每个 $i\in F$ 都失败，则对每个这样的 $i$，删去它后其余表全部相同。取两个不同的 $i$，因为 $k\ge3$，余下两族有共同位置，故整个星同表，矛盾。这里第二端色 $b$ 不必从 $w$ 的所有表中删除。它只在 $t$ 处使用。

选成功的位置及其对应普通分解。其余代表按行记为 $y_j$，$j\ne r$。从 $T\setminus\{a,b,z\}$ 中取 $k-1$ 色给 $t$ 的非 $r$ 行，凡其中也出现为 $y_j$ 的颜色都安排在同一行 $j$，其余任意配齐。如此得到 $d_j$，且 $d_i=y_j$ 必有 $i=j$。关键在 $t$ 的各表相同，允许事后排位置。见 Lean 的 `special` 与 `align`。

丢掉副本和补边，只保留原 $w,t$ 内部实边上的这些指派。在 $X$ 各点读到的真色来自 $w,t$ 的已着色边和 $x$ 的端色 $a$。$a,z$ 都标 $r$，其他各代表都避开它们，跨星同色只发生在同行。$b$ 不在 $X$ 出现为端边色，$t$ 的已着色内边又都避开了它。第 2 节填完其余 $Y$ 星。故 $H$ 至少实现 $B_T$，一次单束调用足够。

### 5.2　只能选一个位置，必有一条真正的内桥

设 $F=\{e\}$，$e$ 的 $Y$ 端为 $w$。在 $K$ 中删去 $x,t$ 并删去边 $e$，不可能有完美匹配，否则加回 $f$ 得到另一种选择。两部等大，故存在 $U\subseteq Y(K)\setminus\{t\}$，其在删后图中的邻集 $N$ 满足 $|N|\le |U|-1$。设 $B=N\cup\{x\}$。从 $U$ 发出的边除可能的 $e$ 外全部到 $B$。$B$ 的容量中已经有一位被来自 $t$ 的 $f$ 占用，故
$$
 k|U|-1\le |E_K(U,B)|\le k|B|-1\le k|U|-1 .
$$
全取等。$e$ 必从 $U$ 走到 $B$ 外，$f$ 是唯一反向跨边。因此 $U\cup B$ 与其余部分间恰为 $e,f$ 两条实边。此步在 Lean 中是 `forced`，失败前提写作删点删边后的邻集没有互异代表。

回到原 $H$，$x,w$ 同侧，$t$ 在另一侧。由于 $H$ 连通，有一条原图 $x$ 到 $t$ 的路，而 $f$ 不在 $H$。因此 $e$ 必是**原内边**，不能是补出的边。它是分开两端的桥。记 $e=wq$，$q\in X$。左段以 $x,w$ 为内端，右段以 $q,t$ 为内端。左段只有 $w$ 可能是异表星，右段没有异表星。两段均用第 4 节端点版本，得到两张 $k$ 表 $S,T$ 所给的单束保证。若某段允许任意端色，则任取一张 $k$ 表作保证。$C=L(e)$，同一个 $z\in C$ 给桥的两端。由此已证 $R(a,b)$ 足以接回。

这里完全可以先于列表解做二部匹配检验。编排普通见证时可以在读到 $a,b$ 后选择 $i$，但小图只用外端共同行和事先选定的表。


## 6　桥两段合起来只付一束

以下是 [旧稿 §§7.2、9.1](LECC_PORT_TRANSFER.md#onebundle) 的两段直接证明，便于核验所付边数。若 $C$ 有色在 $S\cup T$ 外，用它给桥即允许所有端色。否则 $C\subseteq S\cup T$，取
$$
\begin{aligned}
 A&=(P\setminus S)\cup((C\cap S\cap P)\setminus T),\\
 B&=(Q\setminus T)\cup((C\cap T\cap Q)\setminus S),\\
 D&=C\cap S\cap T\cap P\cap Q.
\end{aligned}
$$
$A$ 的每色可作左端并允许右端任意。若在 $P\setminus S$，只须在 $C$ 中找一个与右端通过 $B_T$ 的色，$C=T$ 时可复用落在 $T$ 内的右端色，$C\ne T$ 时可取 $T$ 之外。若在第二项，桥直接取该色。$B$ 对称。$D$ 的每色可同时作两端及桥色。

有 $D\cap(A\cup B)=\varnothing$，且
$$
 |A|+|B|+|D|\ge k .
$$
事实上，$C$ 中没有被两项括号内的第二部分或 $D$ 算到的色，必在 $S\setminus P$ 或 $T\setminus Q$ 中。它们的基数分别是 $|P\setminus S|,|Q\setminus T|$。$A,B$ 重合的色按左右端两次计。此步是 Lean 的 `serial`。

从三组中截取总计 $k$ 项，仍沿用原记号。若所有端色皆可，直接令 $A=P,B=D=\varnothing$。取两组互不相交的新色 $E,F$，大小为 $|A|,|B|$。从外端 $u,v$ 各接一条边到两个不同新点，新点间放 $k-1$ 条平行边，依次给三处表
$$
 A\cup D\cup F,\qquad D\cup E\cup F,\qquad B\cup D\cup E.
$$
端边取外端的普通共同缺行，平行束用其余行。每张表恰 $k$ 色。图有 $M-h-2+k+1<M$ 条边，故有一份列表解。左端若取 $A$ 中色，只保留这个端色，右端从原表 $Q$ 避开外部至多 $k-1$ 色重选。右端取到 $B$ 对称。否则两色都在束表中，必须相同，因而同属 $D$。三种情况均能用上面的规则找到桥色，分别补内部。外岸的同一份内部实边解始终不变。

这是 Lean 的 `strictSerial`。只保证 $B_T$ 的场合直接用原端表和中间束表 $T$，见 `strictOne`。两者都不要求能从任意一份外图解接回。也不把两次独立取解当成同时满足。

**这个量词差异可实际发生。** 取 $k=3$，内岸为立方图删一条边，所有内表和两端表均为 $123$。两外端各再接两条叶边，也均用 $123$。外图可以在一端恰剩 $1$，另一端恰剩 $2$。内岸八点满度，每色出口数必须为偶，故这份外解不能接回。缩图普通同行可染，所取缩图解保证两端同色。此例只说明不能预定任意外解。

## 7　最短岸的进一步限制

任一内边在删掉它的一份解中，其他邻边要用遍其 $k$ 个表色，否则直接补回。邻边数至多 $h-1+2$。因此 $h\ge k-1$，等号时每条内边必须同时接触两个端口。对于不同的 $x,t$，它们全是 $xt$ 平行边。若这 $k-1$ 张表不全相同，第 3 节允许任意两色，直接删岸即可。以下设它们全同为 $W$。

给出一个仍然严格少边的外部检验。设
$$
 A=P\setminus W,\quad B=Q\setminus W,\quad D=P\cap Q\cap W,\quad
 \ell=|W\setminus(P\cup Q)|.
$$
对 $c\in A\cap B$，考察**只在 $G_0$ 内**由列表含 $c$ 的边组成的支撑图。令 $b$ 为其中使 $u,v$ 连通的颜色数。则坏例必须满足
$$
                    b\ \ge\ \ell+1. \tag{1}
$$

**手证。** 每个 $A$ 色只要求在 $u$ 缺，每个 $B$ 色只要求在 $v$ 缺，每个 $D$ 色要求同时缺。任一项成功即能接回，单端成功时另一端贪心重选。将外岸同一真色在不同支撑连通分量上的出现分别换成不同新名。同一端点处同一真色的所有出现都保留同名，故任意解可反解。若某项在所需的单端根本不出现，外岸任取一份解即成功。对 $D$ 中每一色把它在两个端点对应的名字统一，未出现的一端不加约束。不同真色的名字保持不交。单端要求各有自己的分量名。唯有连通的 $A\cap B$ 色被迫把两个单端要求计为同一个名。所需名称共
$$
 |A|+|B|+|D|-b=k+\ell-b.
$$
若至少 $k$，在 $uv$ 间加**一条边**，取其中 $k$ 个名称作表，普通行取共同缺行。小图只用 $|E(G_0)|+1<M$ 条边。按新边所取名称，至少一项成功。对连通的重复名，两端都缺，任择一端即可。删边反解后能填回原束，矛盾。式 (1) 得证。

这个检验沿用 [全长表档案的分量重命名](LECC_FULL_DOSSIER.md#proxyjoin) 思路和 [单边重选](LECC_PORT_TRANSFER.md#onebundle)，把重名损失精确落到外部的实际同色路径上。例子取 $k=3,W=123,P=124,Q=134$，其中 $123$ 表示集合 $\{1,2,3\}$，其他类似。两口的直接真名总共只有 $1,4$，若外图的 $4$ 支撑不连两端，分开得到三个可用名。若支撑连通，该检验本身无结论。原图坏性还要求每份外图解在两端都用 $4$，并在至少一端用 $1$。没有用等边数的辅助束来否定这种可能。

## 8　不预设外岸解的双端检验

本节独立于二部星条件，直接处理旧稿 §8.1 的反例所暴露的缺口。内岸 $H$ 与外图 $G_0$ 都可非二部，仍要 $u,v$ 不同且同缺一个普通行，$h\ge k$。设 $C\subseteq P\cap Q$，内岸可以接受 $P\times Q$ 中除 $\{(c,c):c\in C\}$ 外的全部对。允许它还接受其中一些对。$C$ 在本节表示可能拒绝的对角，和第 6 节的桥表无关。

**只查外图的原始列表。** 对 $p\in\{u,v\}$ 及 $c\in C$，取外图中列表含 $c$ 的边组成的子图，记录含 $p$ 的连通分量 $K(p,c)$，孤点按空边集处理。记录带有色名 $c$。同色同分量只记一次。建辅助简单图 $\Gamma$，点为这些记录，两个记录之间连边当且仅当它们的色名不同、分量的**实边集不交**。允许它们共点。记最大匹配大小为 $\nu$。

**定理。** 若
$$
                     2|C|\le k+\nu ,                  \tag{2}
$$
则原实例可染。更准确地说，任何大小至少 $2|C|-k$ 的一份匹配就够。最少边坏例必须有 $\nu\le 2|C|-k-1$。此式在 $\nu=0$ 时恢复 [LECC_PORT_TRANSFER §9.3](LECC_PORT_TRANSFER.md#onebundle) 的基数障碍，在有不交分量时多得到一个可以实际兑现的项数。该检验不枚举外岸解。

**构造换名。** 每条匹配边的两个分量共同分配一个独占的新名 $d$。在各分量的每张外表中只把它自己的那个色改成 $d$，别的出现不动。空分量不改任何表。因为同一匹配边的两个分量没有共同实边，每张表中的替换仍是单射，表长不减。给定同一端点和同一原色，所有列出它的关联边都属同一支撑分量，所以改名一致。即便不同支撑分量共点，新冲突也只会收紧条件。于是从新表的一份正常解逐边解码，必定得到旧表的正常解。不同匹配边用不同的新名，所有 $C$ 外的颜色不变。

**只调用一份小图解。** 取第 6 节的三类请求，左端 $P\setminus C$，右端 $Q\setminus C$，双端为所取匹配的所有新名。三组总项数为 $2(k-|C|)+\nu$，按式 (2) 能选满 $k$ 项。以换名后的外图为底，照第 6 节加两臂及一束，只用 $k+1$ 条边。一份解保证至少一项成功。解码成外图原解后，若成功的是单端请求，另一端随便重选就避开了被拒的对角。

若成功的是双端请求 $d$，其两端都缺 $d$。解码后，设相应的两个不同原色为 $c,c'$，各在其记录端点缺失。两个记录端点可相同。每端可用的原口表色集非空。若所有可选组合都失败，这两个非空集的笛卡尔积只能落在 $C$ 的对角中，因此两个集合都只能是同一个单元集。但 $c,c'$ 都在 $P\cap Q$ 且分别可用，矛盾。由此取得的确是**同一份外图解上**可接回的一对。旧稿的直接单束关系未必成立，这里借用了外图上的列表信息。

Lean 的 `strictMerge` 以逐边单射、相邻同名一致、$C$ 外保留、双端新名各有两个不同的原色记录为前提，已验证换表后的调用、解码、双端重选和整图拼接。由 $\Gamma$ 匹配生成这组前提是上述手证。

### 三色的具体限制

若 $k=3$、$P=Q=012$、$C=\{0,1\}$，则只要任一 $0$ 记录与任一 $1$ 记录没有共同实边，即可严格下降。故在坏例中，对所有 $p,q\in\{u,v\}$，必有
$$
                 E(K(p,0))\cap E(K(q,1))\ne\varnothing .
$$
这要求一条同时列出 $0,1$ 的实边，分别沿 $0$ 支撑通向 $p$、沿 $1$ 支撑通向 $q$。不同端点组合所需的边可以相同。若两色的支撑都不连外端，上述四组交集两两边不交，至少需要四条同时列出这两色的边。若两个支撑都连外端，则只要求至少一条这样的边，仍有未决情形。

## 9　证据与未闭合处

**界限。** $k=3$ 时，仅仅把“至多一颗异表星”放宽成两颗，就不能保证第 3 节所用的端色关系。沿用 [LECC_PORT_TRANSFER §8.1](LECC_PORT_TRANSFER.md#antidiag) 的二部例。令两口表均为 $012$。两个中心间有两条线路，均从一条 $012$ 单边开始，经两条同表平行边，再以一条 $013$ 单边结束。两束各自用 $123,023$。在每一部均有两个异表星，中心本身同表。可行矩阵恰为
$$
\begin{pmatrix}0&1&1\\1&0&1\\1&1&1\end{pmatrix}.
$$
这可以直接逐边检查。单束条件总允许相同真色，因而失败。串联判据也不能包进此关系。能让另一端任取的左、右色各只有 $2$ 这一种，而可用对角也只有 $(2,2)$，无法提供第 6 节中 $D$ 与两组不交的三项。此例本身可染，既非一般猜想反例，也没有排除其他替换。

**小范围计算。** 附录 Python 枚举三色时两部各三点、两端固定为各部第一个点的连通内岸，计端边后全三度。重数矩阵保留点标号。$Y$ 第二点作可能的异表星，另两点各自同表。表从四种三元子集独立选取，故每图 $4^5$ 份，包含例外星实际同表的情况。对 $4^2$ 个实际端色对，仅对证明保证的项调用独立的原边约束回溯。唯一位置时只测试两段条件，若左段余表不同则放宽左段。没有抽样外图或假定表色域一般只有四种。

| 可与封口边同匹配的实边数 | 带标号矩阵 | 列表配置 | 保证接回并经回溯确认的端色对次数 |
|---|---:|---:|---:|
| 1 | 8 | 8,192 | 124,928 |
| 2 | 13 | 13,312 | 133,120 |
| 3 | 2 | 2,048 | 20,480 |
| 总计 | 23 | 23,552 | 278,528 |

**Lean 的确切范围。** 独立文件 `LECC_SW_SPLICE_CUT.lean` 使用项目 `GeneralListEdgeColoringSpec`、`LECC_STAR_PORTS`、`LECC_PORT_TRANSFER`。同目录 `LECC_SW_SPLICE_CUT_check.py` 为上表检查程序。附录合并版包含前两个项目文件和第三个中实际需要的 Bundle 部分。独立文件及合并版均用 Lean 4.35.0 与相同版本 Mathlib，单线程、警告视为错误。以下八项的 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。

| 新声明 | 已入内核的范围 |
|---|---|
| `apart` | $k-1$ 张或更少的表避开两色的 Hall 失败形状 |
| `special` | 两个可选位置、非同表星时，选定第 $r$ 行实边和该星全部颜色 |
| `align` | 同表星对齐，所有跨星同色的非 $r$ 行编号一致 |
| `forced` | 正则二部多重图删去封口两端和指定实边后没有互异代表，推出恰为两边的割，包括割的方向 |
| `serial` | 两段列表与中间表产生足够的实际单端或双端请求 |
| `strictOne`、`strictSerial` | 给定外图普通共同缺行及内岸满足相应关系的显式 `lift` 前提，按实边数调用 `Smaller`，产出 `join` 上一份完整解。后者包括保留一端、另一端重选 |
| `strictMerge` | 给定逐边换名证书，实际改外图列表、调用一次小图并逐边解码。允许两个真色要求落在同一外点 |

第 2 节的两遍匹配、把二部图补度并提取位置集合、将实际各星解组装成 `lift`、第 7 节同色路径检验和第 8 节从分量匹配构造换名仍为手证。未将主定理整体记作 Lean 验收。所有计算已结束。

**下一处具体缺口。** 即使在上述三色两异常星例中，拒绝的也是两个对角。若固定外岸的每份解都只给出这两个被拒对角之一，则每份外岸解在两端的可用集都必须是同一个单元，且落在 $\{0,1\}$。按旧稿 §9.3，两种单元都要曾出现，且两端始终用 $2$。这里内岸八条边足够支付该旧界。第 8 节再要求所有跨色记录的支撑相交。尚缺的是在这些相交条件都满足时，怎样用合计少于十条边的普通可染替代图，取得一份外岸解打破同步，或者推出这样的外岸本身违反较小图权限。此处没有现成保证。一般多异表星、最短同表束通过式 (1) 的余例，以及无此割的一般图都未解。


## 10　查新及依赖

本轮直接联网查询 [arXiv 美式](https://export.arxiv.org/api/query?search_query=all%3A%22list%20edge%20coloring%22&sortBy=submittedDate&max_results=20)、[英式](https://export.arxiv.org/api/query?search_query=all%3A%22list%20edge%20colouring%22&sortBy=submittedDate&max_results=20)，另各自加查 2-edge-cut、two-terminal、multipole、edge cut、boundary 或 precoloring extension。两组限定查询均返回零条。查 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)、[专项](https://data.palomar-registry.org/api/v1/results?q=two%20edge%20cut)，一般检索修订 4680。查 GitHub 两种拼写的[美式仓库](https://api.github.com/search/repositories?q=%22list%20edge%20coloring%22&sort=updated&per_page=25)和[英式仓库](https://api.github.com/search/repositories?q=%22list%20edge%20colouring%22&sort=updated&per_page=25)，另查两端口。GitHub 专项仓库请求及 Goldbach 目录接口返回 403。可读的原始文件和主线本轮缓存仍可核对。有限查新未核得一般静态证明、反例或直接解决本稿交界问题的定理。不据此主张首创。

- [Goel 两端口原稿](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/main/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127) 的稀疏关系和多数强制行声明均预设 $\mathcal L_k$，本稿未调用。另查主线同轮抓取的局部限制稿与 [OMA 静态规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)，后者题面有占位。
- 直读 [Goldbach 的三色补度与二重边源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/HEAD/lean/Conjectures/ListEdgeColouring/CubicDoublingAndDigonReduction.lean)，其总声明仍以三正则无桥、平行边同表的核心结论为前提。复用 [OfflineParentConnector](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/HEAD/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean) 与 [G8](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean) 原码。前者有分支排除前提，后者否定在线加强。未重编外部仓库。
- [Jafari 预印本摘要](https://arxiv.org/abs/2608.22895v2) 限定特殊完全图族等，[平面预染延拓摘要](https://arxiv.org/abs/1709.04027v3) 需要平面性和额外表长。[Galvin 定向稿](https://arxiv.org/abs/1508.01820)及[二部多重图形式化](https://github.com/jtraverso/galvin-dinitz/blob/main/GalvinMultigraph/Local/Main.lean) 不能直接替代删去两个端色后的证明。本稿实际使用普通二部边染色定理、稳定匹配和 [Mathlib 有限 Hall](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Combinatorics/Hall/Finite.lean)。
- 项目内另核对 [全长极小性](LECC_FULL_DOSSIER.md#order)、[两岸普通重选](LECC_EARLY_ROWS.md#banks)、[二部块的完美匹配](LECC_RETHINK_GENERAL.md)、[三边界九边替换](LECC_HOLE_SPLICE.md#lean-strict) 及 [两端口已有障碍](LECC_PORT_TRANSFER.md#antidiag)。本稿的单束缩图目标只需实现其足够的端色对，并未使用“任意完美匹配都会闭合”。

## 附录 A　检查程序

保存为 `LECC_SW_SPLICE_CUT_check.py`，以标准 Python 3.11 运行，保持断言开启。

```python
"""Exact small checks for LECC_SW_SPLICE_CUT. Standard Python 3.11."""
from itertools import combinations, product
from collections import Counter

# Three bits are present in each allowed list, on the four-colour palette.
full = 15
palettes = tuple(full ^ (1 << i) for i in range(4))
words = tuple((1 << i, 1 << j) for i, j in product(range(4), repeat=2))


def pass_pair(w, a, b):
    return a == b or not a & w or not b & w


def allows(edges, lists, a, b):
    used = [a, 0, 0, b, 0, 0]
    # Try the most constrained edge. No ordinary rows or auxiliary
    # constraints are used to decide actual list feasibility.
    def search(left):
        if not left:
            return True
        best = 5
        for i in left:
            x, y = edges[i]
            avail = lists[i] & ~(used[x] | used[y])
            if not avail:
                return False
            if avail.bit_count() < best:
                best, j, opts = avail.bit_count(), i, avail
        x, y = edges[j]
        rest = left - {j}
        while opts:
            c = opts & -opts
            opts ^= c
            used[x] |= c
            used[y] |= c
            if search(rest):
                return True
            used[x] ^= c
            used[y] ^= c
        return False
    return search(set(range(len(edges))))


def boards():
    # Rows Y, columns X. The sealing edge x0 t is not included.
    rows = [[v for v in product(range(4), repeat=3) if sum(v) == d] for d in (2, 3, 3)]
    for m in product(*rows):
        if tuple(map(sum, zip(*m))) != (2, 3, 3):
            continue
        edges = [(x, y+3) for y, row in enumerate(m)
                 for x, n in enumerate(row) for _ in range(n)]
        reach = {0}
        for _ in range(5):
            for x, y in edges:
                if x in reach or y in reach:
                    reach.update((x, y))
        if len(reach) == 6:
            yield edges


def options(edges):
    places = set()
    for i, j in combinations(range(len(edges)), 2):
        if {edges[i][0], edges[j][0]} == {1, 2} and {edges[i][1], edges[j][1]} == {4, 5}:
            places.add(i if edges[i][1] == 4 else j)
    return places


def exhaustive():
    graphs, cases, tests = Counter(), Counter(), Counter()
    for edges in boards():
        fresh = options(edges)
        group = len(fresh)
        assert group
        graphs[group] += 1
        # Vary all three lists at w (Y1), the list at t (Y0) and the
        # remaining Y-star list independently. Edges are ordered by Y.
        for t, e0, e1, e2, other in product(palettes, repeat=5):
            lists = [t, t, e0, e1, e2, other, other, other]
            cases[group] += 1
            i = next(iter(fresh))
            if group == 1:
                rem = {lists[j] for j in (2, 3, 4) if j != i}
                s = min(rem)
            for a, b in words:
                if group == 1:
                    promised = any(lists[i] & z and (len(rem) > 1 or pass_pair(s, a, z))
                                   and pass_pair(t, z, b) for z in (1, 2, 4, 8))
                else:
                    promised = pass_pair(t, a, b)
                if promised:
                    assert allows(edges, lists, a, b), (edges, lists, fresh, a, b)
                    tests[group] += 1
    print("positions, graphs, list assignments, positive pair checks")
    for group in sorted(graphs):
        print(group, graphs[group], cases[group], tests[group])
    print("total", sum(graphs.values()), sum(cases.values()), sum(tests.values()))


def barrier():
    # Two exceptional Y-stars. Matrix for the small counterexample
    # to a one-bundle test, with input and output lists both 012.
    edges = [(0, 4), (0, 5), (1, 3), (2, 3), (1, 4), (1, 4), (2, 5), (2, 5)]
    lists = [7, 7, 11, 11, 14, 14, 13, 13]
    matrix = [''.join(str(int(allows(edges, lists, a, b)))
                      for b in (1, 2, 4)) for a in (1, 2, 4)]
    assert matrix == ['011', '101', '111']
    print("two exceptional stars", '/'.join(matrix))


if __name__ == "__main__":
    exhaustive()
    barrier()
```

## 附录 B　合并 Lean 源

保存为 `Review.lean`，在 Mathlib v4.35.0 配套环境执行 `lake env lean -j1 -DwarningAsError=true Review.lean`。本轮新声明在 `LECC.SwSplice` 命名空间。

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- GeneralListEdgeColoringSpec.lean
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

-- LECC_STAR_PORTS.lean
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

-- LECC_PORT_TRANSFER.lean
open Finset LECC.Ports LECC.General
open scoped Classical
namespace LECC.PortTransfer
variable {k : ℕ}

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
end Bundle
end LECC.PortTransfer

-- LECC_SW_SPLICE_CUT.lean
/-! Two ports of one ordinary colour. The graph can have parallel edges.
The choice of representatives for one exceptional star and the smaller
instance theorem are independent of the stable-matching argument. -/
open Finset LECC.General LECC.Ports LECC.PortTransfer
open scoped Classical
namespace LECC.SwSplice
noncomputable section
variable {k : ℕ} {P Q S T C : Finset ℕ} {a b : ℕ}

def Pass (W : Finset ℕ) (x y : ℕ) := x ∈ W → y ∈ W → x = y

theorem pick (hk : 0 < k) (p : P.card = k) (t : T.card = k) (f : Pass T a b) :
    ∃ z ∈ P, Pass T a z ∧ Pass T b z := by
  by_cases sub : P ⊆ T
  · have eq : P = T := eq_of_subset_of_card_le sub (by omega)
    subst P
    by_cases ha : a ∈ T
    · exact ⟨a,ha,fun _ _ => rfl,fun hb _ => (f ha hb).symm⟩
    by_cases hb : b ∈ T
    · exact ⟨b,hb,fun h => False.elim (ha h),fun _ _ => rfl⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨z,hz,fun h => False.elim (ha h),fun h => False.elim (hb h)⟩
  obtain ⟨z,hz,zn⟩ := not_subset.mp sub
  exact ⟨z,hz,fun _ h => False.elim (zn h),fun _ h => False.elim (zn h)⟩

variable {I : Type} [Fintype I] {A : I → Finset ℕ}

private theorem penalty (U : Finset ℕ) (x : ℕ) :
    U.card ≤ (U.erase x).card + 1 := by
  by_cases h : x ∈ U
  · rw [card_erase_of_mem h]; omega
  rw [erase_eq_of_notMem h]; omega

/-- k-1 arbitrary lists: losing two colours can fail only for identical lists. -/
theorem apart (n : Fintype.card I + 1 ≤ k) (sz : ∀ i, (A i).card = k)
    (bad : ¬ ∃ y : I → ℕ, Function.Injective y ∧
      ∀ i, y i ∈ A i ∧ y i ≠ a ∧ y i ≠ b) :
    Fintype.card I + 1 = k ∧ ∀ i, a ∈ A i ∧ b ∈ A i ∧ a ≠ b ∧ ∀ j, A i = A j := by
  let B (i : I) := ((A i).erase a).erase b
  have fail : ¬ ∀ D : Finset I, D.card ≤ (D.biUnion B).card := by
    intro hall
    obtain ⟨y,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
    apply bad
    refine ⟨y,inj,fun i => ?_⟩
    obtain ⟨ne,h⟩ := mem_erase.mp (mem i)
    exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,ne⟩
  obtain ⟨D,bd⟩ := not_forall.mp fail
  have lt := Nat.lt_of_not_ge bd
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  have lb (i : I) : k ≤ (B i).card + 2 := by
    have h := penalty (A i) a
    have l := penalty ((A i).erase a) b
    dsimp [B]; rw [← sz i]; omega
  have lo := (card_le_card (subset_biUnion_of_mem B hx))
  have ub := card_le_univ D
  have := lb x
  have all : D = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  have one (i : I) : a ∈ A i ∧ b ∈ A i ∧ a ≠ b ∧
      A i = insert a (insert b (D.biUnion B)) := by
    have sub := subset_biUnion_of_mem B (show i ∈ D by rw [all]; exact mem_univ _)
    have l := lb i
    have hi := card_le_card sub
    have same := eq_of_subset_of_card_le sub (by omega)
    have cb : (((A i).erase a).erase b).card + 2 = k := by change (B i).card + 2 = k; omega
    have ha : a ∈ A i := by
      by_contra h
      rw [erase_eq_of_notMem h] at cb
      have h' := penalty (A i) b
      rw [sz] at h'; omega
    have hb : b ∈ (A i).erase a := by
      by_contra h
      rw [erase_eq_of_notMem h,card_erase_of_mem ha,sz] at cb; omega
    refine ⟨ha,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,?_⟩
    rw [← same]
    dsimp [B]
    rw [insert_erase hb,insert_erase ha]
  exact ⟨by omega,fun i => ⟨(one i).1,(one i).2.1,(one i).2.2.1,
    fun j => (one i).2.2.2.trans (one j).2.2.2.symm⟩⟩

/-- At least two choices of the distinguished edge of the exceptional star.
The other representative colours avoid the first port and the distinguished
colour. They need not avoid the second port. -/
theorem special (hk : 3 ≤ k) (n : Fintype.card I = k)
    (sz : ∀ i, (A i).card = k) (non : ¬ ∀ i j, A i = A j)
    (F : Finset I) (two : 2 ≤ F.card) (t : T.card = k) (f : Pass T a b) :
    ∃ i ∈ F, ∃ z ∈ A i, Pass T a z ∧ Pass T b z ∧
      ∃ y : {j : I // j ≠ i} → ℕ, Function.Injective y ∧
        ∀ j, y j ∈ A j.val ∧ y j ≠ a ∧ y j ≠ z := by
  by_contra no
  have every (i : I) (hi : i ∈ F) : ∀ p q, p ≠ i → q ≠ i → A p = A q := by
    obtain ⟨z,hz,az,bz⟩ := pick (by omega) (sz i) t f
    let B (j : {j : I // j ≠ i}) := A j.val
    have bad : ¬ ∃ y : {j : I // j ≠ i} → ℕ, Function.Injective y ∧
        ∀ j, y j ∈ B j ∧ y j ≠ a ∧ y j ≠ z :=
      fun yy => no ⟨i,hi,z,hz,az,bz,yy⟩
    have small : Fintype.card {j : I // j ≠ i} + 1 ≤ k := by
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      simp [n]; omega
    intro p q hp hq
    exact ((apart small (fun j => sz j.val) bad).2 ⟨p,hp⟩).2.2.2 ⟨q,hq⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (F.erase i).card by rw [card_erase_of_mem hi]; omega)
  have ji := (mem_erase.mp hj).1
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < ((univ.erase i).erase j).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ji,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ]; omega)
  have li := (mem_erase.mp (mem_erase.mp hl).2).1
  have lj := (mem_erase.mp hl).1
  have same (p : I) : A p = A l := by
    by_cases h : p = i
    · subst p
      exact every j (mem_erase.mp hj).2 i l ji.symm lj
    exact every i hi p l h li
  exact non fun p q => (same p).trans (same q).symm

#print axioms apart
#print axioms special


/-- Assign the homogeneous star so that every shared colour occurs on
the same ordinary row as at the exceptional star. -/
theorem align {z : ℕ} (t : T.card = k) (f : Pass T a b) (az : Pass T a z)
    (bz : Pass T b z) (n : Fintype.card I + 1 ≤ k)
    {y : I → ℕ} (inj : Function.Injective y) :
    ∃ d : I → ℕ, Function.Injective d ∧
     (∀ i, d i ∈ T ∧ d i ≠ a ∧ d i ≠ b ∧ d i ≠ z) ∧
     ∀ i j, d i = y j → i = j := by
  let U := ((T.erase a).erase b).erase z
  have hu : Fintype.card I ≤ U.card := by
    by_cases ha : a ∈ T
    · have h : T.erase a ⊆ U := by
        intro c hc
        obtain ⟨ne,mem⟩ := mem_erase.mp hc
        exact mem_erase.mpr ⟨fun e => ne (e.trans (az ha (e ▸ mem)).symm),
          mem_erase.mpr ⟨fun e => ne (e.trans (f ha (e ▸ mem)).symm),mem_erase.mpr ⟨ne,mem⟩⟩⟩
      have l := card_le_card h
      rw [card_erase_of_mem ha,t] at l; omega
    dsimp [U]; rw [erase_eq_of_notMem ha]
    by_cases hb : b ∈ T
    · have hz : z ∉ T.erase b := fun e =>
        (mem_erase.mp e).1 (bz hb (mem_erase.mp e).2).symm
      rw [erase_eq_of_notMem hz,card_erase_of_mem hb,t]; omega
    rw [erase_eq_of_notMem hb]
    have := penalty T z
    omega
  let M := U \ univ.image y
  let D (i : I) := if y i ∈ U then ({y i} : Finset ℕ) else M
  have hall (R : Finset I) : R.card ≤ (R.biUnion D).card := by
    let K := R.filter fun i => y i ∈ U
    let J := R.filter fun i => y i ∉ U
    have lb : K.image y ⊆ R.biUnion D := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨hr,h⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨i,hr,by simp [D,h]⟩
    by_cases h : J.Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hr,h⟩ := mem_filter.mp hj
      have ml : M ⊆ R.biUnion D := fun c hc =>
        mem_biUnion.mpr ⟨j,hr,by simpa [D,h] using hc⟩
      have dis : Disjoint (K.image y) M := disjoint_left.mpr fun c hc hm =>
        (mem_sdiff.mp hm).2 (image_mono y (subset_univ K) hc)
      have up := card_le_card (union_subset lb ml)
      rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at up
      have sub : J.image y ⊆ univ.image y := image_mono y (subset_univ J)
      have lower : U ∩ univ.image y ⊆ univ.image y \ J.image y := by
        intro c hc
        refine mem_sdiff.mpr ⟨(mem_inter.mp hc).2,?_⟩
        intro he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hi).2 (mem_inter.mp hc).1
      have bnd := card_le_card lower
      rw [card_sdiff_of_subset sub,card_image_of_injective _ inj,
        card_image_of_injective _ inj,card_univ] at bnd
      have dec := card_sdiff_add_card_inter U (univ.image y)
      have parts : K.card + J.card = R.card := card_filter_add_card_filter_not ..
      change M.card + _ = _ at dec
      have jmax := card_le_univ J
      omega
    · have eq : K = R := filter_true_of_mem fun i hi => by
        by_contra nh
        exact h ⟨i,mem_filter.mpr ⟨hi,nh⟩⟩
      have l := card_le_card lb
      rwa [card_image_of_injective _ inj,eq] at l
  obtain ⟨d,id',hd⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  have aux (i : I) : d i ∈ U ∧ ∀ j, d i = y j → i = j := by
    have h := hd i
    dsimp [D] at h
    split at h
    next mp =>
      rw [mem_singleton] at h
      exact ⟨h.symm ▸ mp,fun j eq => inj (h.symm.trans eq)⟩
    exact ⟨(mem_sdiff.mp h).1,fun j eq => False.elim
      ((mem_sdiff.mp h).2 (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩))⟩
  refine ⟨d,id',?_,fun i => (aux i).2⟩
  intro i
  obtain ⟨nz,h⟩ := mem_erase.mp (aux i).1
  obtain ⟨nb,h⟩ := mem_erase.mp h
  exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,nb,nz⟩

#print axioms align


/-- Serial composition, with a new choice of the middle colour allowed. -/
def Route (S C T : Finset ℕ) (x y : ℕ) :=
  ∃ z ∈ C, Pass S x z ∧ Pass T z y

private theorem reserve (p : P.card = k) (s : S.card = k) :
    (S \ P).card = (P \ S).card := by
  have h := card_sdiff_add_card_inter S P
  have j := card_sdiff_add_card_inter P S
  rw [inter_comm] at j; omega

/-- A serial pair of bundles supplies k separate requests.
The left and right sets can overlap. -/
theorem serial (p : P.card = k) (q : Q.card = k) (s : S.card = k)
    (t : T.card = k) (c : C.card = k) :
    ∃ A B D : Finset ℕ, Disjoint A D ∧ Disjoint B D ∧ k ≤ A.card + B.card + D.card ∧
      (∀ x ∈ A, x ∈ P ∧ ∀ y, Route S C T x y) ∧
      (∀ y ∈ B, y ∈ Q ∧ ∀ x, Route S C T x y) ∧
      ∀ z ∈ D, z ∈ P ∧ z ∈ Q ∧ Route S C T z z := by
  by_cases cov : C ⊆ S ∪ T
  swap
  · obtain ⟨z,m,n⟩ := not_subset.mp cov
    refine ⟨P,∅,∅,by simp,by simp,by simp [p],?_,by simp,by simp⟩
    exact fun x h => ⟨h,fun _ => ⟨z,m,fun _ he => False.elim (n (mem_union_left _ he)),
      fun he => False.elim (n (mem_union_right _ he))⟩⟩
  let U := ((C ∩ S) ∩ P) \ T
  let V := ((C ∩ T) ∩ Q) \ S
  let D := (((C ∩ S) ∩ P) ∩ T) ∩ Q
  let A := (P \ S) ∪ U
  let B := (Q \ T) ∪ V
  have left : Disjoint A D := by
    simp only [A,U,D,disjoint_left,mem_union,mem_sdiff,mem_inter]
    grind
  have right : Disjoint B D := by
    simp only [B,V,D,disjoint_left,mem_union,mem_sdiff,mem_inter]
    grind
  refine ⟨A,B,D,left,right,?_,?_,?_,?_⟩
  · have du : Disjoint (P \ S) U := by
      simp only [U,disjoint_left,mem_sdiff,mem_inter]
      grind
    have dv : Disjoint (Q \ T) V := by
      simp only [V,disjoint_left,mem_sdiff,mem_inter]
      grind
    have sub : C ⊆ ((((S \ P) ∪ U) ∪ (T \ Q)) ∪ V) ∪ D := by
      intro z hz
      have eq := mem_union.mp (cov hz)
      simp only [U,V,D,mem_union,mem_sdiff,mem_inter]
      grind
    have h1 := card_le_card sub
    have h2 := card_union_le ((((S \ P) ∪ U) ∪ (T \ Q)) ∪ V) D
    have h3 := card_union_le (((S \ P) ∪ U) ∪ (T \ Q)) V
    have h4 := card_union_le ((S \ P) ∪ U) (T \ Q)
    have h5 := card_union_le (S \ P) U
    dsimp only [A,B]
    rw [card_union_of_disjoint du,card_union_of_disjoint dv]
    have r := reserve p s
    have l := reserve q t
    omega
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨mp,ns⟩ := mem_sdiff.mp h
      refine ⟨mp,fun y => ?_⟩
      obtain ⟨z,mz,pass,_⟩ := pick (by have := card_pos.mpr ⟨x,mp⟩; omega)
        c t (a := y) (b := y) (fun _ _ => rfl)
      exact ⟨z,mz,fun he => False.elim (ns he),fun he hy => (pass hy he).symm⟩
    obtain ⟨h,nt⟩ := mem_sdiff.mp h
    obtain ⟨m,hp⟩ := mem_inter.mp h
    exact ⟨hp,fun _ => ⟨x,(mem_inter.mp m).1,fun _ _ => rfl,
      fun he => False.elim (nt he)⟩⟩
  · intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨mq,nt⟩ := mem_sdiff.mp h
      refine ⟨mq,fun x => ?_⟩
      obtain ⟨z,mz,pass,_⟩ := pick (by have := card_pos.mpr ⟨y,mq⟩; omega)
        c s (a := x) (b := x) (fun _ _ => rfl)
      exact ⟨z,mz,pass,fun _ he => False.elim (nt he)⟩
    obtain ⟨h,ns⟩ := mem_sdiff.mp h
    obtain ⟨m,hq⟩ := mem_inter.mp h
    exact ⟨hq,fun _ => ⟨y,(mem_inter.mp m).1,fun _ he => False.elim (ns he),
      fun _ _ => rfl⟩⟩
  intro z hz
  simp only [D,mem_inter] at hz
  exact ⟨hz.1.1.2,hz.2,z,hz.1.1.1.1,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms serial


section Transfer
variable {V W E H : Type} {g : E → Sym2 V} {u v : V}
  {s : E → ℕ} {j : ℕ} {L : E → Finset ℕ} {h : H → Sym2 W}
  {w : Bool → W} {J : H → Finset ℕ} [Fintype E]

/-- Rechoose the discarded end of a successful one-end request. -/
theorem spare {c : E → ℕ} (len : ∀ e, s e < k)
    (os : Proper g s) (jk : j < k) (mu : Free g s u j) (p : P.card = k) :
    ∃ x ∈ P, Free g c u x := by
  let R := univ.filter fun e => u ∈ g e
  have bound : R.card ≤ ((range k).erase j).card := by
    apply card_le_card_of_injOn s
    · exact fun e he => mem_erase.mpr ⟨mu _ (mem_filter.mp he).2,mem_range.mpr (len _)⟩
    intro e he f hf eq
    by_contra ne
    exact os e f ⟨ne,u,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩ eq
  rw [card_erase_of_mem (mem_range.mpr jk),card_range] at bound
  have wc : (R.image c).card < P.card := card_image_le.trans_lt (by omega)
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card wc
  exact ⟨x,hx,fun e he eq => nx (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,eq⟩)⟩

def ports {α : Type} (x y : α) (i : Bool) : α := if i then y else x

def Allows (h : H → Sym2 W) (w : Bool → W) (J : H → Finset ℕ) (x y : ℕ) :=
  ∃ d, Fits h w (ports x y) d ∧ ∀ i, d i ∈ J i

omit [Fintype E] in
theorem stitch (ne : u ≠ v) {c : E → ℕ} {x y : ℕ}
    (good : Proper g c) (lc : ∀ e, c e ∈ L e)
    (mx : x ∈ P) (my : y ∈ Q) (fx : Free g c u x) (fy : Free g c v y)
    (ok : Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  obtain ⟨d,fit,listed⟩ := ok
  have safe : Safe g (ports u v) (Sum.elim c (ports x y)) := by
    rintro r (e|i) (f|l) he hf diff
    · exact good e f ⟨fun eq => diff (congrArg Sum.inl eq),r,he,hf⟩
    · change r = ports u v l at hf
      subst r
      cases l
      · exact fx e he
      exact fy e he
    · change r = ports u v i at he
      subst r
      cases i
      · exact Ne.symm (fx f hf)
      exact Ne.symm (fy f hf)
    change r = ports u v i at he
    change r = ports u v l at hf
    cases i <;> cases l <;> simp [ports] at he hf diff <;> grind
  refine ⟨Sum.elim (Sum.elim c (ports x y)) d,properJoin safe fit,?_⟩
  rintro ((e|i)|r)
  · exact lc e
  · cases i
    · exact mx
    exact my
  exact listed r

variable [Fintype H]

/-- Concrete strict reduction, including the exterior and both original
port lists. The replacement uses k+1 edges regardless of the two test
palettes. No arbitrary precolouring assumption is made on the exterior. -/
theorem strictSerial
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (hs : S.card = k)
    (ht : T.card = k) (hc : C.card = k)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, Route S C T x y → Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  obtain ⟨A,B,D,ad,bd,total,ra,rb,rd⟩ := serial p q hs ht hc
  obtain ⟨A',sa,ca⟩ := exists_subset_card_eq (show min A.card k ≤ A.card from min_le_left ..)
  obtain ⟨B',sb,cb⟩ := exists_subset_card_eq
    (show min B.card (k - A'.card) ≤ B.card from min_le_left ..)
  obtain ⟨D',sd,cd⟩ := exists_subset_card_eq (show k - A'.card - B'.card ≤ D.card by omega)
  have ad' : Disjoint A' D' := Disjoint.mono sa sd ad
  have bd' : Disjoint B' D' := Disjoint.mono sb sd bd
  obtain ⟨c,pc,lc,hit⟩ := requests smaller few nl os len ne jk mu mv large ad' bd' (by omega)
  rcases hit with ⟨x,hx,fx⟩|⟨y,hy,fy⟩|⟨z,hz,fu,fv⟩
  · obtain ⟨px,all⟩ := ra x (sa hx)
    obtain ⟨y,qy,fy⟩ := spare (c := c) len os jk mv q
    exact stitch ne pc lc px qy fx fy (lift x px y qy (all y))
  · obtain ⟨qy,all⟩ := rb y (sb hy)
    obtain ⟨x,px,fx⟩ := spare (c := c) len os jk mu p
    exact stitch ne pc lc px qy fx fy (lift x px y qy (all x))
  obtain ⟨pz,qz,path⟩ := rd z (sd hz)
  exact stitch ne pc lc pz qz fu fv (lift z pz z qz path)

#print axioms strictSerial

/-- When the test is just one bundle we can keep the two original lists. -/
theorem strictOne
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (ht : T.card = k)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, Pass T x y → Allows h w J x y) :
    ∃ d, Proper (join g (ports u v) h w) d ∧
      ∀ i, d i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  obtain ⟨c,x,y,pc,lc,px,qy,fx,fy,f⟩ := oneBundle smaller few nl os len ne jk mu mv large p q ht
  exact stitch ne pc lc px qy fx fy (lift x px y qy f)

#print axioms strictOne
end Transfer
end
end LECC.SwSplice

open Finset
open scoped Classical
namespace LECC.SwSplice
noncomputable section

variable {E X Y : Type} {G : Finset E} {k : ℕ}

/-- A deleted port edge f and another edge e. The neighbours are taken
after deleting both ends of f and deleting e, with parallel edges counted
as separate witnesses. -/
def neighbours (l : E → Y) (r : E → X) (G : Finset E) (f e : E)
    (u : {y : Y // y ≠ l f}) : Finset X :=
  (((G.erase e).filter fun d => l d = u.val).image r).erase (r f)

private theorem volume {Y : Type} (l : E → Y)
    (reg : ∀ y, (G.filter fun d => l d = y).card = k) (R : Finset Y) :
    (G.filter fun d => l d ∈ R).card = R.card * k := by
  rw [← sum_card_fiberwise_eq_card_filter G R l]
  exact sum_const_nat fun y _ => reg y

/-- A compulsory edge with f in a regular bipartite multigraph gives
a genuine two-edge cut, one edge crossing in each direction. -/
theorem forced [Finite Y] {l : E → Y} {r : E → X} {f e : E}
    (le : ∀ y, (G.filter fun d => l d = y).card = k)
    (ri : ∀ x, (G.filter fun d => r d = x).card = k)
    (gf : f ∈ G) (ge : e ∈ G)
    (no : ¬ ∃ m : {y : Y // y ≠ l f} → X, Function.Injective m ∧
       ∀ u, m u ∈ neighbours l r G f e u) :
    ∃ U : Finset Y, ∃ B : Finset X,
      l e ∈ U ∧ r e ∉ B ∧ l f ∉ U ∧ r f ∈ B ∧
      ∀ d ∈ G, d ≠ e → d ≠ f → (l d ∈ U ↔ r d ∈ B) := by
  let N := neighbours l r G f e
  have fail : ¬ ∀ D : Finset {y : Y // y ≠ l f}, D.card ≤ (D.biUnion N).card := by
    intro all
    exact no ((all_card_le_biUnion_card_iff_existsInjective' N).mp all)
  obtain ⟨D,bad⟩ := not_forall.mp fail
  let U := D.image (fun y => y.val)
  let B := insert (r f) (D.biUnion N)
  have ex : l f ∉ U := by
    intro mem
    obtain ⟨y,_,eq⟩ := mem_image.mp mem
    exact y.property eq
  have bx : r f ∈ B := mem_insert_self ..
  have ub : B.card ≤ U.card := by
    have cr : U.card = D.card := card_image_of_injective _ Subtype.val_injective
    have := card_insert_le (r f) (D.biUnion N)
    dsimp only [B]; omega
  let A := G.filter fun d => l d ∈ U
  let Z := G.filter fun d => r d ∈ B
  have cmp : Z.card ≤ A.card := by
    dsimp [A,Z]
    rw [volume l le,volume r ri]
    exact Nat.mul_le_mul_right _ ub
  have nz : f ∉ A := fun h => ex (mem_filter.mp h).2
  have fz : f ∈ Z := mem_filter.mpr ⟨gf,bx⟩
  have sub : A.erase e ⊆ Z.erase f := by
    intro d hd
    obtain ⟨ne,ha⟩ := mem_erase.mp hd
    refine mem_erase.mpr ⟨fun eq => nz (eq ▸ ha),?_⟩
    obtain ⟨gd,ld⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨gd,?_⟩
    by_cases eq : r d = r f
    · exact eq.symm ▸ bx
    obtain ⟨u,hu,du⟩ := mem_image.mp ld
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,mem_erase.mpr ⟨eq,
      mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,gd⟩,du.symm⟩,rfl⟩⟩⟩)
  have pos := card_pos.mpr ⟨f,fz⟩
  have less := card_le_card sub
  have ea : e ∈ A := by
    by_contra n
    rw [erase_eq_of_notMem n,card_erase_of_mem fz] at less
    omega
  have eq : A.erase e = Z.erase f := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem ea,card_erase_of_mem fz]; omega)
  have ez : r e ∉ B := by
    intro h
    have ef : e ≠ f := fun he => nz (he ▸ ea)
    have he : e ∈ Z.erase f := mem_erase.mpr ⟨ef,mem_filter.mpr ⟨ge,h⟩⟩
    rw [← eq] at he
    exact notMem_erase _ _ he
  refine ⟨U,B,(mem_filter.mp ea).2,ez,ex,bx,?_⟩
  intro d gd de df
  have iff : d ∈ A.erase e ↔ d ∈ Z.erase f := by rw [eq]
  simpa [A,Z,gd,de,df] using iff

#print axioms forced
end
end LECC.SwSplice

namespace LECC.SwSplice
noncomputable section

variable {V W E H : Type} {g : E → Sym2 V} {u v : V}
  {s : E → ℕ} {j k : ℕ} {L : E → Finset ℕ} {h : H → Sym2 W}
  {w : Bool → W} {J : H → Finset ℕ} [Fintype E] [Fintype H]
  {P Q C D : Finset ℕ}

/-- A name at a terminal, including the case that no incident list
has the original colour. -/
def Names (g : E → Sym2 V) (L : E → Finset ℕ) (enc : E → ℕ → ℕ)
    (u : V) (x d : ℕ) :=
  ∀ e, u ∈ g e → x ∈ L e → enc e x = d

/-- The inner relation can exclude any subset of the diagonal on C.
The outer certificate merges disjoint supports of two distinct entries
of C. No particular exterior colouring is supplied. -/
theorem strictMerge
    (smaller : Smaller k (Fintype.card ((E ⊕ Bool) ⊕ H)))
    (room : k ≤ Fintype.card H)
    (nl : ∀ e, ¬(g e).IsDiag) (os : Proper g s) (len : ∀ e, s e < k)
    (ne : u ≠ v) (jk : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (large : ∀ e, k ≤ (L e).card)
    (p : P.card = k) (q : Q.card = k) (cp : C ⊆ P) (cq : C ⊆ Q)
    (lift : ∀ x ∈ P, ∀ y ∈ Q, (x ≠ y ∨ x ∉ C) → Allows h w J x y)
    (enc : E → ℕ → ℕ)
    (inj : ∀ e, Set.InjOn (enc e) ↑(L e))
    (consistent : ∀ e f, Adj g e f → ∀ x ∈ L e, x ∈ L f → enc e x = enc f x)
    (keep : ∀ e, ∀ x ∈ L e, x ∉ C → enc e x = x)
    (dp : Disjoint (P \ C) D) (dq : Disjoint (Q \ C) D)
    (budget : 2 * C.card ≤ k + D.card)
    (pairs : ∀ d ∈ D, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      (Names g L enc u x d ∨ Names g L enc v x d) ∧
      (Names g L enc u y d ∨ Names g L enc v y d)) :
    ∃ c, Proper (join g (ports u v) h w) c ∧
      ∀ i, c i ∈ Sum.elim (Sum.elim L (ports P Q)) J i := by
  have few : Fintype.card E + k + 1 < Fintype.card ((E ⊕ Bool) ⊕ H) := by
    simp only [Fintype.card_sum,Fintype.card_bool]; omega
  let R (e : E) := (L e).image (enc e)
  have size (e : E) : k ≤ (R e).card := by
    dsimp [R]; rw [card_image_of_injOn (inj e)]
    exact large e
  let A := P \ C
  let B := Q \ C
  have total : k ≤ A.card + B.card + D.card := by
    dsimp only [A,B]
    rw [card_sdiff_of_subset cp,card_sdiff_of_subset cq]; omega
  obtain ⟨A',sa,ca⟩ := exists_subset_card_eq (show min A.card k ≤ A.card from min_le_left ..)
  obtain ⟨B',sb,cb⟩ := exists_subset_card_eq
    (show min B.card (k - A'.card) ≤ B.card from min_le_left ..)
  obtain ⟨D',sd,cd⟩ := exists_subset_card_eq (show k - A'.card - B'.card ≤ D.card by omega)
  have ad' : Disjoint A' D' := Disjoint.mono sa sd dp
  have bd' : Disjoint B' D' := Disjoint.mono sb sd dq
  obtain ⟨r,pr,lr,hit⟩ := requests smaller few nl os len ne jk mu mv size ad' bd' (by omega)
  have pre (e : E) : ∃ x ∈ L e, enc e x = r e := mem_image.mp (lr e)
  choose a ma ea using pre
  have pa : Proper g a := by
    intro e f adj eq
    apply pr e f adj
    rw [← ea,← ea,← eq]
    exact consistent e f adj _ (ma e) (eq.symm ▸ ma f)
  by_contra no
  have lock : ∀ x ∈ P, Free g a u x → ∀ y ∈ Q, Free g a v y → x = y ∧ x ∈ C := by
    intro x px fx y qy fy
    by_contra n
    apply no
    apply stitch ne pa ma px qy fx fy
    apply lift x px y qy
    by_cases eq : x = y
    · exact Or.inr fun hc => n ⟨eq,hc⟩
    exact Or.inl eq
  obtain ⟨x,px,fx⟩ := spare (c := a) len os jk mu p
  obtain ⟨y,qy,fy⟩ := spare (c := a) len os jk mv q
  have xy := (lock x px fx y qy fy).1
  have restore {o : V} {b d : ℕ} (name : Names g L enc o b d)
      (free : Free g r o d) : Free g a o b := by
    intro e he eq
    apply free e he
    rw [← ea,eq]
    exact name e he (eq ▸ ma e)
  rcases hit with ⟨b,hb,fr⟩|⟨b,hb,fr⟩|⟨d,hd,fu,fv⟩
  · obtain ⟨bp,bn⟩ := mem_sdiff.mp (sa hb)
    have free := restore (b := b) (fun e _ he => keep e b he bn) fr
    exact bn (lock b bp free y qy fy).2
  · obtain ⟨bq,bn⟩ := mem_sdiff.mp (sb hb)
    have free := restore (b := b) (fun e _ he => keep e b he bn) fr
    obtain ⟨xb,xc⟩ := lock x px fx b bq free
    exact bn (xb ▸ xc)
  obtain ⟨b,bc,l,lc,bl,nb,nl'⟩ := pairs d (sd hd)
  have same (z : ℕ) (zc : z ∈ C) (nz : Names g L enc u z d ∨ Names g L enc v z d) :
      z = x := by
    rcases nz with hu|hv
    · exact (lock z (cp zc) (restore hu fu) y qy fy).1.trans xy.symm
    exact (lock x px fx z (cq zc) (restore hv fv)).1.symm
  exact bl ((same b bc nb).trans (same l lc nl').symm)

#print axioms strictMerge
end
end LECC.SwSplice
```
