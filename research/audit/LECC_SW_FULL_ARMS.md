# U₃ 少边极小短根的两条满度臂　删根后至多三座桥

2027-01-01 北京时间 · 独立分支 SW_FULL_ARMS · 数学推导及程序为 AI 自查，未独立复核。使用主线给出的研究问题。本文所有边按身份计数，允许平行边。

**在线检查**　固定原图所有静态表后才读取一段的全部可行端色对、选缩图并改表。  
**核定向检查**　普通三行只用来保证新图的普通见证。没有假定线图有核完美定向。  
**DP 检查**　同一段上所有真色统一单射改名。拼接边只有一个真色，两个端点读同一名字。任意对应约束没有这项保证。

## 1　给主线的结论

取[短根命题](LECC_STAR_SCREEN.md#input) $U_3$ 的坏例，在所有根、图和表中先按实边数 $M$ 最小。取到的图 $G$ 的根 $p$ 度二，两端 $s,t$ 不同且在 $G$ 都度三，根臂 $ps,pt$ 表为 $A,B$，各二项，其余边三项。$G$ 有普通三边染色。写 $H=G-p$。在 $s,t$ 留出两个口，暂不要求口色不同。设 $R$ 为 $A\times B$ 中能同时接到一份 $H$ 原表解上的全部有序对。令 $r=|R|$，$t_H$ 为 $H$ 的桥数。

**结论**　坏性迫使 $R$ 只含同名对。下表为同一份少边极小性给出的上界。

| 实际能同时实现的对 | $t_H$ | 证明层次 |
|---|---:|---|
| $r=0$ | $\le 2$ | §3 手证 |
| $r=1$，包括两表交一项时唯一可能的非空情形 | $\le 2$ | §4 手证 |
| $r=2$，必有 $A=B$，两种同名对都有各自的真见证 | $\le 3$ | §§5–7 手证加有限关系穷举 |

因此两表交一项时至多两桥，同表时至多三桥。只要超过表中上界，就能用原段或其换名副本得到另一份**严格少边**的短根坏图。小图可以换根、换表、另选普通行。本文只按所派的两臂满度情形计权。$r=0$ 的论证也允许两短表不交。

与 [P0 §7.16](../A53/P0_FIRST_OBSTRUCTION.md) 的区别在于，该节可在**另行极小化的二口违例**中消去全部桥。这里保留原 $U_3$ 的边数极小性，不能预支那里的匹配、单星及单值行保原色三条结论。与[根臂转移定理 8](LECC_ROOT_DESCENT.md#limit)的区别是，允许整段重组和另取内部解，不要求当地四个余表位置不能占满短表。本文不证明一般静态 LECC，也未排除无桥外图。

## 2　切成有真实列表关系的段

### 2.1　小图权限

少边极小性给严格小图的缺度单点避色。全三列表图某点度二，要避真色 $c$，就在两表各删 $c$，没有时任选一项删，取该点作短根。度一也一样，度零无要求。下文在有边的连通小图上都能指定缺度点。此为 [P0 §7.2](../A53/P0_FIRST_OBSTRUCTION.md) 与[根下降引理 1](LECC_ROOT_DESCENT.md)的共同部分。

$G$ 无桥。若桥为根臂，两个口分离，预选根臂互异真色，在两片各避一个色即可。若普通长表边为桥，先染保留根的一岸，再给桥选本端空着的一项，在另一岸桥端避开它。故 $H$ 连通，每座桥都分开 $s,t$。删掉全部桥，所得各连通块在桥树中排成一条路径，不会有旁枝。每块记作一段，包括可能的单个孤点。也可以把若干连续段连同它们间的桥视为一个大段。

段的两口在段内端点各加一个独立叶端来理解。二口同点时也要计彼此冲突。写 $T(i,j)$ 表示段内存在一份合表正常解，同时允许端口取真色 $i,j$。端口用哪些表另行说明。两段间给实边三表 $C$，复合为

$$
(T *_C U)(i,j)\ \Longleftrightarrow\
\exists z\in C,\quad T(i,z)\land U(z,j).
\tag{1}
$$

这里的解能拼在一起，因为两段内部点边不交，共用的只有这条实边及指定的 $z$。同理可从整图限制得到两侧见证。**一端给任意真色，另一端给任意三表，则至少有一个输出**。在第一端用单点避色，再给第二口避开至多两个邻色，同点时包括第一口。反向也成立。下文只在段内边数小于 $M$ 时使用。任何一侧含多段也一样。

### 2.2　普通异行与边数

若一段两口在某份普通三边染色中可异行，记为 $D$ 段。若没有异行见证，已有普通见证只能使两口同行。每段的普通色可以独立整体换名，故任意串段只要至少保留一个 $D$ 段，就可以接两条根边到同一新根，保持普通三边可染。严谨地说，普通端口关系至少包含全体同名对或全体异名对。同行关系作恒等，两次异行复合可以得到任意端对，中间取异于两端的第三行。原链至少有一个 $D$ 段。允许某段同时有两种见证。孤点对应两条端边要异行，也是 $D$ 段。

设每段内部有 $h$ 条实边，赋权 $w=h+1$。串起若干段，外加根与两臂，其实边数为

$$
1+\sum w,\qquad W=M-1=\sum_{\text{原段}}w .
\tag{2}
$$

合并相邻段时权相加。未改造的链段全部取不交副本。改造时逐段整体单射改真色，有限个指定名字的保等改名可以扩到段内其余颜色，未指定的名字可用新色。拼接处需同用一张三表，或先说明为何只可能用其中的某些项。两个最外口一律用二元表。若新链至少含一个 $D$ 段且表内所有异名对都失败，它就是 $U_3$ 坏例，故总权至少 $W$。不要求新图也在本分支。每次拼接都在不交副本间或向新根接线，无自环，图连通。

两种代价反复使用，真色没有编号要求。

1. 一段或连续大段允许普通异行，给左口两个输入，右口给同一三表。若两输入的输出集合不交，将两份相同段的右口用这张三表接成一条边，两左口在新根都用这两个输入。实际必须分取两输入，公共输出不存在。故 $2w\ge W$。
2. 不论普通可否异行，若两个输入都只能输出同一个 $x$，仍用两份，两个输出口各用原三表并在另一新点相接，不能同时用 $x$。这多用一个孤点段，故 $2w+1\ge W$。若段本身为 $D$，甚至可单取一段，右根表用原三表去掉 $x$，得到 $w\ge W$。

## 3　没有一种同名对可实现

取一个 $D$ 段作标记。在它左边任一座桥的三表 $C$ 上，记 $L$ 为从左根两个输入之一能达到的桥色，$U$ 为从右根能达到的桥色。由 §2.1 两者非空，$r=0$ 使其不交。若 $|L|=2$，去掉左段和桥，右侧在桥口改接根，二元表取 $L$。原右根表保留，所有端对仍不可行，且保留标记 $D$，严格少边。故每个这样的左侧 $L$ 都是单点。

若标记左边有两座桥，取第一座左侧与第二座右侧。将第一张三表整体双射改名成第二张，单点对应单点。左侧表也随之改名。用这张三表接一条新边，左右能到达的色仍不交。中间至少少一段，且标记仍在，矛盾。右侧对称，故至多两桥。恰有两座时，两个外段都把各自两输入迫成一个输出。由 §2.2 第二项相加，中央段只能权一，两个外段等权。

## 4　恰有一种同名对可实现

写 $A=\{a,b\}$、$B=\{c,b\}$，$R=\{(b,b)\}$，允许 $a=c$。称

$$
K(T;a,b;c,d)\ \Longleftrightarrow\
\neg T(a,c)\land\neg T(a,d)\land\neg T(b,c)
\tag{3}
$$

为三个禁格。两侧各自两种名字要不同，第一项叫高位，第二项叫中位。若 $b=d$，这三个禁格已足以让两张短表不能在根处取异色。

固定一份穿通 $(b,b)$ 的真解，记每座桥所用色为 $y$。在该桥另取一个从左输入 $a$ 可达的色 $z$，一个从右输入 $c$ 可达的色 $x$。由三个禁格，$x,y,z$ 两两不同，恰好是该张三表。无需所有 $z$ 来自一份解。给左段的右口标 $(x,y)$，给右段的左口标 $(z,y)$，根口按原序标。每个段都有自己两端标号上的三个禁格。否则把该段的一份许可解与它**左方和右方互不相交**的对应可达见证拼回，就会实现原来的禁格。特别地，每段的中位对确有实际解。

段不可能是孤点，因孤点只拒绝相等的两色，拒绝不了同一行两格。段内也不可能恰一条边，因它会是 $H$ 的桥。故每段权至少三。

**合并规则。** 若有 $K(T;a,b;x,y)$ 和 $K(U;z,y;c,d)$，且 $x,y,z$ 两两不同，则

$$
 K(T *_{\{x,y,z\}} U;a,b;c,d).
\tag{4}
$$

例如输入 $a$ 只可能在桥上取 $z$，后段便同时拒绝 $c,d$。右输入 $c$ 同理。这个规则允许翻转任一段，两端标号随之交换。

若只有一段已满足桥数界。否则取一段 $D$，它的两个中位名字不得相同，否则单取它就能闭根。沿链中位从 $b$ 出发最终回到 $b$，故另有一段中位变化。仅保留这两段，独立改名使中位依次为 $\beta,\gamma,\beta$，其中 $\beta\ne\gamma$。将两段内向的高位记为 $x,z$。

- $x\ne z$ 时按 (4) 一条桥即可。总权为两段之和。
- 若两者相同，插入一段由两条平行边组成的图，两条内表同为 $\{u,\gamma,v\}$，其中 $u,v$ 是两个新色。它有 $K(-;u,\gamma;v,\gamma)$，因为给平行边同时禁掉不同的两个表内色就只剩一个。两桥表依次用 $\{x,\gamma,u\}$ 与 $\{v,\gamma,z\}$，两次 (4) 即可。普通两口可同行。总权比两段之和只多三。

所以丢掉的所有原段总权至多三，故原段数至多三，$t_H\le2$。若等号成立，被丢段必为两条平行边，且两表相同。后一点由 (3) 得出，若平行边三表不同，去两口色后各表非空，不能同为一个单点，否则两原表都恰为该单点加上两个口色。另有一个可查限制，所选两段各自都必须是 $K(-;\beta,\gamma;\gamma,\beta)$ 这种交叉重名的形式，允许整体换名。确实任一段有一个高位不等于对面中位，便可翻向内并将该高位取全新名字，第一种拼法就少一段。


## 5　两个同名对都有解时，每座桥只能处于下列两类之一

现在 $A=B=\{a,b\}$，$R=\{(a,a),(b,b)\}$，固定两份见证。以下只须在假设 $t_H\ge4$ 下求矛盾。此时 $W\ge7$，因为至少五段，两端段的根邻点在 $G$ 满度，每个端段至少有一条内边。

### 5.1　从两头向内数

沿链各桥记两见证的桥色为 $x_i,y_i$。从左根的 $a,b$ 分别可达的桥色集为 $L_a,L_b$，从右根类似记 $U_a,U_b$。由实际失配和 (1)，

$$
x_i\in L_a\cap U_a,\quad y_i\in L_b\cap U_b,\quad
L_a\cap U_b=L_b\cap U_a=\varnothing.
\tag{5}
$$

尤其 $x_i\ne y_i$。从左可达的并若只有两色，必为两个不同单点，分别就是 $x_i,y_i$。从左的并若已有三色，下一桥从左的并仍有三色。由 §2.1，下一桥任意指定色沿中间这段反向至少有一个前桥色可接，而前桥三色都可从左到达。右边同理。

称两侧的并都达到三色的桥为**双侧满三色的桥**，数目记 $q$。它们在链上连续。由 (5)，每个桥色只与一种根输入相容，左右的归属一致。所以该三表分成单点组与二元组，分别属于两种根色。

其余桥从左呈现单点输出的部分是一个前缀，从右呈现单点输出的部分是一个后缀。如果 $q=0$ 而两者重叠，选一个分界，给每座桥分配恰一个上述方向。从每一端按已分配的方向走到每座这样的桥，其前一段对已经选定的两种输入分别强制两个不同的输出。因为前一口的两个选定色各有从根来的真实见证，段上任何其他输出都能接到相应见证，违反单点性。第一段输入就是根表。称这些段为**确定输出的段**，数目恰为 $t_H-q$，一座桥对应一段。其输入可以来自前桥三表中两项。只针对这两个指定输入作断言。

### 5.2　确定输出的成本

若该段按两输入原名传递，直接拿掉它，保留靠根一侧的表接到下一段。若它本身是 $D$ 段，也可单取该段给两口相同的二元表直接闭根。前一种操作用于非 $D$ 段，因此保留普通异行。靠根一侧只可能出现那两种输入，原段可按原名补回，故新图仍坏。于是原名传递不可能。

对于非恒等的确定输出段，下表每个箭头是整段的一份独立换名副本。串联时前段的输出三表作接线表。后段只需对前段能输出的那两项保有相应强制性。可同时交换两输入及其对应输出，表中不同字母表示不同名字。

| 类型 | 构成交换的序列 |
|---|---|
| 直接交换 | $(a,b)\to(b,a)$ |
| F，恰好一个原位同名 | $(a,b)\to(a,c)\to(b,c)\to(b,a)$ |
| C，恰好一个交叉同名 | $(a,b)\to(b,c)\to(d,b)\to(b,a)$ |
| X，两个输出都在原对之外 | $(a,b)\to(c,d)\to(b,a)$ |

最后加一个孤点段，即让最终输出边与第二短臂在一个新点相遇。两短臂同表 $\{a,b\}$。被迫的最终输出总与第二短臂相同，故失败。普通上孤点提供异行。此处沿用 [P0 §7.16 第三部分](../A53/P0_FIRST_OBSTRUCTION.md)的换名策略，C 型只用三份。若表中用 $j$ 份，则 $W\le jw+1$，特别是

$$
W\le 3w+1.
\tag{6}
$$

若 $q=0$，至少四个不同的段满足 (6)，相加得 $4W\le3W+4$，与 $W\ge7$ 矛盾。这给出一个纯手证的特殊情形。

### 5.3　存在双侧满三色的桥

以下 $q\ge1$。去掉两端所有确定输出的段，余下是两个端段及其间 $q-1$ 个内段。**仅作标记，不在这一步求解缩图**。两个端段从外向内都有两个选定输入，其输出恰为第一座或最后一座双侧满三色桥的两组。各自的选定输入可从原根真实达到。相邻两座双侧满三色桥之间，段关系绝不能把两种根输入的组相连，否则由两侧见证拼出一异名对。

每个原段都能从某一头选两种输入，使它们在另一头的三表上输出集合不交。确定输出的段已知，端段取上述选定输入，内段从两组各取一个输入。故每个 $D$ 段都满足 $2w_D\ge W$，由 §2.2。这迫使只有一个 $D$ 段，因为原段数至少五。

内段不可能把左边二元组送到右边单点组。否则左边两种输入都只能输出同一个色。若这段是 $D$，单段即可闭根。否则由 §2.2 得 $2w+1\ge W$，加上 $2w_D\ge W$，没有余量再容纳一段。因此各内段都保持单点组对应单点组，二元组对应二元组。**单点组的真色名字可以变化**，二元组内也不要求对应某一置换。现在同一根色在所有这 $q$ 座桥上对应单点组，另一个根色对应二元组。

### 5.4　至多有一段确定输出

若有两个非 $D$ 的确定输出段，则与 $D$ 段合计权至少 $W/2+2(W-1)/3>W$，矛盾。即使只有一个这样的非 $D$ 段，也不能是交换或 X 型。前者 $W\le w+1$，后者 $W\le2w+1$，与 $D$ 段及其余段的权冲突。

现在只需排除确定输出的两段分别为 $D$ 段和另一段 $E$。$E$ 为 F 或 C 型。$D$ 不可能直接交换，由 §5.2 一段加一个孤点即可缩短。

1. 若 $D$ 也为 F 或 C 型，把两段改名串接。类型相同可让第二段把第一段两种输出分别送回原输入，得到恒等。类型不同即可送成交换。例如 F 再 C 取 $(a,b)\to(a,c)\to(b,a)$，C 再 F 取 $(a,b)\to(b,c)\to(b,a)$。恒等直接闭根，交换多加一个孤点。保留 $D$，丢掉至少三段，严格少边。
2. 若 $D$ 为 X 型，另选去掉确定输出段后的任一端段 $P$。它有两个指定外输入 $a',b'$，在朝内的三表上只分别输出单点组 $J$ 和二元组 $K$。在 $J,K$ 中各取 $x,y$，使 $\{x,y\}\ne\{a',b'\}$，因为 $K$ 有两种选择。现在令根两臂都用 $\{a',b'\}$。一边接 $P$，另一边依次接 $D,E$，让 $D,E$ 合起来分别把 $a',b'$ 送成 $x,y$。具体地，$x,y$ 至少一个在输入对之外。取这个新名字作中间对的一个分量，另一分量用全新名字，按 $E$ 为 F 或 C 选原位或交叉的位置。$D$ 的输出对与其输入不交，正好能这样改名。$E$ 的输出三表作最终接线表。该线只可能取 $x$ 或 $y$，即使第三项不在 $P$ 的原表内也无妨。根要求互异，两侧反而要在相反的组取同一桥色，矛盾。只用三个段，仍保留 $D$。

因此在 $t_H\ge4,q\ge1$ 的假设下，$t_H-q\le1$。这一步允许 $D$ 本身为 X 型，不能用非 $D$ 段的成本把它删掉。

## 6　仅剩的有限问题及正确性

若 $q\ge4$，任取连续四座双侧满三色的桥，外面各自所有段合为端段。保留的四座桥都覆盖三色，两端段从真实根对出发，分别给两组。若 $q<4$，只剩 $q=3$ 外加一段确定输出，调转全链使确定输出段在左端。分别检查 F、C、X。两种情形都只处理五段。普通异行位置是五段之一，可以在端段内部。重要的是新链保留这个位置。合成段若含原 $D$ 就有普通异行，权为内部各段之和。

### 6.1　编码和实际改名

统一把根上对应单点组和二元组的颜色叫 $0,1$。在一座桥上记三表为 $T=(u;\{v,w\})$。记 $\pi_T(i)$ 为名字 $i$ 所在位置，表外为 0，单点为 1，二元组内为 2。该桥状态是

$$
s_T(i,j)=(\pi_T(i),\pi_T(j)),\qquad i\ne j .
$$

共有八种，只有 $(1,1)$ 不可用。无确定输出段时，端段状态就是用它的两个选定外输入按组序在内侧三表中读到的位置。若相邻有确定输出段，端段先记录自己的输入对在三表里的位置，再按下文换到根的名字。

内段两边的三表分组为 $T=(u;V),U=(z;Y)$，记录

$$
([u=z],[u\in Y],[z\in V],|V\cap Y|).
\tag{7}
$$

允许整段翻向，取这四项及反向四项的字典序较小者，有十种。**该记录足以给出所有许可改名**。四项就是两分组间同名元素的四种交叉计数，每个只出现于一侧的数目由组大小补足。因此记录相同的两对分组三表之间有一个保持组和相等关系的双射，必要时翻向。将这个双射扩到整段即可。并未假设二元组内部能把两颜色任意对调而不改其余表。

程序用八个名字枚举一对这样的三表与根 $0,1$ 的相对位置，因为两个三表和两个根名至多八种。每种记录的转移表收集全部 $(s_T(0,1),s_U(0,1))$。连续段在同一个状态处对接，能把三表逐名对齐并固定根名。原因是各组内被 $0,1$ 占据的位置相同，剩余名字按组任选双射。新段的未指定名字可用新色。每次只需对齐前一处，最右端最后接到只共享 $0,1$ 的短根。没有第三个跨段名字须沿环保持。

### 6.2　丢掉端段，或把确定输出段移到另一头

- 若保留一个端段，将其选定输入按组序改名为所需两个名字。其三表状态即上面的记录。
- 若不保留端段，把二元短表直接接到暴露的桥口。此时只须从单点组和二元组各选一个值，当作该端的输入。这正对应状态 $I=(1,2)$。两边只有一个端段或一个内段时也适用。
- 若在这一头加一段确定输出，设新根名 $0,1$ 分别被送到 $i,j$。令 $T$ 为紧邻的三表。输入原状态 $s_T(i,j)$，转为 $s_T(0,1)$。要求 $(0,1)\to(i,j)$ 恰为该段的 F、C 或 X 同名型。用七个名字穷举足够。对 F、C 同时允许交换原输入和对应输出的次序。确定输出段仍从根向内使用，无需它反向也确定。靠内接线用它自己的输出三表，只有 $i,j$ 可被取到，所以不必与新相邻段旧接线表的第三色相同。没有端段时对 $I$ 作同一操作。也可以整段不用。
- 任取保留的内段子集，允许换序、翻向。若能从左端允许状态走到右端允许状态，就有一个实际改名方案。任一完整列表解从两端沿原组传递，根臂互异意味着不同组，无法在中间一致。没有剩余内段时，同状态直接接一条边，或将一侧的根臂直接交给保留端段。两端都没有端段且没有内段的空情况不用。至少保留一个具有普通异行的段，故新图合法。

这里仅用每一段的**禁止**关系。改名后即使额外丢失某些端色的可实现性，也不会产生原先禁止的跨组解。


## 7　有限核验结果和未过的较短情形

程序 [LECC_SW_FULL_ARMS_check.py](LECC_SW_FULL_ARMS_check.py) 的第一种写法生成 (7) 的转移表，再用递推求可达状态。对初始可达的每个摘要，枚举保留的真子集，检查所有许可次序。把成功子集的位掩码取并，要求并集含五个位置。具体量词为

$$
\forall\ \text{初始可达摘要}\quad
\forall\ \text{标记位置 }j\quad
\exists\ \text{成功真子集 }S,\ j\in S .
$$

只需对实际的普通异行位置用相应子集。不同标记可用不同的重接方案。同类型的内段逐份占位，先按类型排序只改变编号。没有将不同方案拼在一起。第二种写法固定一个三表，按每种记录取代表再枚举根名，用所有有序子序列直接复合关系，逐个掩码检查。两种写法同属作者自查，共用数学模型。

| 计入桥数的部分 | 实际可达的摘要数 | 无法保留的标记位置数 |
|---|---:|---:|
| 四座双侧满三色桥，外侧已合段 | 12,316 | 0 |
| 三座双侧满三色桥及 F | 3,331 | 0 |
| 三座双侧满三色桥及 C | 3,331 | 0 |
| 三座双侧满三色桥及 X | 3,358 | 0 |

可达指按八种状态可连接，不要求每一摘要都有真实图实现。原坏图给出的摘要一定在检查范围内。每个成功真子集去掉了至少一个正权段，全部新接线计入 (2)，给出严格少边坏图，矛盾。至此 $r=2$ 时至多三桥。

**不依赖穷举的较弱界。** §5 已经独立给出除至多一座外各桥都双侧满三色、单点组对应同一根色。以唯一普通异行段为界，各侧朝外列双侧满三色桥的八种状态。若同一侧两处状态相同，可对齐两张三表、保留根名，去掉其间全部段。若同一侧出现 $I$，可直接在该处接短根臂，去掉远端部分。两种方法均保留普通异行段，故每侧至多七处，得到 $t_H\le15$。§7 首表将这个手证上界收紧到三。

**当前方法的停止点。** 在短一段的输入上，只检查上述真子集第一种写法。三座双侧满三色桥的 2,440 个可达摘要中，共有 130 个端段标记、50 个内段标记未被成功真子集覆盖。两座双侧满三色桥加 F、C、X 时，未覆盖的位置数分别为 31、4、8。这些是摘要和给定重接规则的界限，不是实际反例，也不能据此认定三是最优上界。

若 $r=2$ 且恰有三座桥，还能看出一个特殊分支。若 $q=0$，三段满足 (6)，总权至少 $W-1$，剩余一段只能是孤点，三段必须等权。此时两端段各至少两条内边，$W\ge8$。三个确定输出段不可能是 $D$ 段，因 $2(W-1)/3<W$。若 $q>0$，§5.3–5.4 的估计仍成立，因为两端各至少两条内边（端段有边且无桥），$W\ge8$。只能是 $q=2$ 加一个确定输出段，或 $q=3$。

**下一个确切缺口。** 即使 $H$ 有一座桥，若两端口同表且两种同名对各有见证，仍须排除这样的真实段。双侧满三色时，两端段在同一张桥表上，按同一根色划分出同一个单点组和同一个二元组，且至少一端段允许普通异行。若该段是左段，单取它改根不能成功时，左段从两种根输入到桥表所得的两个组不可能分别含原输入，否则直接在该端段闭同表根。另一侧也允许异行时还须两段等权。要进一步下降，需利用各段内部实边，证明这种错位的组在至少一侧能被更小的有普通见证的段替换，或另证某个禁止的跨组输入实际可行。这段目标只描述一个剩余子情形。$H$ 无桥时，(1) 的独立拼接无处可用，仍缺四口在同一连通外部的联合约束。

## 8　检索、依赖及复算

- 北京时间 2027-01-01 查 arXiv [coloring](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22&sortBy=submittedDate&sortOrder=descending&max_results=20)、[colouring](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22&sortBy=submittedDate&sortOrder=descending&max_results=20)、次三度图、短表、预染延拓、cubic edge-choosability，查 [Palomar 美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring)、[英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)修订 4680 及 GitHub 仓库的两种拼写。短表与次三度的组合检索有空结果，未作穷尽性判断。未找到直接解决一般静态 LECC 或本分支的已核验证明。
- [完全图族](https://arxiv.org/abs/2608.22895)只主张某些特殊族。[平面预染延拓](https://arxiv.org/abs/1709.04027)要求额外表长，[平面三正则图](https://arxiv.org/abs/1210.7944)的结论允许指定边用四表。[二部局部界及其推广](https://arxiv.org/abs/1707.05417)不能直接用于这里的非二部段。以上按作者摘要核范围。另查 [DP 下界](https://arxiv.org/abs/1705.04883)和[在线 G8 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean)，在线反例有静态三列表解。
- GitHub 的 Goldbach 目录 API 返回 403，直接取到 [OfflineParentConnector](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[SubcubicExactConditionalEliminator](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/SubcubicExactConditionalEliminator.lean)、[PuncturedEndpointPalettes](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/PuncturedEndpointPalettes.lean)及 [OneHoleTransfer](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)。前两份分别还需排除两类核心、假设三列表情形成立，后两份涉及完整表的刚性或单空移动。未重编外部工程。
- 阅读 [Goel 局部三列表稿](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions)说明和主线抓取的[两端口 TeX](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127)。后者的必要条件以 $\mathcal L_k$ 为前提，且要求两口存在普通同行见证。本文实际使用真实关系复合、独立换名与分段权重比较，未假定该条件结论。查重另见[两端口替换](LECC_PORT_TRANSFER.md)、[同表收缩](LECC_STAR_SCREEN_CUTS.md)、[边界记录](LECC_BOUNDARY_SIZE.md)、[普通偶路](LECC_ROOT_EVEN_PATH.md)及[单臂转移上限](LECC_ROOT_DESCENT.md)。未主张优先权。

**Lean 边界。** [LECC_SW_FULL_ARMS.lean](LECC_SW_FULL_ARMS.lean) 仅依赖 Std，在 Lean 4.35.0、单线程、警告作错误下通过 21 条局部定理，没有占位证明，打印公理至多用 propext、Classical.choice、Quot.sound。

| 范围 | 定理 |
|---|---|
| 三个禁格、截取、串接、双平行边、权重 | closeRoot, cutBlock, bridgeNames, compose, shortJoin, parallelCorner, longJoin, weightBound |
| 空关系、同名对的分离、复制及可达性 | emptyJoin, twoChannels, binaryJoin, duplicate, propagate |
| 两输入合流、确定传色、单点输出及两侧同一分组 | collapseCopy, collapseAlone, transfer, swappedEnd, thin, partition |
| 成本算术 | costLimits, fourThin |

输入是抽象端口关系或给定的计数前提。图的切分、普通行的选取、跨段真色改名的可实现性、极小性和八状态检验的图上应用仍属手证。程序穷举没有进入 Lean。没有把三桥上界或一般猜想标为 Lean 已证。

**复算**　分别把附录存成所示文件名。用 Lean 4.35.0 和 Python 3.10 或更新版本，不给 Python 加关闭断言的选项。

~~~text
lean -j1 -DwarningAsError=true LECC_SW_FULL_ARMS.lean
python -B LECC_SW_FULL_ARMS_check.py
~~~


## 附录　LECC_SW_FULL_ARMS.lean

~~~lean
import Std

/-!
Three-list arms. The statements below concern actual two-port relations,
after the graph has been cut into pieces. They do not assert that all such
relations are realisable. No coloring conjecture is assumed.
-/
namespace LECC.FullArms
set_option autoImplicit false

variable {C : Type}
abbrev Port (C : Type) := C → C → Prop
def Pair (a b x : C) := x = a ∨ x = b
def Three (a b c x : C) := x = a ∨ x = b ∨ x = c
def Link (R S : Port C) (P : C → Prop) : Port C :=
  fun u v => ∃ z, P z ∧ R u z ∧ S z v
def Bad (R : Port C) (a b c d : C) :=
  ∀ u v, Pair a b u → Pair c d v → R u v → u = v
def Corner (R : Port C) (a b c d : C) :=
  ¬ R a c ∧ ¬ R a d ∧ ¬ R b c

variable {R S T : Port C} {a b c d x y z t u v : C}

theorem closeRoot (h : Corner R a b c b) : Bad R a b c b := by
  rintro _ _ (rfl | rfl) (rfl | rfl) w
  · exact (h.1 w).elim
  · exact (h.2.1 w).elim
  · exact (h.2.2 w).elim
  · rfl

/-- Isolate a block using genuine witnesses on each side. -/
theorem cutBlock (h : Corner T a b c d)
    (L U : Port C) (glue : ∀ i j k l, L i j → R j k → U k l → T i l)
    (highL : L a x) (midL : L b y) (highR : U z c) (midR : U t d) :
    Corner R x y z t := by
  exact ⟨fun w => h.1 (glue _ _ _ _ highL w highR),
    fun w => h.2.1 (glue _ _ _ _ highL w midR),
    fun w => h.2.2 (glue _ _ _ _ midL w highR)⟩

theorem bridgeNames {P : C → Prop}
    (h : Corner (Link R S P) a b c d)
    (px : P x) (py : P y) (pz : P z)
    (hx : R a x) (hy : R b y) (oy : S y d) (hz : S z c) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  exact ⟨fun e => h.2.1 ⟨x,px,hx,e.symm ▸ oy⟩,
    fun e => h.2.2 ⟨y,py,hy,e.symm ▸ hz⟩,
    fun e => h.1 ⟨z,pz,e ▸ hx,hz⟩⟩

/-- A real three-color join needs x, y, z distinct. The logical
    implication even holds before that separate size check. -/
theorem compose (r : Corner R a b x y) (s : Corner S z y c d) :
    Corner (Link R S (Three x y z)) a b c d := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.1 h
    · exact r.2.1 h
    · exact s.1 k
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.1 h
    · exact r.2.1 h
    · exact s.2.1 k
  · rintro ⟨_, (rfl|rfl|rfl), h, k⟩
    · exact r.2.2 h
    · exact s.2.2 k
    · exact s.1 k

theorem shortJoin (r : Corner R a b x y) (s : Corner S z y c b) :
    Bad (Link R S (Three x y z)) a b c b :=
  closeRoot (compose r s)

/-- Two parallel edges with common list {u,y,v}. -/
def Bundle (u y v : C) : Port C :=
  fun i j => ∃ f g, Three u y v f ∧ Three u y v g ∧
    f ≠ i ∧ f ≠ j ∧ g ≠ i ∧ g ≠ j ∧ f ≠ g

theorem parallelCorner (uy : u ≠ y) (uv : u ≠ v) (yv : y ≠ v) :
    Corner (Bundle u y v) u y v y := by
  have no : ∀ i j, Three u y v i → Three u y v j → i ≠ j →
      ¬ Bundle u y v i j := by
    intro i j hi hj ij
    rintro ⟨f,g,hf,hg,fi,fj,gi,gj,fg⟩
    unfold Three at *
    grind
  exact ⟨no u v (.inl rfl) (.inr (.inr rfl)) uv,
    no u y (.inl rfl) (.inr (.inl rfl)) uy,
    no y v (.inr (.inl rfl)) (.inr (.inr rfl)) yv⟩

theorem longJoin (r : Corner R a b x y) (s : Corner S z y c b)
    (uy : u ≠ y) (uv : u ≠ v) (yv : y ≠ v) :
    Bad (Link (Link R (Bundle u y v) (Three x y u)) S (Three v y z)) a b c b :=
  shortJoin (compose r (parallelCorner uy uv yv)) s

/-- Counting two selected blocks, plus the optional two-edge parallel block. -/
theorem weightBound (M w₁ w₂ rest : Nat)
    (total : M = w₁ + w₂ + rest + 1)
    (small : M ≤ w₁ + w₂ + 4)
    (pieces : rest = 0 ∨ 3 ≤ rest) :
    rest = 0 ∨ rest = 3 := by omega

/-- Case with no feasible pair, even if a common root color were allowed. -/
theorem emptyJoin {P : C → Prop}
    (left : ∀ i j, Pair a b i → P j → R i j → j = x)
    (right : ∀ i j, P i → Pair c d j → S i j → i ≠ x) :
    ∀ i j, Pair a b i → Pair c d j → ¬ Link R S P i j := by
  rintro i j hi hj ⟨k,pk,l,r⟩
  exact right k j pk hj r (left i k hi pk l)

/-- On an equal root, a bridge carries two disjoint classes of signals. -/
theorem twoChannels {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b) (pk : P x) :
    ¬ (R a x ∧ S x b) ∧ ¬ (R b x ∧ S x a) := by
  exact ⟨fun q => ab (h a b (.inl rfl) (.inr rfl) ⟨x,pk,q.1,q.2⟩),
    fun q => ab (h b a (.inr rfl) (.inl rfl) ⟨x,pk,q.1,q.2⟩).symm⟩

theorem binaryJoin {P D : C → Prop}
    (leftA : ∀ j, P j → R a j → D j)
    (leftB : ∀ j, P j → R b j → ¬ D j)
    (rightA : ∀ j, P j → S j a → D j)
    (rightB : ∀ j, P j → S j b → ¬ D j) :
    Bad (Link R S P) a b a b := by
  rintro _ _ (rfl|rfl) (rfl|rfl) ⟨j,pj,l,r⟩
  · rfl
  · exact (rightB j pj r (leftA j pj l)).elim
  · exact (leftB j pj l (rightA j pj r)).elim
  · rfl

theorem duplicate {P : C → Prop} (disj : ∀ j, P j → R a j → ¬ R b j) :
    Bad (Link R (fun i j => R j i) P) a b a b := by
  exact binaryJoin (D := R a) (fun _ _ w => w)
    (fun j p w v => disj j p v w) (fun _ _ w => w)
    (fun j p w v => disj j p v w)

/-- Once all three colors are reachable, a full projection on the
    reverse side keeps every color reachable across the next block. -/
theorem propagate {P Q : C → Prop}
    (first : ∀ j, P j → R a j ∨ R b j)
    (onto : ∀ k, Q k → ∃ j, P j ∧ S j k) :
    ∀ k, Q k → Link R S P a k ∨ Link R S P b k := by
  intro k q
  obtain ⟨j,p,r⟩ := onto k q
  rcases first j p with l|l
  · exact .inl ⟨j,p,l,r⟩
  · exact .inr ⟨j,p,l,r⟩

/-- Two root choices forced into one true color. A fresh degree-two
    vertex at the other end makes two copies incompatible. -/
theorem collapseCopy {P : C → Prop}
    (force : ∀ i j, Pair a b i → P j → R i j → j = x)
    (i k s t : C) (hi : Pair a b i) (hk : Pair a b k) (hs : P s) (ht : P t)
    (h : R i s) (g : R k t) : s = t :=
  (force i s hi hs h).trans (force k t hk ht g).symm

theorem collapseAlone {P : C → Prop}
    (force : ∀ i j, Pair a b i → P j → R i j → j = x)
    (cP : P c) (dP : P d) (cx : c ≠ x) (dx : d ≠ x) :
    Bad R a b c d := by
  rintro i _ hi (rfl | rfl) h
  · exact (cx (force i _ hi cP h)).elim
  · exact (dx (force i _ hi dP h)).elim

def Signal (R : Port C) (P : C → Prop) (a b : C) :=
  ∀ z, P z → R a z → z = b

theorem transfer {P Q : C → Prop}
    (r : Signal R P a x) (s : Signal S Q x y) :
    Signal (Link R S P) Q a y := by
  rintro j p ⟨i,pi,h,g⟩
  exact s j p ((r i pi h) ▸ g)

theorem swappedEnd {P : C → Prop}
    (r : Signal R P a b) (s : Signal R P b a) :
    Bad (Link R (fun i j => i ≠ j) P) a b a b := by
  rintro _ _ (rfl|rfl) (rfl|rfl) ⟨i,p,h,g⟩
  · rfl
  · exact (g (r i p h)).elim
  · exact (g (s i p h)).elim
  · rfl

/-- Under two realizable diagonal channels, a thin side must give
    two distinct singleton outputs. -/
theorem thin {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b) (px : P x) (rx : R a x) (sx : S x a)
    (sy : S y b)
    (pair : ∀ i, P i → R a i ∨ R b i → i = x ∨ i = y) :
    x ≠ y ∧ Signal R P a x ∧ Signal R P b y := by
  have no := fun j p => twoChannels h ab (x := j) p
  refine ⟨fun e => (no x px).1 ⟨rx,e.symm ▸ sy⟩,?_,?_⟩
  · intro j p g
    exact (pair j p (.inl g)).resolve_right (fun e => (no j p).1 ⟨g,e.symm ▸ sy⟩)
  · intro j p g
    exact (pair j p (.inr g)).resolve_left (fun e => (no j p).2 ⟨g,e.symm ▸ sx⟩)

/-- All colors covered from both sides give the same partition. -/
theorem partition {P : C → Prop} (h : Bad (Link R S P) a b a b)
    (ab : a ≠ b)
    (l : ∀ i, P i → R a i ∨ R b i)
    (r : ∀ i, P i → S i a ∨ S i b) :
    ∀ i, P i → (R a i ↔ S i a) ∧ (R b i ↔ S i b) ∧ ¬(R a i ∧ R b i) := by
  intro i p
  have g := twoChannels h ab p
  have li := l i p
  have ri := r i p
  grind

/-- The estimates refer to weights (number of internal edges plus one).
    The strictness conclusions require the indicated unused weights. -/
theorem costLimits (W D F G : Nat) (w : 7 ≤ W) (big : W ≤ 2*D) :
    (W ≤ 2*F+1 → D+F+1 ≤ W → False) ∧
    (W ≤ 3*F+1 → W ≤ 3*G+1 → D+F+G ≤ W → False) ∧
    (W ≤ 3*F+1 → 4*F ≤ W → False) := by omega
theorem fourThin (W l m n o : Nat) (w : 5 ≤ W)
    (a₁ : W ≤ 3*l+1) (a₂ : W ≤ 3*m+1)
    (a₃ : W ≤ 3*n+1) (a₄ : W ≤ 3*o+1)
    (all : l+m+n+o ≤ W) : False := by omega

#print axioms collapseCopy
#print axioms collapseAlone
#print axioms transfer
#print axioms swappedEnd
#print axioms thin
#print axioms partition
#print axioms costLimits
#print axioms fourThin
#print axioms closeRoot
#print axioms cutBlock
#print axioms bridgeNames
#print axioms compose
#print axioms shortJoin
#print axioms parallelCorner
#print axioms longJoin
#print axioms weightBound
#print axioms emptyJoin
#print axioms twoChannels
#print axioms binaryJoin
#print axioms duplicate
#print axioms propagate
end LECC.FullArms
~~~

## 附录　LECC_SW_FULL_ARMS_check.py

~~~python
"""Finite interface proof for LECC_SW_FULL_ARMS. Python 3.10+, no solver."""
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import defaultdict, Counter
from functools import cache

I = (1, 2)       # two selected root colours in their correct classes
def state(t, pair=(0,1)):
    return tuple(1 if z==t[0] else 2 if z in t[1:] else 0 for z in pair)

def triples(n):
    return [(x,y,z) for x in range(n) for y,z in combinations(range(n),2)
            if x!=y and x!=z]

def directed(t,u):
    return (int(t[0]==u[0]), int(t[0] in u[1:]), int(u[0] in t[1:]),
            len(set(t[1:]) & set(u[1:])))

def table():
    # At most 6 boundary symbols plus two names. Both directions allowed.
    rel = defaultdict(set)
    for t,u in product(triples(8),repeat=2):
        k = min(directed(t,u), directed(u,t))
        rel[k].add((state(t),state(u)))
    # Pair-to-pair prefix with one common symbol (fixed or crossed) or none.
    ds = {k:defaultdict(set) for k in 'FCX'}
    for t in triples(7):
        for i,j in permutations(range(7),2):
            f = (i==0)+(j==1)
            c = (i==1)+(j==0)
            if f+c == 0: ds['X'][state(t,(i,j))].add(state(t))
            if f+c == 1:
                ds['F' if f else 'C'][state(t,(i,j))].add(state(t))
    return dict(rel), ds

R, det = table()
S = sorted({i for T in R.values() for i,j in T})
assert len(S)==8 and len(R)==10
assert all((j,i) in T for T in R.values() for i,j in T)

@cache
def image(starts, keys):
    # Use every listed interior piece exactly once, in any order.
    if not keys:
        return starts
    out = set()
    for k in set(keys):
        rem = list(keys)
        rem.remove(k)
        prev = image(starts,tuple(rem))
        out.update(j for i,j in R[k] if i in prev)
    return frozenset(out)

@cache
def start(s,d):
    return frozenset([s]) if d is None else frozenset(det[d][s])

@cache
def moves(keys):
    # k-th bit in a returned mask means piece k was retained.
    return tuple((m,tuple(x for j,x in enumerate(keys) if m>>j&1))
                 for m in range(1<<len(keys)))

def test(q, d):
    # bits 0 and 1 are the two caps. Next come q-1 interior pieces.
    # Last bit, if present, is the nonidentity deterministic piece.
    n = q+1+(d is not None)
    total = (1<<n)-1
    hist = Counter()
    examples = {}
    for keys in combinations_with_replacement(sorted(R),q-1):
        for a,b in product(S,repeat=2):
            if b not in image(start(a,d),keys):
                continue
            hist['chains']+=1
            covered = 0
            for m,part in moves(keys):
                for caps in range(4):
                    bits = m*4 + caps
                    if bits==0: # no isolated single deterministic piece
                        continue
                    l,r = (a if caps&1 else I),(b if caps&2 else I)
                    for side in ((0,1,2) if d else (0,)):
                        take = bits | ((1<<(n-1)) if side else 0)
                        if take==total:
                            continue
                        left = start(l,d if side==1 else None)
                        right = start(r,d if side==2 else None)
                        if image(left,part) & right:
                            covered |= take
                    if covered==total:break
                if covered==total:break
            # Every possible location of the ordinary-different piece
            # needs some (possibly different) proper subcollection.
            for j in range(n):
                if not (covered>>j&1):
                    kind = 'cap' if j<2 else 'interior' if j<q+1 else 'det'
                    hist[kind]+=1
                    examples[kind]=(a,b,keys,j)
    print('q =',q,'det =',d,'counts =',dict(hist))
    if q+(d is not None)>=4:
        assert not examples, examples
    return examples


def alternate():
    """Rebuild the tables by global renaming of representatives.
    Use ordered subwords and explicit bit masks, without image() or moves().
    """
    tip = (0,1,2)
    witnesses={}
    for u in triples(6):
        k=min(directed(tip,u), directed(u,tip))
        witnesses[k]=u
    rel={}
    for k,u in witnesses.items():
        sym=set()
        for i,j in permutations(range(8),2):
            s,t=state(tip,(i,j)),state(u,(i,j))
            sym.update(((s,t),(t,s)))
        rel[k]=sym
    assert R==rel
    ds={None:{s:{s} for s in S}}
    for d in ('F','C','X'):
        a=defaultdict(set)
        for i,j,h,m in permutations(range(7),4):
            b=state(tip,(i,j))
            for pair in {'F':((i,h),(h,j)),'C':((j,h),(h,i)),'X':((h,m),)}[d]:
                a[b].add(state(tip,pair))
        ds[d]=dict(a)
        assert ds[d]==det[d]
    for q,d,expected in [(4,None,12316),(3,'F',3331),(3,'C',3331),(3,'X',3358)]:
        n=q+1+(d is not None)
        full=(1<<n)-1
        checks=0
        for keys in combinations_with_replacement(sorted(rel),q-1):
            reach={}
            for size in range(q):
                for perm in permutations(range(q-1),size):
                    m=sum(4<<j for j in perm)
                    z={(x,x) for x in S}
                    for j in perm:
                        z={(x,v) for x,y in z for u,v in rel[keys[j]] if y==u}
                    reach.setdefault(m,set()).update(z)
            for a,b in product(S,repeat=2):
                if not any((x,b) in reach[4*((1<<(q-1))-1)] for x in ds[d][a]):
                    continue
                checks+=1
                covered=set()
                for code in range(1,full):
                    rem=code & ((1<<(q+1))-1)
                    if not rem:continue
                    h=a if rem&1 else I
                    k=b if rem&2 else I
                    for x,y in reach[rem & ~3]:
                        if code!=rem:
                            ok=(x in ds[d][h] and k==y) or (y in ds[d][k] and x==h)
                        else:
                            ok=(x==h and k==y)
                        if ok:
                            covered.update(i for i in range(n) if code>>i&1)
                            break
                assert len(covered)==n
        assert checks==expected
        print('alternate',q,d,checks,'OK')

def bundle_check():
    # Left piece has corner (a,b;x,y), right one (x,y;c,b).
    # Two new vertices connected by two parallel edges.
    from itertools import permutations as pairs
    P={0,1,2}
    def bundle(i,j):
        return any(f not in (i,j) and g not in (i,j) for f,g in pairs(P,2))
    assert all(not bundle(i,j) for i,j in [(0,2),(0,1),(1,2)])
    assert {(i,j) for i in P for j in P if bundle(i,j)}=={(i,i) for i in P}

if __name__ == '__main__':
    bundle_check()
    print('states =',len(S),'interior types =',len(R))
    print('deterministic at open end:',{k:sorted(v[I]) for k,v in det.items()})
    for q,d in [(4,None),(3,'F'),(3,'C'),(3,'X'),(3,None),(2,'F'),(2,'C'),(2,'X')]:
        test(q,d)
    alternate()
~~~
